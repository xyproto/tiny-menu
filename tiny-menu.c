#define _GNU_SOURCE
#include <cairo.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <glib.h>
#include <limits.h>
#include <linux/input-event-codes.h>
#include <locale.h>
#include <math.h>
#include <pango/pangocairo.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/timerfd.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#include <wayland-client.h>
#include <wayland-cursor.h>
#include <xkbcommon/xkbcommon.h>

#include "cursor-shape-v1-protocol.h"
#include "viewporter-protocol.h"
#include "wlr-layer-shell-unstable-v1-protocol.h"

enum {
  CAT_FAV,
  CAT_RECENT,
  CAT_ALL,
  CAT_ACC,
  CAT_DEV,
  CAT_EDU,
  CAT_GAME,
  CAT_GFX,
  CAT_NET,
  CAT_MEDIA,
  CAT_OFFICE,
  CAT_SCI,
  CAT_SET,
  CAT_SYS,
  CAT_OTHER,
  NCAT
};

static const struct {
  const char *name, *icon;
} cats[NCAT] = {
    {"Favourites", "emblem-favorite"},
    {"Recently used", "document-open-recent"},
    {"All applications", "applications-all"},
    {"Accessories", "applications-accessories"},
    {"Development", "applications-development"},
    {"Education", "applications-education"},
    {"Games", "applications-games"},
    {"Graphics", "applications-graphics"},
    {"Internet", "applications-internet"},
    {"Multimedia", "applications-multimedia"},
    {"Office", "applications-office"},
    {"Science", "applications-science"},
    {"Settings", "preferences-desktop"},
    {"System", "applications-system"},
    {"Other", "applications-other"},
};

static const struct {
  const char *xdg;
  int cat;
} catmap[] = {
    {"Game", CAT_GAME},     {"Development", CAT_DEV}, {"Education", CAT_EDU},
    {"Science", CAT_SCI},   {"Graphics", CAT_GFX},    {"AudioVideo", CAT_MEDIA},
    {"Audio", CAT_MEDIA},   {"Video", CAT_MEDIA},     {"Network", CAT_NET},
    {"Office", CAT_OFFICE}, {"Settings", CAT_SET},    {"System", CAT_SYS},
    {"Utility", CAT_ACC},
};

typedef struct {
  gunichar *c;
  int *off;
  int n;
} Ustr;

typedef struct {
  char *id, *file, *name, *cname, *comment, *exec, *icon, *path, *gen, *kw;
  Ustr uname, uid, ugen, ukw;
  char *sortkey;
  int terminal, cat, fav, favpos, index, score, nhl;
  unsigned count;
  long long last;
  short hl[64];
} Item;

typedef struct {
  char *dir;
  int size, min, max, type;
} IDir;

typedef struct {
  char *name;
  char *roots[8];
  int nroots;
  IDir *dirs;
  int ndirs;
  int *order[2];
  int ordsize[2];
} Theme;

struct output {
  struct wl_output *o;
  uint32_t gname;
  int scale, pw, ph, mmw;
  struct output *next;
};

struct buffer {
  struct wl_buffer *b;
  cairo_surface_t *cs;
  void *data;
  size_t size;
  int w, h, busy;
};

static struct {
  char *font, *font_low, *icon_theme, *launch_prefix, *terminal;
  double bg[4], text[4], match[4], sel[4], seltext[4], selmatch[4], border[4];
  int bw, radius, lines, width, icons;
} cfg;

static struct {
  int dmenu, index, minimal, onlymatch, password, promptonly, selidx, xm, ym,
      lines, width;
  uint32_t anchor;
  const char *prompt, *placeholder;
} opt = {.selidx = -1, .lines = -1, .width = -1};

static struct wl_display *dpy;
static struct wl_registry *reg;
static struct wl_compositor *comp;
static struct wl_shm *shm;
static struct wl_seat *seat;
static struct wl_keyboard *kbd;
static struct wl_pointer *ptr;
static struct wl_touch *touch;
static struct zwlr_layer_shell_v1 *lsh;
static struct wp_cursor_shape_manager_v1 *shapemgr;
static struct wp_cursor_shape_device_v1 *shapedev;
static struct wp_viewporter *viewporter;
static struct output *outputs;
static struct wl_cursor_theme *curtheme;
static struct wl_surface *cursurf;

static struct wl_surface *surf, *csurf;
static struct zwlr_layer_surface_v1 *lsurf, *clsurf;
static struct wp_viewport *cview;
static struct wl_buffer *cbuf;
static struct buffer bufs[3];
static int configured, cconfigured, availw, availh, scale = 1, lowdpi = -1,
                                                    dirty, done, status = 1;

static struct xkb_context *xctx;
static struct xkb_keymap *xmap;
static struct xkb_state *xst;
static int reprate = 25, repdelay = 600, repfd = -1, dwellfd = -1, leavefd = -1;
static uint32_t repkey;

static Item **items;
static int nitems;
static Item **view;
static int nview, runrow, sel, top, cat = CAT_ALL, hovercat = -1, dwellcat = -1;
static GString *query;
static char **favs;
static int nfavs;

static Theme *themes;
static int nthemes;
static GHashTable *iconcache;
static cairo_surface_t *noicon = (cairo_surface_t *)&noicon;

static PangoFontDescription *fontdesc;
static int fh, cw, pad, isz, ssz, rh, srh, hh, ft, lw, sw, sbw, W, H, lines,
    bodyh, listx, listy, sidex;
static double px = -1, py = -1;
static int pin_menu, pressrow = -1, dragging, dragy0, dragtop0, pointer_serial;
static double axisacc;
static int axisdiscrete;
static int catorder[NCAT], ncatorder;

static char *datahome(void) {
  const char *d = getenv("XDG_DATA_HOME");
  return d && *d ? g_strdup(d)
                 : g_build_filename(g_get_home_dir(), ".local", "share", NULL);
}

static char **datadirs(void) {
  const char *d = getenv("XDG_DATA_DIRS");
  char *home = datahome();
  char *all =
      g_strconcat(home, ":", d && *d ? d : "/usr/local/share:/usr/share", NULL);
  char **v = g_strsplit(all, ":", -1);
  g_free(all);
  g_free(home);
  return v;
}

static Ustr ustr(const char *s) {
  Ustr u = {0};
  if (!s)
    s = "";
  u.n = g_utf8_strlen(s, -1);
  u.c = g_new(gunichar, u.n + 1);
  u.off = g_new(int, u.n + 1);
  const char *p = s;
  for (int i = 0; i < u.n; i++) {
    u.off[i] = p - s;
    u.c[i] = g_unichar_tolower(g_utf8_get_char(p));
    p = g_utf8_next_char(p);
  }
  u.off[u.n] = p - s;
  return u;
}

static void color(const char *s, double *c) {
  if (!s)
    return;
  if (*s == '#')
    s++;
  unsigned long v = strtoul(s, NULL, 16);
  if (strlen(s) == 6)
    v = v << 8 | 0xff;
  c[0] = (v >> 24 & 255) / 255.0;
  c[1] = (v >> 16 & 255) / 255.0;
  c[2] = (v >> 8 & 255) / 255.0;
  c[3] = (v & 255) / 255.0;
}

static void kfstr(GKeyFile *kf, const char *g, const char *k, char **dst) {
  char *v = g_key_file_get_string(kf, g, k, NULL);
  if (v) {
    g_free(*dst);
    *dst = v;
  }
}

static void kfint(GKeyFile *kf, const char *g, const char *k, int *dst) {
  GError *e = NULL;
  int v = g_key_file_get_integer(kf, g, k, &e);
  if (!e)
    *dst = v;
  g_clear_error(&e);
}

static void kfcol(GKeyFile *kf, const char *k, double *dst) {
  char *v = g_key_file_get_string(kf, "colors", k, NULL);
  color(v, dst);
  g_free(v);
}

static void load_config(void) {
  cfg.font = g_strdup("monospace:size=12");
  cfg.icon_theme = g_strdup("hicolor");
  cfg.terminal = g_strdup("foot -e");
  cfg.bw = 2;
  cfg.radius = 8;
  cfg.lines = 12;
  cfg.width = 30;
  cfg.icons = 1;
  color("0e3a3aff", cfg.bg);
  color("ffffffff", cfg.text);
  color("7fdfd8ff", cfg.match);
  color("1a9e96ff", cfg.sel);
  color("ffffffff", cfg.seltext);
  color("c9fff7ff", cfg.selmatch);
  color("2ab8b0ff", cfg.border);
  const char *ch = getenv("XDG_CONFIG_HOME");
  char *user = ch && *ch
                   ? g_build_filename(ch, "tiny-menu", "tiny-menu.ini", NULL)
                   : g_build_filename(g_get_home_dir(), ".config", "tiny-menu",
                                      "tiny-menu.ini", NULL);
  const char *files[] = {"/etc/xdg/tiny-menu/tiny-menu.ini", user};
  for (size_t i = 0; i < G_N_ELEMENTS(files); i++) {
    GKeyFile *kf = g_key_file_new();
    if (g_key_file_load_from_file(kf, files[i], G_KEY_FILE_NONE, NULL)) {
      kfstr(kf, "main", "font", &cfg.font);
      kfstr(kf, "main", "font-low-dpi", &cfg.font_low);
      kfstr(kf, "main", "icon-theme", &cfg.icon_theme);
      kfstr(kf, "main", "launch-prefix", &cfg.launch_prefix);
      kfstr(kf, "main", "terminal", &cfg.terminal);
      kfint(kf, "main", "lines", &cfg.lines);
      kfint(kf, "main", "width", &cfg.width);
      char *v = g_key_file_get_string(kf, "main", "icons-enabled", NULL);
      if (v)
        cfg.icons = !strcmp(v, "true") || !strcmp(v, "yes") || !strcmp(v, "1");
      g_free(v);
      kfcol(kf, "background", cfg.bg);
      kfcol(kf, "text", cfg.text);
      kfcol(kf, "match", cfg.match);
      kfcol(kf, "selection", cfg.sel);
      kfcol(kf, "selection-text", cfg.seltext);
      kfcol(kf, "selection-match", cfg.selmatch);
      kfcol(kf, "border", cfg.border);
      kfint(kf, "border", "width", &cfg.bw);
      kfint(kf, "border", "radius", &cfg.radius);
    }
    g_key_file_free(kf);
  }
  g_free(user);
}

static PangoFontDescription *parse_font(const char *spec) {
  char **parts = g_strsplit(spec, ":", -1);
  PangoFontDescription *d = pango_font_description_new();
  char *fam = g_strstrip(g_strdup(parts[0]));
  pango_font_description_set_family(d, *fam ? fam : "monospace");
  pango_font_description_set_size(d, 12 * PANGO_SCALE);
  for (int i = 1; parts[i]; i++) {
    char *eq = strchr(parts[i], '=');
    if (!eq)
      continue;
    *eq = 0;
    const char *k = g_strstrip(parts[i]), *v = g_strstrip(eq + 1);
    if (!strcmp(k, "size"))
      pango_font_description_set_size(
          d, (int)(g_ascii_strtod(v, NULL) * PANGO_SCALE));
    else if (!strcmp(k, "pixelsize"))
      pango_font_description_set_absolute_size(d, g_ascii_strtod(v, NULL) *
                                                      PANGO_SCALE);
    else if (!strcmp(k, "weight") || !strcmp(k, "style")) {
      if (strstr(v, "bold"))
        pango_font_description_set_weight(d, PANGO_WEIGHT_BOLD);
      if (strstr(v, "italic"))
        pango_font_description_set_style(d, PANGO_STYLE_ITALIC);
    }
  }
  g_free(fam);
  g_strfreev(parts);
  return d;
}

static int in_path(const char *cmd) {
  if (strchr(cmd, '/'))
    return access(cmd, X_OK) == 0;
  char *p = g_find_program_in_path(cmd);
  int ok = p != NULL;
  g_free(p);
  return ok;
}

static char *unescape(const char *s) {
  GString *o = g_string_new(NULL);
  for (; *s; s++) {
    if (*s == '\\' && s[1]) {
      s++;
      switch (*s) {
      case 's':
        g_string_append_c(o, ' ');
        break;
      case 'n':
        g_string_append_c(o, '\n');
        break;
      case 't':
        g_string_append_c(o, '\t');
        break;
      case 'r':
        g_string_append_c(o, '\r');
        break;
      case '\\':
        g_string_append_c(o, '\\');
        break;
      default:
        g_string_append_c(o, '\\');
        g_string_append_c(o, *s);
      }
    } else
      g_string_append_c(o, *s);
  }
  return g_string_free(o, FALSE);
}

static int desktop_match(char **list, char **desks) {
  for (int i = 0; list && list[i]; i++)
    for (int j = 0; desks && desks[j]; j++)
      if (*list[i] && !g_ascii_strcasecmp(list[i], desks[j]))
        return 1;
  return 0;
}

static void add_item(Item *it) {
  if (nitems % 64 == 0)
    items = g_renew(Item *, items, nitems + 64);
  it->index = nitems;
  items[nitems++] = it;
}

enum {
  K_TYPE,
  K_NAME,
  K_GENERIC,
  K_COMMENT,
  K_KEYWORDS,
  K_EXEC,
  K_TRYEXEC,
  K_ICON,
  K_PATH,
  K_TERMINAL,
  K_NODISPLAY,
  K_HIDDEN,
  K_ONLY,
  K_NOT,
  K_CATS,
  NKEYS
};

static const char *const keynames[NKEYS] = {
    "Type",      "Name",    "GenericName", "Comment",   "Keywords",
    "Exec",      "TryExec", "Icon",        "Path",      "Terminal",
    "NoDisplay", "Hidden",  "OnlyShowIn",  "NotShowIn", "Categories",
};

static const char *const *langs;

static int lang_rank(const char *l, size_t n) {
  for (int i = 0; langs[i]; i++)
    if (strlen(langs[i]) == n && !memcmp(langs[i], l, n))
      return i;
  return -1;
}

static int istrue(const char *v) { return v && !strcmp(v, "true"); }

static int listed(const char *list, char **desks) {
  if (!list)
    return 0;
  char **l = g_strsplit(list, ";", -1);
  int r = desktop_match(l, desks);
  g_strfreev(l);
  return r;
}

static void new_item(char *id, char *file, char *name, char *cname, char *exec,
                     char *comment, char *icon, char *path, char *gen, char *kw,
                     int terminal, int c) {
  Item *it = g_new0(Item, 1);
  it->id = id;
  it->file = file;
  it->name = name;
  it->cname = cname;
  it->exec = exec;
  it->comment = comment;
  it->icon = icon;
  it->path = path;
  it->gen = gen;
  it->kw = kw;
  it->terminal = terminal;
  it->cat = c >= CAT_ACC && c < NCAT ? c : CAT_OTHER;
  char *base = g_strdup(id);
  if (g_str_has_suffix(base, ".desktop"))
    base[strlen(base) - 8] = 0;
  it->uname = ustr(name);
  it->uid = ustr(base);
  it->ugen = ustr(gen);
  it->ukw = ustr(kw);
  char *fold = g_utf8_casefold(name, -1);
  it->sortkey = g_utf8_collate_key(fold, -1);
  g_free(fold);
  g_free(base);
  add_item(it);
}

static void load_desktop(const char *file, const char *id, char **desks) {
  char *data;
  gsize len;
  if (!g_file_get_contents(file, &data, &len, NULL))
    return;
  const char *v[NKEYS] = {0};
  size_t vl[NKEYS] = {0};
  int rank[NKEYS];
  for (int k = 0; k < NKEYS; k++)
    rank[k] = INT_MAX;
  int in = 0;
  for (char *p = data, *end = data + len; p < end;) {
    char *nl = memchr(p, '\n', end - p);
    char *e = nl ? nl : end;
    char *line = p;
    p = nl ? nl + 1 : end;
    while (line < e && (*line == ' ' || *line == '\t'))
      line++;
    if (line == e || *line == '#')
      continue;
    if (*line == '[') {
      if (in)
        break;
      in = e - line >= 15 && !memcmp(line, "[Desktop Entry]", 15);
      continue;
    }
    if (!in)
      continue;
    char *eq = memchr(line, '=', e - line);
    if (!eq)
      continue;
    char *ke = eq;
    while (ke > line && (ke[-1] == ' ' || ke[-1] == '\t'))
      ke--;
    char *lb = memchr(line, '[', ke - line);
    size_t kn = (lb ? lb : ke) - line;
    int k = 0;
    while (k < NKEYS &&
           (strlen(keynames[k]) != kn || memcmp(keynames[k], line, kn)))
      k++;
    if (k == NKEYS)
      continue;
    int r = INT_MAX - 1;
    if (lb) {
      if (ke[-1] != ']')
        continue;
      r = lang_rank(lb + 1, ke - 1 - lb - 1);
      if (r < 0)
        continue;
    }
    if (r >= rank[k])
      continue;
    char *val = eq + 1;
    while (val < e && (*val == ' ' || *val == '\t'))
      val++;
    char *ve = e;
    if (ve > val && ve[-1] == '\r')
      ve--;
    rank[k] = r;
    v[k] = val;
    vl[k] = ve - val;
  }
  char *s[NKEYS] = {0};
  for (int k = 0; k < NKEYS; k++)
    if (v[k]) {
      char *raw = g_strndup(v[k], vl[k]);
      s[k] = unescape(raw);
      g_free(raw);
    }
  g_free(data);
  char *cname = NULL;
  if (rank[K_NAME] != INT_MAX - 1 && s[K_NAME]) {
    cname = s[K_NAME];
    s[K_NAME] = NULL;
  }
  int ok = s[K_TYPE] && !strcmp(s[K_TYPE], "Application") && s[K_NAME] &&
           s[K_EXEC] && !istrue(s[K_NODISPLAY]) && !istrue(s[K_HIDDEN]);
  ok = ok && !(s[K_ONLY] && !listed(s[K_ONLY], desks)) &&
       !listed(s[K_NOT], desks);
  ok = ok && !(s[K_TRYEXEC] && *s[K_TRYEXEC] && !in_path(s[K_TRYEXEC]));
  if (!ok)
    goto out;
  int c = CAT_OTHER;
  if (s[K_CATS]) {
    char **catl = g_strsplit(s[K_CATS], ";", -1);
    for (size_t m = 0; m < G_N_ELEMENTS(catmap) && c == CAT_OTHER; m++)
      for (int i = 0; catl[i]; i++)
        if (!strcmp(catl[i], catmap[m].xdg)) {
          c = catmap[m].cat;
          break;
        }
    g_strfreev(catl);
  }
  new_item(g_strdup(id), g_strdup(file), s[K_NAME], cname, s[K_EXEC],
           s[K_COMMENT], s[K_ICON], s[K_PATH], s[K_GENERIC], s[K_KEYWORDS],
           istrue(s[K_TERMINAL]), c);
  s[K_NAME] = s[K_EXEC] = s[K_COMMENT] = s[K_ICON] = s[K_PATH] = s[K_GENERIC] =
      s[K_KEYWORDS] = NULL;
  cname = NULL;
out:
  g_free(cname);
  for (int k = 0; k < NKEYS; k++)
    g_free(s[k]);
}

static GString *appsig;
static long long cacheage = -1;

static void sig_dir(GString *g, const char *path) {
  struct stat st;
  long long sec = 0, ns = 0;
  if (stat(path, &st) == 0) {
    sec = st.st_mtim.tv_sec;
    ns = st.st_mtim.tv_nsec;
  }
  g_string_append_printf(g, "%s\x1f%lld.%09lld\x1e", path, sec, ns);
}

static int sig_valid(const char *p, const char *end) {
  GString *g = g_string_new(NULL);
  const char *start = p;
  while (p < end) {
    const char *us = memchr(p, 0x1f, end - p),
               *rs = us ? memchr(us, 0x1e, end - us) : NULL;
    if (!rs)
      break;
    char *path = g_strndup(p, us - p);
    sig_dir(g, path);
    g_free(path);
    p = rs + 1;
  }
  int ok = p == end && g->len == (gsize)(end - start) &&
           !memcmp(g->str, start, g->len);
  g_string_free(g, TRUE);
  return ok;
}

static void scan_apps(const char *dir, const char *prefix, GHashTable *seen,
                      char **desks) {
  sig_dir(appsig, dir);
  DIR *d = opendir(dir);
  if (!d)
    return;
  struct dirent *e;
  while ((e = readdir(d))) {
    if (e->d_name[0] == '.')
      continue;
    char *path = g_build_filename(dir, e->d_name, NULL);
    struct stat st;
    if (stat(path, &st) == 0) {
      if (S_ISDIR(st.st_mode)) {
        char *p = g_strconcat(prefix, e->d_name, "-", NULL);
        scan_apps(path, p, seen, desks);
        g_free(p);
      } else if (g_str_has_suffix(e->d_name, ".desktop")) {
        char *id = g_strconcat(prefix, e->d_name, NULL);
        if (!g_hash_table_contains(seen, id)) {
          g_hash_table_add(seen, g_strdup(id));
          load_desktop(path, id, desks);
        }
        g_free(id);
      }
    }
    g_free(path);
  }
  closedir(d);
}

static char *statefile(const char *envname, const char *fallback,
                       const char *name) {
  const char *d = getenv(envname);
  return d && *d ? g_build_filename(d, "tiny-menu", name, NULL)
                 : g_build_filename(g_get_home_dir(), fallback, "tiny-menu",
                                    name, NULL);
}

static Item *find_id(const char *id) {
  for (int i = 0; i < nitems; i++)
    if (!strcmp(items[i]->id, id))
      return items[i];
  return NULL;
}

static void load_state(void) {
  char *hist = statefile("XDG_CACHE_HOME", ".cache", "history");
  char *s = NULL;
  if (g_file_get_contents(hist, &s, NULL, NULL)) {
    char **l = g_strsplit(s, "\n", -1);
    for (int i = 0; l[i]; i++) {
      char **f = g_strsplit(l[i], "\t", 3);
      if (f[0] && f[1] && f[2]) {
        Item *it = find_id(f[2]);
        if (it) {
          it->count = strtoul(f[0], NULL, 10);
          it->last = strtoll(f[1], NULL, 10);
        }
      }
      g_strfreev(f);
    }
    g_strfreev(l);
    g_free(s);
  }
  g_free(hist);
  char *fav = statefile("XDG_CONFIG_HOME", ".config", "favourites");
  if (!g_file_get_contents(fav, &s, NULL, NULL) &&
      !g_file_get_contents("/etc/xdg/tiny-menu/favourites", &s, NULL, NULL))
    s = g_strdup("");
  g_free(fav);
  char **l = g_strsplit(s, "\n", -1);
  g_free(s);
  for (int i = 0; l[i]; i++) {
    char *id = g_strstrip(l[i]);
    Item *it = *id ? find_id(id) : NULL;
    if (it && !it->fav) {
      it->fav = 1;
      it->favpos = nfavs;
      favs = g_renew(char *, favs, nfavs + 1);
      favs[nfavs++] = g_strdup(id);
    }
  }
  g_strfreev(l);
}

static void save_file(char *path, GString *s) {
  char *dir = g_path_get_dirname(path);
  g_mkdir_with_parents(dir, 0755);
  g_file_set_contents(path, s->str, s->len, NULL);
  g_free(dir);
  g_free(path);
  g_string_free(s, TRUE);
}

static void save_history(void) {
  GString *s = g_string_new(NULL);
  for (int i = 0; i < nitems; i++)
    if (items[i]->count)
      g_string_append_printf(s, "%u\t%lld\t%s\n", items[i]->count,
                             items[i]->last, items[i]->id);
  save_file(statefile("XDG_CACHE_HOME", ".cache", "history"), s);
}

static void save_favs(void) {
  GString *s = g_string_new(NULL);
  for (int i = 0; i < nfavs; i++)
    g_string_append_printf(s, "%s\n", favs[i]);
  save_file(statefile("XDG_CONFIG_HOME", ".config", "favourites"), s);
}

static char *apps_meta(char **dirs, const char *cd) {
  GString *g = g_string_new("tiny-menu apps 1\x1f");
  for (int i = 0; langs[i]; i++)
    g_string_append_printf(g, "%s:", langs[i]);
  g_string_append_printf(g, "\x1f%s\x1f%s\x1f", cd ? cd : "",
                         getenv("PATH") ? getenv("PATH") : "");
  for (int i = 0; dirs[i]; i++)
    g_string_append_printf(g, "%s:", dirs[i]);
  g_string_append_c(g, 0x1e);
  return g_string_free(g, FALSE);
}

static int read_apps_cache(const char *meta) {
  char *f = statefile("XDG_CACHE_HOME", ".cache", "apps");
  char *data;
  gsize len;
  struct stat st;
  int ok = g_file_get_contents(f, &data, &len, NULL) && stat(f, &st) == 0;
  g_free(f);
  if (!ok)
    return 0;
  size_t ml = strlen(meta);
  char *z = memchr(data, 0, len);
  if (!z || len < ml || memcmp(data, meta, ml) || !sig_valid(data + ml, z)) {
    g_free(data);
    return 0;
  }
  cacheage = time(NULL) - st.st_mtime;
  char *end = data + len;
  for (char *p = z + 1; p < end;) {
    char *rs = memchr(p, 0x1e, end - p);
    if (!rs)
      break;
    *rs = 0;
    char **f = g_strsplit(p, "\x1f", 13);
    if (g_strv_length(f) == 12 && *f[0] && *f[2] && *f[4]) {
      char *v[10];
      for (int k = 0; k < 10; k++) {
        v[k] = *f[k] ? f[k] : NULL;
        if (!v[k])
          g_free(f[k]);
      }
      new_item(v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9],
               atoi(f[10]), atoi(f[11]));
      g_free(f[10]);
      g_free(f[11]);
      g_free(f);
    } else
      g_strfreev(f);
    p = rs + 1;
  }
  g_free(data);
  return nitems > 0;
}

static void write_apps_cache(const char *meta) {
  GString *g = g_string_new(meta);
  g_string_append_len(g, appsig->str, appsig->len);
  g_string_append_c(g, 0);
  for (int i = 0; i < nitems; i++) {
    Item *it = items[i];
    const char *v[10] = {it->id,      it->file, it->name, it->cname, it->exec,
                         it->comment, it->icon, it->path, it->gen,   it->kw};
    for (int k = 0; k < 10; k++) {
      for (const char *c = v[k] ? v[k] : ""; *c; c++)
        if (*c != 0x1e && *c != 0x1f)
          g_string_append_c(g, *c);
      g_string_append_c(g, 0x1f);
    }
    g_string_append_printf(g, "%d\x1f%d\x1e", it->terminal, it->cat);
  }
  char *f = statefile("XDG_CACHE_HOME", ".cache", "apps");
  char *dir = g_path_get_dirname(f);
  g_mkdir_with_parents(dir, 0755);
  g_file_set_contents(f, g->str, g->len, NULL);
  g_free(dir);
  g_free(f);
  g_string_free(g, TRUE);
}

static void scan_all(char **dirs, char **desks) {
  appsig = g_string_new(NULL);
  GHashTable *seen =
      g_hash_table_new_full(g_str_hash, g_str_equal, g_free, NULL);
  for (int i = 0; dirs[i]; i++) {
    if (!*dirs[i])
      continue;
    char *d = g_build_filename(dirs[i], "applications", NULL);
    scan_apps(d, "", seen, desks);
    g_free(d);
  }
  g_hash_table_destroy(seen);
}

static void load_apps(void) {
  char **dirs = datadirs();
  const char *cd = getenv("XDG_CURRENT_DESKTOP");
  char **desks = g_strsplit(cd ? cd : "", ":", -1);
  langs = g_get_language_names();
  char *meta = apps_meta(dirs, cd);
  if (!read_apps_cache(meta)) {
    scan_all(dirs, desks);
    write_apps_cache(meta);
  }
  g_free(meta);
  g_strfreev(desks);
  g_strfreev(dirs);
  load_state();
}

static void refresh_apps_cache(void) {
  if (opt.dmenu || cacheage < 60)
    return;
  cacheage = -1;
  pid_t pid = fork();
  if (pid == 0) {
    if (fork() == 0) {
      if (nice(10) < 0)
        _exit(1);
      char **dirs = datadirs();
      const char *cd = getenv("XDG_CURRENT_DESKTOP");
      char **desks = g_strsplit(cd ? cd : "", ":", -1);
      char *meta = apps_meta(dirs, cd);
      nitems = 0;
      items = NULL;
      scan_all(dirs, desks);
      write_apps_cache(meta);
    }
    _exit(0);
  }
  if (pid > 0)
    waitpid(pid, NULL, 0);
}

static void load_stdin(void) {
  GString *s = g_string_new(NULL);
  char buf[65536];
  ssize_t n;
  while ((n = read(0, buf, sizeof buf)) > 0 || (n < 0 && errno == EINTR))
    if (n > 0)
      g_string_append_len(s, buf, n);
  char *valid = g_utf8_make_valid(s->str, s->len);
  g_string_free(s, TRUE);
  char **l = g_strsplit(valid, "\n", -1);
  g_free(valid);
  int n_ = g_strv_length(l);
  if (n_ && !*l[n_ - 1])
    n_--;
  for (int i = 0; i < n_; i++) {
    size_t len = strlen(l[i]);
    if (len && l[i][len - 1] == '\r')
      l[i][len - 1] = 0;
    Item *it = g_new0(Item, 1);
    it->name = g_strdup(l[i]);
    it->uname = ustr(it->name);
    add_item(it);
  }
  g_strfreev(l);
}

static void load_theme(const char *name, char **dirs, int depth) {
  if (depth > 8)
    return;
  for (int i = 0; i < nthemes; i++)
    if (!strcmp(themes[i].name, name))
      return;
  Theme t = {.name = g_strdup(name)};
  char *roots[16];
  int nr = 0;
  roots[nr++] = g_build_filename(g_get_home_dir(), ".icons", name, NULL);
  for (int i = 0; dirs[i] && nr < 16; i++)
    if (*dirs[i])
      roots[nr++] = g_build_filename(dirs[i], "icons", name, NULL);
  char **inherits = NULL;
  for (int i = 0; i < nr; i++) {
    if (!g_file_test(roots[i], G_FILE_TEST_IS_DIR) || t.nroots == 8) {
      g_free(roots[i]);
      continue;
    }
    t.roots[t.nroots++] = roots[i];
    if (t.dirs)
      continue;
    char *idx = g_build_filename(roots[i], "index.theme", NULL);
    GKeyFile *kf = g_key_file_new();
    if (g_key_file_load_from_file(kf, idx, G_KEY_FILE_NONE, NULL)) {
      inherits =
          g_key_file_get_string_list(kf, "Icon Theme", "Inherits", NULL, NULL);
      gsize nd = 0;
      char **ds = g_key_file_get_string_list(kf, "Icon Theme", "Directories",
                                             &nd, NULL);
      t.dirs = g_new0(IDir, nd + 1);
      for (gsize j = 0; j < nd; j++) {
        IDir *d = &t.dirs[t.ndirs];
        GError *e = NULL;
        d->size = g_key_file_get_integer(kf, ds[j], "Size", &e);
        if (e) {
          g_clear_error(&e);
          continue;
        }
        char *type = g_key_file_get_string(kf, ds[j], "Type", NULL);
        d->type = type && !strcmp(type, "Fixed")      ? 0
                  : type && !strcmp(type, "Scalable") ? 1
                                                      : 2;
        g_free(type);
        int thr = g_key_file_has_key(kf, ds[j], "Threshold", NULL)
                      ? g_key_file_get_integer(kf, ds[j], "Threshold", NULL)
                      : 2;
        d->min = g_key_file_has_key(kf, ds[j], "MinSize", NULL)
                     ? g_key_file_get_integer(kf, ds[j], "MinSize", NULL)
                     : d->size;
        d->max = g_key_file_has_key(kf, ds[j], "MaxSize", NULL)
                     ? g_key_file_get_integer(kf, ds[j], "MaxSize", NULL)
                     : d->size;
        if (d->type == 2) {
          d->min = d->size - thr;
          d->max = d->size + thr;
        }
        d->dir = g_strdup(ds[j]);
        t.ndirs++;
      }
      g_strfreev(ds);
    }
    g_key_file_free(kf);
    g_free(idx);
  }
  if (!t.nroots) {
    g_free(t.name);
    g_strfreev(inherits);
    return;
  }
  themes = g_renew(Theme, themes, nthemes + 1);
  themes[nthemes++] = t;
  for (int i = 0; inherits && inherits[i]; i++)
    load_theme(g_strstrip(inherits[i]), dirs, depth + 1);
  g_strfreev(inherits);
}

static GHashTable *iconpaths;
static GString *iconsig;
static int themesloaded, iconsdirty;

static char *icons_meta(void) {
  char **dirs = datadirs();
  GString *g = g_string_new("tiny-menu icons 1\x1f");
  g_string_append_printf(g, "%s\x1f%s\x1f", cfg.icon_theme, g_get_home_dir());
  for (int i = 0; dirs[i]; i++)
    g_string_append_printf(g, "%s:", dirs[i]);
  g_string_append_c(g, 0x1e);
  g_strfreev(dirs);
  return g_string_free(g, FALSE);
}

static void load_themes(void) {
  if (themesloaded)
    return;
  themesloaded = 1;
  char **dirs = datadirs();
  load_theme(cfg.icon_theme, dirs, 0);
  load_theme("hicolor", dirs, 0);
  g_strfreev(dirs);
  if (iconsig)
    return;
  iconsig = g_string_new(NULL);
  for (int i = 0; i < nthemes; i++)
    for (int r = 0; r < themes[i].nroots; r++) {
      sig_dir(iconsig, themes[i].roots[r]);
      for (int d = 0; d < themes[i].ndirs; d++) {
        char *p =
            g_build_filename(themes[i].roots[r], themes[i].dirs[d].dir, NULL);
        sig_dir(iconsig, p);
        g_free(p);
      }
    }
  sig_dir(iconsig, "/usr/share/pixmaps");
}

static void read_icons_cache(void) {
  iconcache = g_hash_table_new_full(g_str_hash, g_str_equal, g_free, NULL);
  iconpaths = g_hash_table_new_full(g_str_hash, g_str_equal, g_free, g_free);
  char *f = statefile("XDG_CACHE_HOME", ".cache", "icons");
  char *data;
  gsize len;
  int ok = g_file_get_contents(f, &data, &len, NULL);
  g_free(f);
  if (!ok)
    return;
  char *meta = icons_meta();
  size_t ml = strlen(meta);
  char *z = memchr(data, 0, len);
  if (z && len >= ml && !memcmp(data, meta, ml) && sig_valid(data + ml, z)) {
    iconsig = g_string_new_len(data + ml, z - (data + ml));
    char *end = data + len;
    for (char *p = z + 1; p < end;) {
      char *rs = memchr(p, 0x1e, end - p);
      char *us = rs ? memchr(p, 0x1f, rs - p) : NULL;
      if (!us)
        break;
      g_hash_table_insert(iconpaths, g_strndup(p, us - p),
                          g_strndup(us + 1, rs - us - 1));
      p = rs + 1;
    }
  }
  g_free(meta);
  g_free(data);
}

static void add_path(gpointer k, gpointer v, gpointer g) {
  g_string_append_printf(g, "%s\x1f%s\x1e", (char *)k, (char *)v);
}

static void write_icons_cache(void) {
  if (!iconsdirty || !iconsig)
    return;
  char *meta = icons_meta();
  GString *g = g_string_new(meta);
  g_free(meta);
  g_string_append_len(g, iconsig->str, iconsig->len);
  g_string_append_c(g, 0);
  g_hash_table_foreach(iconpaths, add_path, g);
  char *f = statefile("XDG_CACHE_HOME", ".cache", "icons");
  char *dir = g_path_get_dirname(f);
  g_mkdir_with_parents(dir, 0755);
  g_file_set_contents(f, g->str, g->len, NULL);
  g_free(dir);
  g_free(f);
  g_string_free(g, TRUE);
}

static int dirdist(const IDir *d, int size) {
  if (size < d->min)
    return d->min - size;
  if (size > d->max)
    return size - d->max;
  return 0;
}

static int *theme_order(Theme *t, int size) {
  for (int k = 0; k < 2; k++)
    if (t->order[k] && t->ordsize[k] == size)
      return t->order[k];
  int k = t->order[0] ? 1 : 0;
  g_free(t->order[k]);
  int *o = g_new(int, t->ndirs + 1);
  for (int i = 0; i < t->ndirs; i++)
    o[i] = i;
  for (int i = 1; i < t->ndirs; i++)
    for (int j = i; j > 0; j--) {
      const IDir *a = &t->dirs[o[j - 1]], *b = &t->dirs[o[j]];
      int da = dirdist(a, size), db = dirdist(b, size);
      if (db < da || (db == da && b->size > a->size)) {
        int x = o[j];
        o[j] = o[j - 1];
        o[j - 1] = x;
      } else
        break;
    }
  t->order[k] = o;
  t->ordsize[k] = size;
  return o;
}

static char *icon_file(const char *name, int size) {
  if (name[0] == '/')
    return access(name, R_OK) == 0 && g_str_has_suffix(name, ".png")
               ? g_strdup(name)
               : NULL;
  char *png = g_str_has_suffix(name, ".png") ? g_strdup(name)
                                             : g_strconcat(name, ".png", NULL);
  for (int i = 0; i < nthemes; i++) {
    Theme *t = &themes[i];
    int *o = theme_order(t, size);
    for (int j = 0; j < t->ndirs; j++)
      for (int r = 0; r < t->nroots; r++) {
        char *p = g_build_filename(t->roots[r], t->dirs[o[j]].dir, png, NULL);
        if (access(p, R_OK) == 0) {
          g_free(png);
          return p;
        }
        g_free(p);
      }
  }
  char *p = g_build_filename("/usr/share/pixmaps", png, NULL);
  g_free(png);
  if (access(p, R_OK) == 0)
    return p;
  g_free(p);
  return NULL;
}

static cairo_surface_t *icon(const char *name, int size) {
  if (!name || !*name || !cfg.icons)
    return NULL;
  char *key = g_strdup_printf("%d:%s", size, name);
  cairo_surface_t *s = g_hash_table_lookup(iconcache, key);
  if (s) {
    g_free(key);
    return s == noicon ? NULL : s;
  }
  char *f = g_strdup(g_hash_table_lookup(iconpaths, key));
  if (!f) {
    load_themes();
    f = icon_file(name, size);
    g_hash_table_insert(iconpaths, g_strdup(key), g_strdup(f ? f : ""));
    iconsdirty = 1;
  } else if (!*f) {
    g_free(f);
    f = NULL;
  }
  s = noicon;
  if (f) {
    cairo_surface_t *c = cairo_image_surface_create_from_png(f);
    if (cairo_surface_status(c) == CAIRO_STATUS_SUCCESS &&
        cairo_image_surface_get_width(c) > 0)
      s = c;
    else
      cairo_surface_destroy(c);
    g_free(f);
  }
  g_hash_table_insert(iconcache, key, s);
  return s == noicon ? NULL : s;
}

static void draw_icon(cairo_t *cr, cairo_surface_t *s, double x, double y,
                      int size) {
  int iw = cairo_image_surface_get_width(s),
      ih = cairo_image_surface_get_height(s);
  double f = (double)size * scale / iw;
  int crisp =
      fabs(f - round(f)) < 0.01 || (f < 1 && fabs(1 / f - round(1 / f)) < 0.01);
  cairo_save(cr);
  cairo_translate(cr, x, y);
  cairo_scale(cr, (double)size / iw, (double)size / ih);
  cairo_set_source_surface(cr, s, 0, 0);
  cairo_pattern_set_filter(cairo_get_source(cr),
                           crisp ? CAIRO_FILTER_NEAREST : CAIRO_FILTER_GOOD);
  cairo_paint(cr);
  cairo_restore(cr);
}

static int isword(const Ustr *h, int i) {
  return i == 0 || !g_unichar_isalnum(h->c[i - 1]);
}

static int find(const Ustr *t, const Ustr *h, int *pos) {
  int best = 0;
  *pos = -1;
  for (int i = 0; i + t->n <= h->n; i++) {
    if (memcmp(h->c + i, t->c, t->n * sizeof(gunichar)))
      continue;
    int s = i == 0 ? 3 : isword(h, i) ? 2 : 1;
    if (s > best) {
      best = s;
      *pos = i;
      if (s == 3)
        break;
    }
  }
  return best;
}

static int fuzzy(const Ustr *t, const Ustr *h, Item *it) {
  int j = 0, gaps = 0, last = -1, n0 = it->nhl;
  for (int i = 0; i < h->n && j < t->n; i++)
    if (h->c[i] == t->c[j]) {
      if (last >= 0)
        gaps += i - last - 1;
      last = i;
      if (it->nhl < 64)
        it->hl[it->nhl++] = i;
      j++;
    }
  if (j < t->n) {
    it->nhl = n0;
    return 0;
  }
  return gaps;
}

static void mark(Item *it, int pos, int n) {
  for (int i = 0; i < n && it->nhl < 64; i++)
    it->hl[it->nhl++] = pos + i;
}

static int score_term(Item *it, const Ustr *t) {
  int pos, k = find(t, &it->uname, &pos);
  if (k) {
    mark(it, pos, t->n);
    if (k == 3 && t->n == it->uname.n)
      return 1000;
    return k == 3 ? 800 : k == 2 ? 600 : 400;
  }
  if (it->id) {
    k = find(t, &it->uid, &pos);
    if (k)
      return k >= 2 ? 350 : 250;
    int best = 0;
    k = find(t, &it->ugen, &pos);
    if (k)
      best = k >= 2 ? 300 : 200;
    k = find(t, &it->ukw, &pos);
    if (k && (k >= 2 ? 300 : 200) > best)
      best = k >= 2 ? 300 : 200;
    if (best)
      return best;
  }
  if (t->n >= 2) {
    int n0 = it->nhl;
    int g = fuzzy(t, &it->uname, it);
    if (it->nhl > n0 || g)
      return 100 - (g > 90 ? 90 : g);
  }
  return 0;
}

static int cmp_name(const void *a, const void *b) {
  const Item *x = *(Item *const *)a, *y = *(Item *const *)b;
  return strcmp(x->sortkey, y->sortkey);
}

static int cmp_recent(const void *a, const void *b) {
  const Item *x = *(Item *const *)a, *y = *(Item *const *)b;
  return x->last < y->last ? 1 : x->last > y->last ? -1 : 0;
}

static int cmp_fav(const void *a, const void *b) {
  return (*(Item *const *)a)->favpos - (*(Item *const *)b)->favpos;
}

static int cmp_score(const void *a, const void *b) {
  const Item *x = *(Item *const *)a, *y = *(Item *const *)b;
  if (x->score != y->score)
    return y->score - x->score;
  if (x->sortkey && y->sortkey)
    return strcmp(x->sortkey, y->sortkey);
  return x->index - y->index;
}

static int in_cat(const Item *it, int c) {
  switch (c) {
  case CAT_FAV:
    return it->fav;
  case CAT_RECENT:
    return it->last > 0;
  case CAT_ALL:
    return 1;
  default:
    return it->cat == c;
  }
}

static void ensure_visible(void) {
  int n = nview + runrow;
  if (sel >= n)
    sel = n - 1;
  if (sel < 0)
    sel = 0;
  if (sel < top)
    top = sel;
  if (sel >= top + lines)
    top = sel - lines + 1;
  if (top > n - lines)
    top = n - lines;
  if (top < 0)
    top = 0;
}

static void filter(void) {
  nview = 0;
  runrow = 0;
  for (int i = 0; i < nitems; i++)
    items[i]->nhl = 0;
  if (opt.promptonly)
    return;
  if (!query->len) {
    for (int i = 0; i < nitems; i++)
      if (opt.dmenu || in_cat(items[i], cat))
        view[nview++] = items[i];
    if (!opt.dmenu)
      qsort(view, nview, sizeof *view,
            cat == CAT_FAV      ? cmp_fav
            : cat == CAT_RECENT ? cmp_recent
                                : cmp_name);
    if (cat == CAT_RECENT && nview > 12)
      nview = 12;
    return;
  }
  char **terms = g_strsplit_set(query->str, " \t", -1);
  Ustr ut[16];
  int nt = 0;
  for (int i = 0; terms[i] && nt < 16; i++)
    if (*terms[i])
      ut[nt++] = ustr(terms[i]);
  g_strfreev(terms);
  long long now = time(NULL);
  for (int i = 0; i < nitems; i++) {
    Item *it = items[i];
    int total = 0;
    for (int t = 0; t < nt; t++) {
      int s = score_term(it, &ut[t]);
      if (!s) {
        total = 0;
        break;
      }
      total += s;
    }
    if (!total) {
      it->nhl = 0;
      continue;
    }
    if (!opt.dmenu) {
      total += (int)(log2(it->count + 1.0) * 30);
      if (it->last && now - it->last < 7 * 86400)
        total += 20;
    }
    it->score = total;
    view[nview++] = it;
  }
  for (int t = 0; t < nt; t++) {
    g_free(ut[t].c);
    g_free(ut[t].off);
  }
  qsort(view, nview, sizeof *view, cmp_score);
  if (!opt.dmenu && nt)
    runrow = 1;
}

static void refilter(void) {
  filter();
  sel = 0;
  top = 0;
  ensure_visible();
  dirty = 1;
}

static void visible_cats(void) {
  int has[NCAT] = {0};
  for (int i = 0; i < nitems; i++) {
    has[items[i]->cat] = 1;
    if (items[i]->last)
      has[CAT_RECENT] = 1;
  }
  has[CAT_FAV] = has[CAT_ALL] = 1;
  ncatorder = 0;
  for (int c = 0; c < NCAT; c++)
    if (has[c])
      catorder[ncatorder++] = c;
}

static PangoLayout *layout(cairo_t *cr, const char *text) {
  PangoLayout *l = pango_cairo_create_layout(cr);
  pango_layout_set_font_description(l, fontdesc);
  pango_layout_set_text(l, text, -1);
  pango_layout_set_single_paragraph_mode(l, TRUE);
  return l;
}

static void setup_font(void) {
  if (fontdesc)
    pango_font_description_free(fontdesc);
  fontdesc = parse_font(lowdpi > 0 && cfg.font_low ? cfg.font_low : cfg.font);
  cairo_surface_t *s = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, 1, 1);
  cairo_t *cr = cairo_create(s);
  PangoLayout *l = layout(cr, "M");
  PangoContext *pc = pango_layout_get_context(l);
  PangoFontMetrics *m = pango_context_get_metrics(pc, fontdesc, NULL);
  fh = (pango_font_metrics_get_ascent(m) + pango_font_metrics_get_descent(m) +
        PANGO_SCALE - 1) /
       PANGO_SCALE;
  cw = (pango_font_metrics_get_approximate_char_width(m) + PANGO_SCALE - 1) /
       PANGO_SCALE;
  pango_font_metrics_unref(m);
  g_object_unref(l);
  cairo_destroy(cr);
  cairo_surface_destroy(s);
}

static int text_width(const char *t) {
  cairo_surface_t *s = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, 1, 1);
  cairo_t *cr = cairo_create(s);
  PangoLayout *l = layout(cr, t);
  int w;
  pango_layout_get_pixel_size(l, &w, NULL);
  g_object_unref(l);
  cairo_destroy(cr);
  cairo_surface_destroy(s);
  return w;
}

static void relayout(void) {
  setup_font();
  pad = fh * 2 / 5 < 6 ? 6 : fh * 2 / 5;
  isz = cfg.icons && !opt.dmenu ? (fh >= 18 ? 32 : 16) : 0;
  ssz = cfg.icons ? 16 : 0;
  rh = (isz > fh ? isz : fh) + pad;
  srh = (ssz > fh ? ssz : fh) + pad;
  hh = fh + 2 * pad;
  ft = opt.dmenu ? 0 : fh + pad;
  sbw = pad < 8 ? 8 : pad;
  int chars = opt.width > 0 ? opt.width : cfg.width;
  lw = chars * cw + (isz ? isz + pad : 0) + 2 * pad + sbw;
  sw = 0;
  if (!opt.dmenu) {
    for (int i = 0; i < ncatorder; i++) {
      int w = text_width(cats[catorder[i]].name);
      if (w > sw)
        sw = w;
    }
    sw += (ssz ? ssz + pad : 0) + 2 * pad;
  }
  lines = opt.lines > 0 ? opt.lines : cfg.lines;
  if (opt.dmenu && opt.minimal && nitems < lines)
    lines = nitems;
  if (opt.promptonly)
    lines = 0;
  int margin = 2 * (opt.ym > 0 ? opt.ym : 8);
  for (;;) {
    bodyh = lines * rh;
    if (!opt.dmenu && ncatorder * srh > bodyh)
      bodyh = ncatorder * srh;
    H = 2 * cfg.bw + hh + bodyh + ft + (lines ? pad : 0);
    if (!availh || H <= availh - margin || lines <= 3)
      break;
    lines--;
  }
  W = 2 * cfg.bw + pad + lw + pad + (opt.dmenu ? 0 : 1 + pad + sw + pad);
  if (availw && W > availw - 16)
    W = availw - 16;
  listx = cfg.bw + pad;
  listy = cfg.bw + hh;
  sidex = listx + lw + pad + 1 + pad;
  ensure_visible();
}

static void rrect(cairo_t *cr, double x, double y, double w, double h,
                  double r) {
  if (r > h / 2)
    r = h / 2;
  if (r > w / 2)
    r = w / 2;
  cairo_new_sub_path(cr);
  cairo_arc(cr, x + w - r, y + r, r, -M_PI / 2, 0);
  cairo_arc(cr, x + w - r, y + h - r, r, 0, M_PI / 2);
  cairo_arc(cr, x + r, y + h - r, r, M_PI / 2, M_PI);
  cairo_arc(cr, x + r, y + r, r, M_PI, 3 * M_PI / 2);
  cairo_close_path(cr);
}

static void src(cairo_t *cr, const double *c, double a) {
  cairo_set_source_rgba(cr, c[0], c[1], c[2], c[3] * a);
}

static PangoAttribute *fg(const double *c, int start, int end) {
  PangoAttribute *a =
      pango_attr_foreground_new(c[0] * 65535, c[1] * 65535, c[2] * 65535);
  a->start_index = start;
  a->end_index = end;
  return a;
}

static void text_at(cairo_t *cr, PangoLayout *l, double x, double y, double h,
                    int w) {
  int lh;
  pango_layout_set_width(l, w > 0 ? w * PANGO_SCALE : -1);
  pango_layout_get_pixel_size(l, NULL, &lh);
  cairo_move_to(cr, x, y + (h - lh) / 2);
  pango_cairo_show_layout(cr, l);
}

static int cmp_short(const void *a, const void *b) {
  return *(const short *)a - *(const short *)b;
}

static const char *bullets(void) {
  static GString *b;
  if (!b)
    b = g_string_new(NULL);
  g_string_truncate(b, 0);
  glong n = g_utf8_strlen(query->str, query->len);
  for (glong i = 0; i < n; i++)
    g_string_append(b, "•");
  return b->str;
}

static void draw_row(cairo_t *cr, int r, double y) {
  int selected = r == sel;
  double x = listx, w = lw - sbw - pad / 2;
  if (selected) {
    src(cr, cfg.sel, 1);
    rrect(cr, x, y, w, rh, cfg.radius > 4 ? cfg.radius - 2 : cfg.radius);
    cairo_fill(cr);
  }
  const double *tc = selected ? cfg.seltext : cfg.text,
               *mc = selected ? cfg.selmatch : cfg.match;
  double tx = x + pad;
  if (r == nview) {
    char *t = g_strdup_printf("Run “%s”", query->str);
    PangoLayout *l = layout(cr, t);
    pango_layout_set_ellipsize(l, PANGO_ELLIPSIZE_END);
    src(cr, tc, 0.8);
    text_at(cr, l, tx + (isz ? isz + pad : 0), y, rh,
            x + w - tx - (isz ? isz + pad : 0) - pad);
    g_object_unref(l);
    g_free(t);
    return;
  }
  Item *it = view[r];
  if (isz) {
    cairo_surface_t *s = icon(it->icon, isz);
    if (!s)
      s = icon("application-x-executable", isz);
    if (s)
      draw_icon(cr, s, tx, y + (rh - isz) / 2.0, isz);
    tx += isz + pad;
  }
  int starw = it->fav && !opt.dmenu ? fh * 3 / 4 : 0;
  PangoLayout *l = layout(cr, it->name);
  pango_layout_set_ellipsize(l, PANGO_ELLIPSIZE_END);
  if (it->nhl) {
    qsort(it->hl, it->nhl, sizeof(short), cmp_short);
    PangoAttrList *al = pango_attr_list_new();
    for (int i = 0; i < it->nhl;) {
      int j = i;
      while (j + 1 < it->nhl && it->hl[j + 1] <= it->hl[j] + 1)
        j++;
      if (it->hl[j] < it->uname.n)
        pango_attr_list_insert(
            al, fg(mc, it->uname.off[it->hl[i]], it->uname.off[it->hl[j] + 1]));
      i = j + 1;
    }
    pango_layout_set_attributes(l, al);
    pango_attr_list_unref(al);
  }
  src(cr, tc, 1);
  text_at(cr, l, tx, y, rh, x + w - tx - pad - (starw ? starw + pad : 0));
  g_object_unref(l);
  if (starw) {
    double cx = x + w - pad - starw / 2.0, cy = y + rh / 2.0, ro = starw / 2.0,
           ri = ro * 0.42;
    for (int k = 0; k < 10; k++) {
      double a = -M_PI / 2 + k * M_PI / 5, r = k % 2 ? ri : ro;
      if (k)
        cairo_line_to(cr, cx + r * cos(a), cy + r * sin(a));
      else
        cairo_move_to(cr, cx + r * cos(a), cy + r * sin(a));
    }
    cairo_close_path(cr);
    src(cr, mc, 1);
    cairo_fill(cr);
  }
}

static void draw(cairo_t *cr) {
  cairo_set_operator(cr, CAIRO_OPERATOR_SOURCE);
  cairo_set_source_rgba(cr, 0, 0, 0, 0);
  cairo_paint(cr);
  cairo_set_operator(cr, CAIRO_OPERATOR_OVER);
  double b = cfg.bw;
  rrect(cr, b / 2, b / 2, W - b, H - b, cfg.radius);
  src(cr, cfg.bg, 1);
  cairo_fill_preserve(cr);
  if (b > 0) {
    cairo_set_line_width(cr, b);
    src(cr, cfg.border, 1);
    cairo_stroke(cr);
  } else
    cairo_new_path(cr);
  const char *prompt = opt.promptonly ? opt.prompt
                       : opt.prompt   ? opt.prompt
                       : opt.dmenu    ? "> "
                                      : "❯ ";
  PangoLayout *pl = layout(cr, prompt);
  int pw;
  pango_layout_get_pixel_size(pl, &pw, NULL);
  double hx = cfg.bw + pad, hy = cfg.bw;
  src(cr, cfg.border, 1);
  text_at(cr, pl, hx, hy, hh, -1);
  g_object_unref(pl);
  hx += pw;
  int avail = W - cfg.bw - pad - hx - 4;
  const char *qt = opt.password ? bullets() : query->str;
  int qw = 0;
  if (query->len) {
    PangoLayout *ql = layout(cr, qt);
    pango_layout_set_ellipsize(ql, PANGO_ELLIPSIZE_START);
    pango_layout_set_width(ql, avail * PANGO_SCALE);
    pango_layout_get_pixel_size(ql, &qw, NULL);
    src(cr, cfg.text, 1);
    text_at(cr, ql, hx, hy, hh, avail);
    g_object_unref(ql);
  } else {
    const char *ph = opt.placeholder ? opt.placeholder
                     : opt.dmenu     ? NULL
                                     : "Type to search";
    if (ph) {
      PangoLayout *ql = layout(cr, ph);
      pango_layout_set_ellipsize(ql, PANGO_ELLIPSIZE_END);
      src(cr, cfg.text, 0.45);
      text_at(cr, ql, hx + 3, hy, hh, avail - 3);
      g_object_unref(ql);
    }
  }
  src(cr, cfg.text, 0.9);
  cairo_rectangle(cr, hx + qw + 1, hy + (hh - fh) / 2.0, 2, fh);
  cairo_fill(cr);
  if (!lines)
    return;
  src(cr, cfg.border, 0.5);
  cairo_rectangle(cr, cfg.bw + pad, listy - 1, W - 2 * (cfg.bw + pad), 1);
  cairo_fill(cr);
  int n = nview + runrow;
  cairo_save(cr);
  cairo_rectangle(cr, listx, listy, lw, lines * rh);
  cairo_clip(cr);
  for (int r = top; r < n && r < top + lines; r++)
    draw_row(cr, r, listy + (r - top) * rh);
  cairo_restore(cr);
  if (!n && (query->len || !opt.dmenu)) {
    const char *msg = query->len ? "No matches"
                      : cat == CAT_FAV
                          ? "Right-click or Ctrl+F to add favourites"
                          : "Nothing here yet";
    PangoLayout *l = layout(cr, msg);
    pango_layout_set_ellipsize(l, PANGO_ELLIPSIZE_END);
    src(cr, cfg.text, 0.5);
    text_at(cr, l, listx + pad, listy, rh, lw - 2 * pad);
    g_object_unref(l);
  }
  if (n > lines) {
    double tx = listx + lw - sbw, th = lines * rh;
    src(cr, cfg.text, 0.08);
    rrect(cr, tx, listy + 2, sbw, th - 4, sbw / 2.0);
    cairo_fill(cr);
    double hgt = th * lines / n;
    if (hgt < rh / 2.0)
      hgt = rh / 2.0;
    double ty = listy + (th - hgt) * top / (n - lines);
    src(cr, cfg.border, dragging ? 1 : 0.8);
    rrect(cr, tx + 1, ty + 2, sbw - 2, hgt - 4, (sbw - 2) / 2.0);
    cairo_fill(cr);
  }
  if (opt.dmenu)
    return;
  src(cr, cfg.border, 0.5);
  cairo_rectangle(cr, sidex - pad - 1, listy + pad / 2, 1, bodyh - pad);
  cairo_fill(cr);
  for (int i = 0; i < ncatorder; i++) {
    int c = catorder[i];
    double y = listy + i * srh;
    int cur = c == cat && !query->len;
    if (cur || c == hovercat) {
      src(cr, cur ? cfg.sel : cfg.text, cur ? 0.7 : 0.12);
      rrect(cr, sidex, y, sw, srh,
            cfg.radius > 4 ? cfg.radius - 2 : cfg.radius);
      cairo_fill(cr);
    }
    double x = sidex + pad;
    if (ssz) {
      cairo_surface_t *s = icon(cats[c].icon, ssz);
      if (!s && c == CAT_ALL)
        s = icon("applications-other", ssz);
      if (s)
        draw_icon(cr, s, x, y + (srh - ssz) / 2.0, ssz);
      x += ssz + pad;
    }
    PangoLayout *l = layout(cr, cats[c].name);
    src(cr, cur ? cfg.seltext : cfg.text, query->len ? 0.6 : 1);
    text_at(cr, l, x, y, srh, -1);
    g_object_unref(l);
  }
  const char *foot = NULL;
  char *tmp = NULL;
  if (sel < nview && view[sel]->comment && *view[sel]->comment)
    foot = view[sel]->comment;
  else if (sel == nview && runrow)
    foot = "Runs the command";
  else
    foot = (tmp = g_strdup("Enter: start   ←/→: category   Ctrl+F: favourite"));
  PangoLayout *l = layout(cr, foot);
  pango_layout_set_ellipsize(l, PANGO_ELLIPSIZE_END);
  src(cr, cfg.text, 0.6);
  text_at(cr, l, cfg.bw + pad, listy + bodyh + pad / 2.0, ft,
          W - 2 * (cfg.bw + pad));
  g_object_unref(l);
  g_free(tmp);
}

static void buffer_release(void *data, struct wl_buffer *b) {
  (void)b;
  ((struct buffer *)data)->busy = 0;
}

static const struct wl_buffer_listener buffer_listener = {.release =
                                                              buffer_release};

static void buffer_free(struct buffer *b) {
  if (b->b)
    wl_buffer_destroy(b->b);
  if (b->cs)
    cairo_surface_destroy(b->cs);
  if (b->data)
    munmap(b->data, b->size);
  memset(b, 0, sizeof *b);
}

static struct wl_buffer *shm_buffer(int w, int h, void **data, size_t *size) {
  int stride = w * 4;
  *size = (size_t)stride * h;
  int fd = memfd_create("tiny-menu", MFD_CLOEXEC);
  if (fd < 0 || ftruncate(fd, *size) < 0) {
    if (fd >= 0)
      close(fd);
    return NULL;
  }
  *data = mmap(NULL, *size, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  if (*data == MAP_FAILED) {
    close(fd);
    return NULL;
  }
  struct wl_shm_pool *pool = wl_shm_create_pool(shm, fd, *size);
  struct wl_buffer *b =
      wl_shm_pool_create_buffer(pool, 0, w, h, stride, WL_SHM_FORMAT_ARGB8888);
  wl_shm_pool_destroy(pool);
  close(fd);
  return b;
}

static struct buffer *get_buffer(int w, int h) {
  for (int i = 0; i < 3; i++)
    if (!bufs[i].busy && bufs[i].b && (bufs[i].w != w || bufs[i].h != h))
      buffer_free(&bufs[i]);
  for (int i = 0; i < 3; i++)
    if (!bufs[i].busy && bufs[i].b)
      return &bufs[i];
  for (int i = 0; i < 3; i++)
    if (!bufs[i].b) {
      struct buffer *b = &bufs[i];
      b->b = shm_buffer(w, h, &b->data, &b->size);
      if (!b->b)
        return NULL;
      wl_buffer_add_listener(b->b, &buffer_listener, b);
      b->cs = cairo_image_surface_create_for_data(b->data, CAIRO_FORMAT_ARGB32,
                                                  w, h, w * 4);
      b->w = w;
      b->h = h;
      return b;
    }
  return NULL;
}

static void render(void) {
  if (!configured || !dirty)
    return;
  struct buffer *b = get_buffer(W * scale, H * scale);
  if (!b)
    return;
  dirty = 0;
  cairo_t *cr = cairo_create(b->cs);
  cairo_scale(cr, scale, scale);
  draw(cr);
  cairo_destroy(cr);
  cairo_surface_flush(b->cs);
  b->busy = 1;
  wl_surface_set_buffer_scale(surf, scale);
  wl_surface_attach(surf, b->b, 0, 0);
  wl_surface_damage_buffer(surf, 0, 0, b->w, b->h);
  wl_surface_commit(surf);
}

static void finish(int st) {
  status = st;
  done = 1;
}

static void add_words(GPtrArray *a, const char *s) {
  int argc;
  char **argv;
  if (s && *s && g_shell_parse_argv(s, &argc, &argv, NULL)) {
    for (int i = 0; i < argc; i++)
      g_ptr_array_add(a, argv[i]);
    g_free(argv);
  }
}

static GPtrArray *exec_args(Item *it) {
  GPtrArray *words = g_ptr_array_new();
  GString *w = NULL;
  int quoted = 0;
  for (const char *p = it->exec;; p++) {
    if (!*p || (!quoted && (*p == ' ' || *p == '\t'))) {
      if (w)
        g_ptr_array_add(words, g_string_free(w, FALSE));
      w = NULL;
      if (!*p)
        break;
      continue;
    }
    if (!w)
      w = g_string_new(NULL);
    if (*p == '"') {
      quoted = !quoted;
      continue;
    }
    if (*p == '\\' && p[1] && (!quoted || strchr("\"`$\\", p[1]))) {
      g_string_append_c(w, *++p);
      continue;
    }
    g_string_append_c(w, *p);
  }
  GPtrArray *a = g_ptr_array_new();
  for (guint i = 0; i < words->len; i++) {
    char *s = words->pdata[i];
    if (!strcmp(s, "%i")) {
      if (it->icon && *it->icon) {
        g_ptr_array_add(a, g_strdup("--icon"));
        g_ptr_array_add(a, g_strdup(it->icon));
      }
      g_free(s);
      continue;
    }
    if (strlen(s) == 2 && s[0] == '%' && strchr("fFuUdDnNvm", s[1])) {
      g_free(s);
      continue;
    }
    GString *o = g_string_new(NULL);
    for (const char *p = s; *p; p++) {
      if (*p != '%' || !p[1]) {
        g_string_append_c(o, *p);
        continue;
      }
      p++;
      if (*p == '%')
        g_string_append_c(o, '%');
      else if (*p == 'c')
        g_string_append(o, it->name);
      else if (*p == 'k')
        g_string_append(o, it->file);
    }
    g_ptr_array_add(a, g_string_free(o, FALSE));
    g_free(s);
  }
  g_ptr_array_free(words, TRUE);
  return a;
}

static void spawn(GPtrArray *a, const char *dir, Item *it) {
  g_ptr_array_add(a, NULL);
  pid_t pid = fork();
  if (pid == 0) {
    setsid();
    signal(SIGCHLD, SIG_DFL);
    signal(SIGPIPE, SIG_DFL);
    if (!dir || !*dir || chdir(dir) < 0)
      if (chdir(g_get_home_dir()) < 0)
        _exit(127);
    if (it) {
      setenv("DESKTOP_ENTRY_ID", it->id, 1);
      setenv("DESKTOP_ENTRY_NAME", it->cname ? it->cname : it->name, 1);
      setenv("DESKTOP_ENTRY_NAME_L", it->name, 1);
    }
    int fd = open("/dev/null", O_RDONLY);
    if (fd > 0) {
      dup2(fd, 0);
      close(fd);
    }
    execvp(((char **)a->pdata)[0], (char **)a->pdata);
    _exit(127);
  }
}

static void launch(Item *it) {
  GPtrArray *a = g_ptr_array_new();
  add_words(a, cfg.launch_prefix);
  if (it->terminal)
    add_words(a, cfg.terminal);
  GPtrArray *e = exec_args(it);
  if (!e->len) {
    g_ptr_array_free(e, TRUE);
    g_ptr_array_free(a, TRUE);
    return;
  }
  for (guint i = 0; i < e->len; i++)
    g_ptr_array_add(a, e->pdata[i]);
  g_ptr_array_free(e, FALSE);
  spawn(a, it->path, it);
  it->count++;
  it->last = time(NULL);
  save_history();
}

static void run_query(void) {
  GPtrArray *a = g_ptr_array_new();
  add_words(a, cfg.launch_prefix);
  g_ptr_array_add(a, "/bin/sh");
  g_ptr_array_add(a, "-c");
  g_ptr_array_add(a, query->str);
  spawn(a, NULL, NULL);
}

static void activate(int custom) {
  int n = nview + runrow;
  if (opt.dmenu) {
    if (opt.promptonly || opt.password) {
      printf("%s\n", query->str);
      finish(0);
    } else if (!custom && n && sel < nview) {
      if (opt.index)
        printf("%d\n", view[sel]->index);
      else
        printf("%s\n", view[sel]->name);
      finish(0);
    } else if (!opt.onlymatch && !opt.index && (query->len || custom)) {
      printf("%s\n", query->str);
      finish(0);
    }
    return;
  }
  if (!n)
    return;
  if (sel == nview)
    run_query();
  else
    launch(view[sel]);
  finish(0);
}

static void move(int d, int wrap) {
  int n = nview + runrow;
  if (!n)
    return;
  if (wrap)
    sel = ((sel + d) % n + n) % n;
  else
    sel += d;
  ensure_visible();
  dirty = 1;
}

static void set_cat(int c) {
  if (c == cat && !query->len)
    return;
  cat = c;
  g_string_truncate(query, 0);
  refilter();
}

static void step_cat(int d) {
  int i = 0;
  while (i < ncatorder && catorder[i] != cat)
    i++;
  i = ((i + d) % ncatorder + ncatorder) % ncatorder;
  cat = -1;
  set_cat(catorder[i]);
}

static void toggle_fav(int r) {
  if (opt.dmenu || r < 0 || r >= nview)
    return;
  Item *it = view[r];
  if (it->fav) {
    it->fav = 0;
    int j = 0;
    for (int i = 0; i < nfavs; i++)
      if (strcmp(favs[i], it->id))
        favs[j++] = favs[i];
      else
        g_free(favs[i]);
    nfavs = j;
  } else {
    it->fav = 1;
    favs = g_renew(char *, favs, nfavs + 1);
    favs[nfavs++] = g_strdup(it->id);
  }
  for (int i = 0; i < nfavs; i++) {
    Item *f = find_id(favs[i]);
    if (f)
      f->favpos = i;
  }
  save_favs();
  visible_cats();
  if (cat == CAT_FAV && !query->len) {
    int s = sel;
    filter();
    sel = s;
    ensure_visible();
  }
  dirty = 1;
}

static void forget(int r) {
  if (opt.dmenu || r < 0 || r >= nview || !view[r]->count)
    return;
  view[r]->count = 0;
  view[r]->last = 0;
  save_history();
  int s = sel;
  visible_cats();
  if (cat == CAT_RECENT && !query->len)
    filter();
  sel = s;
  ensure_visible();
  dirty = 1;
}

static void del_char(void) {
  if (!query->len)
    return;
  char *p = g_utf8_find_prev_char(query->str, query->str + query->len);
  g_string_truncate(query, p ? (gsize)(p - query->str) : 0);
  refilter();
}

static void del_word(void) {
  gsize n = query->len;
  while (n && query->str[n - 1] == ' ')
    n--;
  while (n && query->str[n - 1] != ' ')
    n--;
  g_string_truncate(query, n);
  refilter();
}

static void key(uint32_t code, int repeat) {
  xkb_keysym_t sym = xkb_state_key_get_one_sym(xst, code + 8);
  int ctrl = xkb_state_mod_name_is_active(xst, XKB_MOD_NAME_CTRL,
                                          XKB_STATE_MODS_EFFECTIVE) > 0;
  int shift = xkb_state_mod_name_is_active(xst, XKB_MOD_NAME_SHIFT,
                                           XKB_STATE_MODS_EFFECTIVE) > 0;
  int alt = xkb_state_mod_name_is_active(xst, XKB_MOD_NAME_ALT,
                                         XKB_STATE_MODS_EFFECTIVE) > 0;
  int logo = xkb_state_mod_name_is_active(xst, XKB_MOD_NAME_LOGO,
                                          XKB_STATE_MODS_EFFECTIVE) > 0;
  switch (sym) {
  case XKB_KEY_Escape:
    if (!repeat)
      finish(1);
    return;
  case XKB_KEY_Return:
  case XKB_KEY_KP_Enter:
    if (!repeat)
      activate(shift);
    return;
  case XKB_KEY_Up:
  case XKB_KEY_KP_Up:
    move(-1, !repeat);
    return;
  case XKB_KEY_Down:
  case XKB_KEY_KP_Down:
    move(1, !repeat);
    return;
  case XKB_KEY_ISO_Left_Tab:
    move(-1, 1);
    return;
  case XKB_KEY_Tab:
    move(shift ? -1 : 1, 1);
    return;
  case XKB_KEY_Page_Up:
  case XKB_KEY_KP_Page_Up:
    move(-lines, 0);
    return;
  case XKB_KEY_Page_Down:
  case XKB_KEY_KP_Page_Down:
    move(lines, 0);
    return;
  case XKB_KEY_Home:
  case XKB_KEY_KP_Home:
    move(-sel, 0);
    return;
  case XKB_KEY_End:
  case XKB_KEY_KP_End:
    move(nview + runrow, 0);
    return;
  case XKB_KEY_Left:
  case XKB_KEY_KP_Left:
    if (!opt.dmenu)
      step_cat(-1);
    return;
  case XKB_KEY_Right:
  case XKB_KEY_KP_Right:
    if (!opt.dmenu)
      step_cat(1);
    return;
  case XKB_KEY_BackSpace:
    if (ctrl)
      del_word();
    else
      del_char();
    return;
  case XKB_KEY_Delete:
  case XKB_KEY_KP_Delete:
    if (shift)
      forget(sel);
    return;
  case XKB_KEY_Menu:
    if (!repeat)
      toggle_fav(sel);
    return;
  }
  if (ctrl) {
    switch (xkb_keysym_to_lower(sym)) {
    case XKB_KEY_g:
    case XKB_KEY_c:
    case XKB_KEY_q:
      finish(1);
      break;
    case XKB_KEY_u:
      g_string_truncate(query, 0);
      refilter();
      break;
    case XKB_KEY_w:
      del_word();
      break;
    case XKB_KEY_p:
    case XKB_KEY_k:
      move(-1, 1);
      break;
    case XKB_KEY_n:
    case XKB_KEY_j:
      move(1, 1);
      break;
    case XKB_KEY_f:
      if (!repeat)
        toggle_fav(sel);
      break;
    case XKB_KEY_m:
      if (!repeat)
        activate(0);
      break;
    }
    return;
  }
  if (alt || logo)
    return;
  char buf[64];
  int n = xkb_state_key_get_utf8(xst, code + 8, buf, sizeof buf);
  if (n <= 0 || (unsigned char)buf[0] < 0x20 || buf[0] == 0x7f)
    return;
  g_string_append(query, buf);
  refilter();
}

static void arm(int fd, int first_ms, int every_ms) {
  struct itimerspec ts = {
      .it_value = {first_ms / 1000, (long)(first_ms % 1000) * 1000000},
      .it_interval = {every_ms / 1000, (long)(every_ms % 1000) * 1000000},
  };
  timerfd_settime(fd, 0, &ts, NULL);
}

static void kb_keymap(void *d, struct wl_keyboard *k, uint32_t fmt, int fd,
                      uint32_t size) {
  (void)d;
  (void)k;
  if (fmt != WL_KEYBOARD_KEYMAP_FORMAT_XKB_V1) {
    close(fd);
    return;
  }
  char *s = mmap(NULL, size, PROT_READ, MAP_PRIVATE, fd, 0);
  close(fd);
  if (s == MAP_FAILED)
    return;
  struct xkb_keymap *m = xkb_keymap_new_from_string(
      xctx, s, XKB_KEYMAP_FORMAT_TEXT_V1, XKB_KEYMAP_COMPILE_NO_FLAGS);
  munmap(s, size);
  if (!m)
    return;
  if (xst)
    xkb_state_unref(xst);
  if (xmap)
    xkb_keymap_unref(xmap);
  xmap = m;
  xst = xkb_state_new(m);
}

static void kb_enter(void *d, struct wl_keyboard *k, uint32_t s,
                     struct wl_surface *sf, struct wl_array *keys) {
  (void)d;
  (void)k;
  (void)s;
  (void)keys;
  if (sf == surf)
    arm(leavefd, 0, 0);
}

static void kb_leave(void *d, struct wl_keyboard *k, uint32_t s,
                     struct wl_surface *sf) {
  (void)d;
  (void)k;
  (void)s;
  repkey = 0;
  arm(repfd, 0, 0);
  if (sf == surf)
    arm(leavefd, 200, 0);
}

static void kb_key(void *d, struct wl_keyboard *k, uint32_t serial,
                   uint32_t time, uint32_t code, uint32_t state) {
  (void)d;
  (void)k;
  (void)serial;
  (void)time;
  if (!xst)
    return;
  if (state == WL_KEYBOARD_KEY_STATE_PRESSED) {
    key(code, 0);
    if (reprate > 0 && xkb_keymap_key_repeats(xmap, code + 8)) {
      repkey = code;
      arm(repfd, repdelay, 1000 / reprate);
    }
  } else if (code == repkey) {
    repkey = 0;
    arm(repfd, 0, 0);
  }
}

static void kb_mods(void *d, struct wl_keyboard *k, uint32_t serial,
                    uint32_t dep, uint32_t lat, uint32_t lock, uint32_t group) {
  (void)d;
  (void)k;
  (void)serial;
  if (xst)
    xkb_state_update_mask(xst, dep, lat, lock, 0, 0, group);
}

static void kb_repeat(void *d, struct wl_keyboard *k, int32_t rate,
                      int32_t delay) {
  (void)d;
  (void)k;
  reprate = rate;
  repdelay = delay;
}

static const struct wl_keyboard_listener kb_listener = {
    .keymap = kb_keymap,
    .enter = kb_enter,
    .leave = kb_leave,
    .key = kb_key,
    .modifiers = kb_mods,
    .repeat_info = kb_repeat,
};

enum { HIT_NONE, HIT_ROW, HIT_THUMB, HIT_TRACK, HIT_CAT, HIT_OTHER };

static int hit(double x, double y, int *idx) {
  *idx = -1;
  if (x < 0 || y < 0 || x >= W || y >= H)
    return HIT_NONE;
  int n = nview + runrow;
  if (lines && y >= listy && y < listy + lines * rh) {
    if (n > lines && x >= listx + lw - sbw - 2 && x < listx + lw + pad / 2.0) {
      double th = lines * rh, hgt = th * lines / n;
      if (hgt < rh / 2.0)
        hgt = rh / 2.0;
      double ty = listy + (th - hgt) * top / (n - lines);
      *idx = y < ty ? -1 : y >= ty + hgt ? 1 : 0;
      return *idx ? HIT_TRACK : HIT_THUMB;
    }
    if (x >= listx && x < listx + lw - sbw) {
      int r = top + (int)((y - listy) / rh);
      if (r < n) {
        *idx = r;
        return HIT_ROW;
      }
      return HIT_OTHER;
    }
  }
  if (!opt.dmenu && y >= listy && x >= sidex && x < sidex + sw) {
    int i = (int)((y - listy) / srh);
    if (i < ncatorder) {
      *idx = catorder[i];
      return HIT_CAT;
    }
  }
  return HIT_OTHER;
}

static void set_cursor(uint32_t serial) {
  if (shapedev) {
    wp_cursor_shape_device_v1_set_shape(
        shapedev, serial, WP_CURSOR_SHAPE_DEVICE_V1_SHAPE_DEFAULT);
    return;
  }
  if (!curtheme) {
    const char *sz = getenv("XCURSOR_SIZE");
    curtheme = wl_cursor_theme_load(getenv("XCURSOR_THEME"),
                                    (sz ? atoi(sz) : 24) * scale, shm);
    cursurf = wl_compositor_create_surface(comp);
  }
  struct wl_cursor *c =
      curtheme ? wl_cursor_theme_get_cursor(curtheme, "left_ptr") : NULL;
  if (!c)
    c = curtheme ? wl_cursor_theme_get_cursor(curtheme, "default") : NULL;
  if (!c || !c->image_count)
    return;
  struct wl_cursor_image *im = c->images[0];
  wl_surface_set_buffer_scale(cursurf, scale);
  wl_surface_attach(cursurf, wl_cursor_image_get_buffer(im), 0, 0);
  wl_surface_damage_buffer(cursurf, 0, 0, im->width, im->height);
  wl_surface_commit(cursurf);
  wl_pointer_set_cursor(ptr, serial, cursurf, im->hotspot_x / scale,
                        im->hotspot_y / scale);
}

static void scroll_to(int t) {
  int n = nview + runrow;
  if (t > n - lines)
    t = n - lines;
  if (t < 0)
    t = 0;
  if (t == top)
    return;
  top = t;
  if (sel < top)
    sel = top;
  if (sel >= top + lines)
    sel = top + lines - 1;
  dirty = 1;
}

static void drag_to(double y) {
  int n = nview + runrow;
  double th = lines * rh, hgt = th * lines / n;
  if (hgt < rh / 2.0)
    hgt = rh / 2.0;
  if (th - hgt <= 0)
    return;
  scroll_to(dragtop0 + (int)lround((y - dragy0) * (n - lines) / (th - hgt)));
}

static void motion(double x, double y) {
  px = x;
  py = y;
  if (dragging) {
    drag_to(y);
    return;
  }
  int idx, h = hit(x, y, &idx);
  int hc = h == HIT_CAT ? idx : -1;
  if (hc != hovercat) {
    hovercat = hc;
    dirty = 1;
    if (hc >= 0 && (hc != cat || query->len)) {
      dwellcat = hc;
      arm(dwellfd, 350, 0);
    } else {
      dwellcat = -1;
      arm(dwellfd, 0, 0);
    }
  }
  if (h == HIT_ROW && idx != sel) {
    sel = idx;
    dirty = 1;
  }
}

static void press(int button, double x, double y) {
  int idx, h = hit(x, y, &idx);
  if (button == BTN_LEFT) {
    switch (h) {
    case HIT_ROW:
      pressrow = idx;
      sel = idx;
      dirty = 1;
      break;
    case HIT_THUMB:
      dragging = 1;
      dragy0 = y;
      dragtop0 = top;
      dirty = 1;
      break;
    case HIT_TRACK:
      scroll_to(top + idx * lines);
      break;
    case HIT_CAT:
      dwellcat = -1;
      arm(dwellfd, 0, 0);
      set_cat(idx);
      break;
    }
  } else if (button == BTN_RIGHT && h == HIT_ROW) {
    sel = idx;
    toggle_fav(idx);
  } else if (button == BTN_MIDDLE && h == HIT_ROW && opt.dmenu) {
    sel = idx;
    activate(0);
  }
}

static void release(int button, double x, double y) {
  if (button != BTN_LEFT)
    return;
  if (dragging) {
    dragging = 0;
    dirty = 1;
    return;
  }
  int idx, h = hit(x, y, &idx);
  if (h == HIT_ROW && idx == pressrow) {
    sel = idx;
    activate(0);
  }
  pressrow = -1;
}

static void wheel(int steps) {
  if (opt.dmenu || (px >= 0 && px < sidex - pad)) {
    scroll_to(top + steps * 3);
    int idx;
    if (hit(px, py, &idx) == HIT_ROW && idx != sel) {
      sel = idx;
      dirty = 1;
    }
  } else if (!opt.dmenu)
    step_cat(steps > 0 ? 1 : -1);
}

static void p_enter(void *d, struct wl_pointer *p, uint32_t serial,
                    struct wl_surface *s, wl_fixed_t x, wl_fixed_t y) {
  (void)d;
  (void)p;
  pointer_serial = serial;
  pin_menu = s == surf;
  set_cursor(serial);
  if (pin_menu)
    motion(wl_fixed_to_double(x), wl_fixed_to_double(y));
}

static void p_leave(void *d, struct wl_pointer *p, uint32_t serial,
                    struct wl_surface *s) {
  (void)d;
  (void)p;
  (void)serial;
  (void)s;
  if (pin_menu) {
    px = py = -1;
    if (hovercat >= 0)
      dirty = 1;
    hovercat = dwellcat = -1;
    arm(dwellfd, 0, 0);
  }
  pin_menu = 0;
  dragging = 0;
}

static void p_motion(void *d, struct wl_pointer *p, uint32_t t, wl_fixed_t x,
                     wl_fixed_t y) {
  (void)d;
  (void)p;
  (void)t;
  if (pin_menu)
    motion(wl_fixed_to_double(x), wl_fixed_to_double(y));
}

static void p_button(void *d, struct wl_pointer *p, uint32_t serial, uint32_t t,
                     uint32_t button, uint32_t state) {
  (void)d;
  (void)p;
  (void)serial;
  (void)t;
  if (!pin_menu) {
    if (state == WL_POINTER_BUTTON_STATE_PRESSED)
      finish(1);
    return;
  }
  if (state == WL_POINTER_BUTTON_STATE_PRESSED)
    press(button, px, py);
  else
    release(button, px, py);
}

static void p_frame(void *d, struct wl_pointer *p);

static void p_axis(void *d, struct wl_pointer *p, uint32_t t, uint32_t axis,
                   wl_fixed_t v) {
  (void)d;
  (void)p;
  (void)t;
  if (axis != WL_POINTER_AXIS_VERTICAL_SCROLL || !pin_menu || axisdiscrete)
    return;
  axisacc += wl_fixed_to_double(v);
  if (wl_seat_get_version(seat) < WL_POINTER_FRAME_SINCE_VERSION)
    p_frame(NULL, p);
}

static void p_frame(void *d, struct wl_pointer *p) {
  (void)d;
  (void)p;
  axisdiscrete = 0;
  int steps = (int)(axisacc / 15);
  if (steps) {
    axisacc -= steps * 15;
    wheel(steps);
  }
}

static void p_axis_source(void *d, struct wl_pointer *p, uint32_t s) {
  (void)d;
  (void)p;
  (void)s;
}

static void p_axis_stop(void *d, struct wl_pointer *p, uint32_t t,
                        uint32_t axis) {
  (void)d;
  (void)p;
  (void)t;
  if (axis == WL_POINTER_AXIS_VERTICAL_SCROLL)
    axisacc = 0;
}

static void p_axis_discrete(void *d, struct wl_pointer *p, uint32_t axis,
                            int32_t steps) {
  (void)d;
  (void)p;
  if (axis != WL_POINTER_AXIS_VERTICAL_SCROLL || !pin_menu)
    return;
  axisacc = 0;
  axisdiscrete = 1;
  wheel(steps);
}

static const struct wl_pointer_listener p_listener = {
    .enter = p_enter,
    .leave = p_leave,
    .motion = p_motion,
    .button = p_button,
    .axis = p_axis,
    .frame = p_frame,
    .axis_source = p_axis_source,
    .axis_stop = p_axis_stop,
    .axis_discrete = p_axis_discrete,
};

static int touch_id = -1, touch_menu;

static void t_down(void *d, struct wl_touch *t, uint32_t serial, uint32_t time,
                   struct wl_surface *s, int32_t id, wl_fixed_t x,
                   wl_fixed_t y) {
  (void)d;
  (void)t;
  (void)serial;
  (void)time;
  if (touch_id >= 0)
    return;
  touch_id = id;
  touch_menu = s == surf;
  if (!touch_menu) {
    finish(1);
    return;
  }
  motion(wl_fixed_to_double(x), wl_fixed_to_double(y));
  press(BTN_LEFT, px, py);
}

static void t_up(void *d, struct wl_touch *t, uint32_t serial, uint32_t time,
                 int32_t id) {
  (void)d;
  (void)t;
  (void)serial;
  (void)time;
  if (id != touch_id)
    return;
  touch_id = -1;
  if (touch_menu)
    release(BTN_LEFT, px, py);
}

static void t_motion(void *d, struct wl_touch *t, uint32_t time, int32_t id,
                     wl_fixed_t x, wl_fixed_t y) {
  (void)d;
  (void)t;
  (void)time;
  if (id == touch_id && touch_menu)
    motion(wl_fixed_to_double(x), wl_fixed_to_double(y));
}

static void t_frame(void *d, struct wl_touch *t) {
  (void)d;
  (void)t;
}

static void t_cancel(void *d, struct wl_touch *t) {
  (void)d;
  (void)t;
  touch_id = -1;
  dragging = 0;
}

static const struct wl_touch_listener t_listener = {.down = t_down,
                                                    .up = t_up,
                                                    .motion = t_motion,
                                                    .frame = t_frame,
                                                    .cancel = t_cancel};

static void seat_caps(void *d, struct wl_seat *s, uint32_t caps) {
  (void)d;
  if ((caps & WL_SEAT_CAPABILITY_KEYBOARD) && !kbd) {
    kbd = wl_seat_get_keyboard(s);
    wl_keyboard_add_listener(kbd, &kb_listener, NULL);
  }
  if ((caps & WL_SEAT_CAPABILITY_POINTER) && !ptr) {
    ptr = wl_seat_get_pointer(s);
    wl_pointer_add_listener(ptr, &p_listener, NULL);
    if (shapemgr)
      shapedev = wp_cursor_shape_manager_v1_get_pointer(shapemgr, ptr);
  }
  if ((caps & WL_SEAT_CAPABILITY_TOUCH) && !touch) {
    touch = wl_seat_get_touch(s);
    wl_touch_add_listener(touch, &t_listener, NULL);
  }
}

static void seat_name(void *d, struct wl_seat *s, const char *n) {
  (void)d;
  (void)s;
  (void)n;
}

static const struct wl_seat_listener seat_listener = {.capabilities = seat_caps,
                                                      .name = seat_name};

static void out_geometry(void *d, struct wl_output *o, int32_t x, int32_t y,
                         int32_t mmw, int32_t mmh, int32_t sub,
                         const char *make, const char *model, int32_t tr) {
  (void)o;
  (void)x;
  (void)y;
  (void)mmh;
  (void)sub;
  (void)make;
  (void)model;
  (void)tr;
  ((struct output *)d)->mmw = mmw;
}

static void out_mode(void *d, struct wl_output *o, uint32_t flags, int32_t w,
                     int32_t h, int32_t r) {
  (void)o;
  (void)r;
  if (flags & WL_OUTPUT_MODE_CURRENT) {
    ((struct output *)d)->pw = w;
    ((struct output *)d)->ph = h;
  }
}

static void out_done(void *d, struct wl_output *o) {
  (void)d;
  (void)o;
}

static void out_scale(void *d, struct wl_output *o, int32_t f) {
  (void)o;
  ((struct output *)d)->scale = f;
}

static void out_name(void *d, struct wl_output *o, const char *n) {
  (void)d;
  (void)o;
  (void)n;
}

static void out_desc(void *d, struct wl_output *o, const char *n) {
  (void)d;
  (void)o;
  (void)n;
}

static const struct wl_output_listener out_listener = {
    .geometry = out_geometry,
    .mode = out_mode,
    .done = out_done,
    .scale = out_scale,
    .name = out_name,
    .description = out_desc,
};

static int output_lowdpi(struct output *o) {
  if (!o || o->mmw <= 0 || o->pw <= 0)
    return 0;
  return o->pw / (o->mmw / 25.4) < 72.0;
}

static void reg_global(void *d, struct wl_registry *r, uint32_t name,
                       const char *iface, uint32_t ver) {
  (void)d;
  if (!strcmp(iface, wl_compositor_interface.name))
    comp =
        wl_registry_bind(r, name, &wl_compositor_interface, ver < 4 ? ver : 4);
  else if (!strcmp(iface, wl_shm_interface.name))
    shm = wl_registry_bind(r, name, &wl_shm_interface, 1);
  else if (!strcmp(iface, wl_seat_interface.name) && !seat) {
    seat = wl_registry_bind(r, name, &wl_seat_interface, ver < 7 ? ver : 7);
    wl_seat_add_listener(seat, &seat_listener, NULL);
  } else if (!strcmp(iface, zwlr_layer_shell_v1_interface.name))
    lsh = wl_registry_bind(r, name, &zwlr_layer_shell_v1_interface,
                           ver < 4 ? ver : 4);
  else if (!strcmp(iface, wp_cursor_shape_manager_v1_interface.name))
    shapemgr =
        wl_registry_bind(r, name, &wp_cursor_shape_manager_v1_interface, 1);
  else if (!strcmp(iface, wp_viewporter_interface.name))
    viewporter = wl_registry_bind(r, name, &wp_viewporter_interface, 1);
  else if (!strcmp(iface, wl_output_interface.name)) {
    struct output *o = g_new0(struct output, 1);
    o->gname = name;
    o->scale = 1;
    o->o = wl_registry_bind(r, name, &wl_output_interface, ver < 4 ? ver : 4);
    wl_output_add_listener(o->o, &out_listener, o);
    o->next = outputs;
    outputs = o;
  }
}

static void reg_remove(void *d, struct wl_registry *r, uint32_t name) {
  (void)d;
  (void)r;
  (void)name;
}

static const struct wl_registry_listener reg_listener = {
    .global = reg_global, .global_remove = reg_remove};

static void apply_size(void) {
  relayout();
  zwlr_layer_surface_v1_set_size(lsurf, W, H);
  wl_surface_commit(surf);
  dirty = 1;
}

static void surf_enter(void *d, struct wl_surface *s, struct wl_output *wo) {
  (void)d;
  (void)s;
  for (struct output *o = outputs; o; o = o->next)
    if (o->o == wo) {
      int ld = output_lowdpi(o), sc = o->scale > 0 ? o->scale : 1;
      if (ld != lowdpi || sc != scale) {
        int relay = ld != lowdpi;
        lowdpi = ld;
        scale = sc;
        if (relay && cfg.font_low)
          apply_size();
        dirty = 1;
      }
    }
}

static void surf_leave(void *d, struct wl_surface *s, struct wl_output *o) {
  (void)d;
  (void)s;
  (void)o;
}

static const struct wl_surface_listener surf_listener = {.enter = surf_enter,
                                                         .leave = surf_leave};

static void l_configure(void *d, struct zwlr_layer_surface_v1 *l,
                        uint32_t serial, uint32_t w, uint32_t h) {
  (void)d;
  (void)w;
  (void)h;
  zwlr_layer_surface_v1_ack_configure(l, serial);
  configured = 1;
  dirty = 1;
}

static void l_closed(void *d, struct zwlr_layer_surface_v1 *l) {
  (void)d;
  (void)l;
  finish(1);
}

static const struct zwlr_layer_surface_v1_listener l_listener = {
    .configure = l_configure, .closed = l_closed};

static void c_configure(void *d, struct zwlr_layer_surface_v1 *l,
                        uint32_t serial, uint32_t w, uint32_t h) {
  (void)d;
  zwlr_layer_surface_v1_ack_configure(l, serial);
  int changed = (int)w != availw || (int)h != availh;
  availw = w;
  availh = h;
  if (!cbuf) {
    void *data;
    size_t size;
    cbuf = shm_buffer(1, 1, &data, &size);
    if (cbuf) {
      memset(data, 0, size);
      munmap(data, size);
    }
  }
  if (cbuf && w && h) {
    wp_viewport_set_destination(cview, w, h);
    wl_surface_attach(csurf, cbuf, 0, 0);
    wl_surface_damage(csurf, 0, 0, w, h);
  }
  wl_surface_commit(csurf);
  if (changed && cconfigured && lsurf && configured)
    apply_size();
  cconfigured = 1;
}

static const struct zwlr_layer_surface_v1_listener c_listener = {
    .configure = c_configure, .closed = l_closed};

static uint32_t parse_anchor(const char *s) {
  uint32_t t = ZWLR_LAYER_SURFACE_V1_ANCHOR_TOP,
           b = ZWLR_LAYER_SURFACE_V1_ANCHOR_BOTTOM;
  uint32_t l = ZWLR_LAYER_SURFACE_V1_ANCHOR_LEFT,
           r = ZWLR_LAYER_SURFACE_V1_ANCHOR_RIGHT;
  const struct {
    const char *n;
    uint32_t a;
  } m[] = {
      {"center", 0},
      {"top", t},
      {"bottom", b},
      {"left", l},
      {"right", r},
      {"top-left", t | l},
      {"top-right", t | r},
      {"bottom-left", b | l},
      {"bottom-right", b | r},
  };
  for (size_t i = 0; i < G_N_ELEMENTS(m); i++)
    if (!strcmp(s, m[i].n))
      return m[i].a;
  fprintf(stderr, "tiny-menu: unknown anchor: %s\n", s);
  exit(2);
}

static void usage(FILE *f) {
  fprintf(f, "usage: tiny-menu [--dmenu] [--index] [--only-match] "
             "[--minimal-lines] [--lines N] [--width N]\n"
             "                 [--prompt TEXT] [--prompt-only TEXT] "
             "[--placeholder TEXT] [--password]\n"
             "                 [--select-index N] [--anchor POS] [--x-margin "
             "N] [--y-margin N]\n");
}

static void parse_args(int argc, char **argv) {
  for (int i = 1; i < argc; i++) {
    char *a = argv[i], *v = NULL;
    char *eq = strncmp(a, "--", 2) ? NULL : strchr(a, '=');
    if (eq) {
      *eq = 0;
      v = eq + 1;
    }
#define VAL()                                                                  \
  (v ? v                                                                       \
   : i + 1 < argc                                                              \
       ? argv[++i]                                                             \
       : (fprintf(stderr, "tiny-menu: %s needs a value\n", a), exit(2), ""))
    if (!strcmp(a, "--dmenu") || !strcmp(a, "-d"))
      opt.dmenu = 1;
    else if (!strcmp(a, "--index"))
      opt.index = 1;
    else if (!strcmp(a, "--only-match"))
      opt.onlymatch = 1;
    else if (!strcmp(a, "--minimal-lines"))
      opt.minimal = 1;
    else if (!strcmp(a, "--password"))
      opt.password = 1;
    else if (!strcmp(a, "--lines") || !strcmp(a, "-l"))
      opt.lines = atoi(VAL());
    else if (!strcmp(a, "--width") || !strcmp(a, "-w"))
      opt.width = atoi(VAL());
    else if (!strcmp(a, "--prompt") || !strcmp(a, "-p"))
      opt.prompt = VAL();
    else if (!strcmp(a, "--prompt-only")) {
      opt.prompt = VAL();
      opt.promptonly = 1;
    } else if (!strcmp(a, "--placeholder"))
      opt.placeholder = VAL();
    else if (!strcmp(a, "--select-index"))
      opt.selidx = atoi(VAL());
    else if (!strcmp(a, "--anchor") || !strcmp(a, "-a"))
      opt.anchor = parse_anchor(VAL());
    else if (!strcmp(a, "--x-margin"))
      opt.xm = atoi(VAL());
    else if (!strcmp(a, "--y-margin"))
      opt.ym = atoi(VAL());
    else if (!strcmp(a, "--help") || !strcmp(a, "-h")) {
      usage(stdout);
      exit(0);
    } else {
      fprintf(stderr, "tiny-menu: unknown option: %s\n", a);
      usage(stderr);
      exit(2);
    }
#undef VAL
  }
  if (opt.promptonly || opt.password)
    opt.dmenu = 1;
}

static void loop(void) {
  struct pollfd fds[4] = {
      {wl_display_get_fd(dpy), POLLIN, 0},
      {repfd, POLLIN, 0},
      {dwellfd, POLLIN, 0},
      {leavefd, POLLIN, 0},
  };
  while (!done) {
    render();
    while (wl_display_prepare_read(dpy) != 0)
      wl_display_dispatch_pending(dpy);
    if (wl_display_flush(dpy) < 0 && errno != EAGAIN) {
      wl_display_cancel_read(dpy);
      break;
    }
    if (configured && !dirty)
      refresh_apps_cache();
    if (poll(fds, 4, -1) < 0) {
      wl_display_cancel_read(dpy);
      if (errno == EINTR)
        continue;
      break;
    }
    if (fds[0].revents & POLLIN) {
      if (wl_display_read_events(dpy) < 0)
        break;
    } else
      wl_display_cancel_read(dpy);
    if (fds[0].revents & (POLLERR | POLLHUP))
      break;
    if (wl_display_dispatch_pending(dpy) < 0)
      break;
    uint64_t n;
    if (fds[1].revents & POLLIN && read(repfd, &n, sizeof n) == sizeof n &&
        repkey)
      for (uint64_t i = 0; i < n && i < 8 && repkey && !done; i++)
        key(repkey, 1);
    if (fds[2].revents & POLLIN && read(dwellfd, &n, sizeof n) == sizeof n &&
        dwellcat >= 0 && dwellcat == hovercat) {
      set_cat(dwellcat);
      dwellcat = -1;
    }
    if (fds[3].revents & POLLIN && read(leavefd, &n, sizeof n) == sizeof n)
      finish(1);
  }
}

int main(int argc, char **argv) {
  setlocale(LC_ALL, "");
  parse_args(argc, argv);
  load_config();
  query = g_string_new(NULL);
  if (opt.dmenu)
    load_stdin();
  else
    load_apps();
  view = g_new(Item *, nitems + 1);
  if (!opt.dmenu) {
    visible_cats();
    cat = CAT_ALL;
    for (int i = 0; i < nitems; i++)
      if (items[i]->fav)
        cat = CAT_FAV;
  }
  dpy = wl_display_connect(NULL);
  if (!dpy) {
    fprintf(stderr, "tiny-menu: no Wayland display\n");
    return 2;
  }
  reg = wl_display_get_registry(dpy);
  wl_registry_add_listener(reg, &reg_listener, NULL);
  wl_display_roundtrip(dpy);
  if (!comp || !shm || !lsh) {
    fprintf(stderr, "tiny-menu: the compositor lacks wlr-layer-shell\n");
    return 2;
  }
  if (shapemgr && ptr && !shapedev)
    shapedev = wp_cursor_shape_manager_v1_get_pointer(shapemgr, ptr);
  wl_display_roundtrip(dpy);
  if (outputs && !outputs->next) {
    lowdpi = output_lowdpi(outputs);
    scale = outputs->scale > 0 ? outputs->scale : 1;
  }
  xctx = xkb_context_new(XKB_CONTEXT_NO_FLAGS);
  repfd = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
  dwellfd = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
  leavefd = timerfd_create(CLOCK_MONOTONIC, TFD_CLOEXEC | TFD_NONBLOCK);
  if (cfg.icons)
    read_icons_cache();
  if (viewporter) {
    csurf = wl_compositor_create_surface(comp);
    cview = wp_viewporter_get_viewport(viewporter, csurf);
    clsurf = zwlr_layer_shell_v1_get_layer_surface(
        lsh, csurf, NULL, ZWLR_LAYER_SHELL_V1_LAYER_TOP, "tiny-menu-backdrop");
    zwlr_layer_surface_v1_add_listener(clsurf, &c_listener, NULL);
    zwlr_layer_surface_v1_set_anchor(clsurf, 15);
    zwlr_layer_surface_v1_set_exclusive_zone(clsurf, -1);
    zwlr_layer_surface_v1_set_keyboard_interactivity(clsurf, 0);
    wl_surface_commit(csurf);
    wl_display_roundtrip(dpy);
  }
  if (!availh)
    for (struct output *o = outputs; o; o = o->next)
      if (!o->next || output_lowdpi(o) == lowdpi) {
        int s = o->scale > 0 ? o->scale : 1;
        availw = o->pw / s;
        availh = o->ph / s;
        break;
      }
  filter();
  if (opt.selidx >= 0)
    for (int i = 0; i < nview; i++)
      if (view[i]->index == opt.selidx)
        sel = i;
  relayout();
  surf = wl_compositor_create_surface(comp);
  wl_surface_add_listener(surf, &surf_listener, NULL);
  lsurf = zwlr_layer_shell_v1_get_layer_surface(
      lsh, surf, NULL, ZWLR_LAYER_SHELL_V1_LAYER_OVERLAY, "launcher");
  zwlr_layer_surface_v1_add_listener(lsurf, &l_listener, NULL);
  zwlr_layer_surface_v1_set_size(lsurf, W, H);
  zwlr_layer_surface_v1_set_anchor(lsurf, opt.anchor);
  zwlr_layer_surface_v1_set_margin(lsurf, opt.ym, opt.xm, opt.ym, opt.xm);
  zwlr_layer_surface_v1_set_exclusive_zone(lsurf, -1);
  zwlr_layer_surface_v1_set_keyboard_interactivity(
      lsurf, ZWLR_LAYER_SURFACE_V1_KEYBOARD_INTERACTIVITY_EXCLUSIVE);
  wl_surface_commit(surf);
  loop();
  write_icons_cache();
  if (lsurf)
    zwlr_layer_surface_v1_destroy(lsurf);
  if (clsurf)
    zwlr_layer_surface_v1_destroy(clsurf);
  wl_display_flush(dpy);
  fflush(stdout);
  return status;
}
