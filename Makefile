PREFIX ?= /usr
PKG_CONFIG ?= pkg-config
WAYLAND_SCANNER ?= wayland-scanner
PKGS = wayland-client wayland-cursor xkbcommon cairo pangocairo glib-2.0
CFLAGS ?= -O2
override CFLAGS += -std=gnu23 -Wall -Wextra -Ihatlib $(shell $(PKG_CONFIG) --cflags $(PKGS))
override LDLIBS += $(shell $(PKG_CONFIG) --libs $(PKGS)) -lm
XDG_SHELL = $(shell $(PKG_CONFIG) --variable=pkgdatadir wayland-protocols)/stable/xdg-shell/xdg-shell.xml
PROTOCOLS = wlr-layer-shell-unstable-v1 cursor-shape-v1 tablet-v2 viewporter xdg-shell
HEADERS = $(PROTOCOLS:%=hatlib/%-protocol.h)
SOURCES = $(PROTOCOLS:%=hatlib/%-protocol.c)

tiny-menu: tiny-menu.c $(HEADERS) $(SOURCES)
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ tiny-menu.c $(SOURCES) $(LDFLAGS) $(LDLIBS)

hatlib/xdg-shell-protocol.h:
	$(WAYLAND_SCANNER) client-header $(XDG_SHELL) $@

hatlib/xdg-shell-protocol.c:
	$(WAYLAND_SCANNER) private-code $(XDG_SHELL) $@

hatlib/%-protocol.h: hatlib/%.xml
	$(WAYLAND_SCANNER) client-header $< $@

hatlib/%-protocol.c: hatlib/%.xml
	$(WAYLAND_SCANNER) private-code $< $@

install: tiny-menu
	install -Dm755 tiny-menu $(DESTDIR)$(PREFIX)/bin/tiny-menu

clean:
	rm -f tiny-menu $(HEADERS) $(SOURCES)

.PHONY: install clean
