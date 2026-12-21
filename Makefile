PREFIX ?= /usr
PKG_CONFIG ?= pkg-config
PKGS = goat cairo pangocairo glib-2.0
CFLAGS ?= -O2
override CFLAGS += -std=gnu23 -Wall -Wextra $(shell $(PKG_CONFIG) --cflags $(PKGS) xkbcommon)
override LDLIBS += $(shell $(PKG_CONFIG) --libs $(PKGS)) -lm

tiny-menu: tiny-menu.c
	$(CC) $(CPPFLAGS) $(CFLAGS) -o $@ tiny-menu.c $(LDFLAGS) $(LDLIBS)

install: tiny-menu
	install -Dm755 tiny-menu $(DESTDIR)$(PREFIX)/bin/tiny-menu

clean:
	rm -f tiny-menu

.PHONY: install clean
