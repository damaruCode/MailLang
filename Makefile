# Build the MailLang development.  The real Makefile is generated from
# _CoqProject by coq_makefile (both ship with the devshell):
#
#   nix develop -c make        build everything
#   nix develop -c make clean  remove build artifacts

all: Makefile.coq
	+$(MAKE) -f Makefile.coq all

clean: Makefile.coq
	+$(MAKE) -f Makefile.coq cleanall
	rm -f Makefile.coq Makefile.coq.conf

Makefile.coq: _CoqProject
	coq_makefile -f _CoqProject -o Makefile.coq

.PHONY: all clean

# Forward any other target (e.g. a single .vo file) to Makefile.coq.
%: Makefile.coq
	+$(MAKE) -f Makefile.coq $@

# ... but do not try to forward these.
Makefile _CoqProject: ;
