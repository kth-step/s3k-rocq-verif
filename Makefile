all: Makefile.rocq
	@+$(MAKE) -f Makefile.rocq all

clean: Makefile.rocq
	@+$(MAKE) -f Makefile.rocq cleanall
	@rm -f Makefile.rocq Makefile.rocq.conf

Makefile.rocq: _RocqProject
	$(ROCQBIN)rocq makefile -f _RocqProject -o Makefile.rocq

# Regenerate the shallow embedding theories/Barocq/S3K_ShallowR.v from src/
# with the Barocq compiler. Barocq needs the modules in dependency order.
BAROCQ ?= barocq
BRC_PLATFORM ?= qemu_virt
BRC_SOURCES := src/platform/$(BRC_PLATFORM).brc \
  $(addprefix src/,config.brc error.brc types.brc proc.brc sched.brc \
    exception.brc tsl.brc mon.brc mem.brc syscall.brc kernel.brc)
SHALLOW := theories/Barocq/S3K_ShallowR.v

shallow:
	@tmp=$$(mktemp -d) && \
	trap 'rm -rf "$$tmp"' EXIT && \
	$(BAROCQ) -gen-rocq -o S3K.c -odir "$$tmp" $(BRC_SOURCES) > "$$tmp/log" 2>&1; \
	if [ ! -f "$$tmp/S3K_ShallowR.v" ]; then \
	  cat "$$tmp/log" >&2; echo "Barocq did not generate S3K_ShallowR.v" >&2; exit 1; \
	fi; \
	cp "$$tmp/S3K_ShallowR.v" $(SHALLOW) && echo "Regenerated $(SHALLOW) ($(BRC_PLATFORM))"

force _RocqProject Makefile: ;

%: Makefile.rocq force
	@+$(MAKE) -f Makefile.rocq $@

.PHONY: all clean force shallow
