SHELL := /bin/sh
PYTHON ?= python3
BUILD_DIR ?= .work/build
export SOURCE_DATE_EPOCH := 1798243200
export FORCE_SOURCE_DATE := 1
export TZ := UTC
export TMPDIR := $(CURDIR)/.work/tmp
export PYTHONDONTWRITEBYTECODE := 1
OUT := output/pdf
SINGLE_DIR ?= .work/single

.PHONY: all pdf verify scales inspect source standalone reproduce archive

all: pdf

pdf:
	mkdir -p "$(BUILD_DIR)" "$(TMPDIR)" "$(OUT)"
	cd paper && latexmk -norc -g -pdf -halt-on-error -interaction=nonstopmode \
		-outdir="$(abspath $(BUILD_DIR))" main.tex
	cp "$(BUILD_DIR)/main.pdf" "$(OUT)/abel-mainline-a4.pdf"

verify:
	sha256sum --strict --check SHA256SUMS

scales:
	mkdir -p "$(TMPDIR)"
	$(PYTHON) -B tools/check_scales.py > .work/scales.txt
	cmp .work/scales.txt evidence/scales.txt
	cat .work/scales.txt

inspect:
	$(PYTHON) -B tools/onefile.py
	$(PYTHON) -B tools/check_document.py "$(BUILD_DIR)"

source:
	$(PYTHON) -B tools/onefile.py --write

standalone:
	$(PYTHON) -B tools/onefile.py
	mkdir -p "$(SINGLE_DIR)" "$(TMPDIR)"
	cp output/tex/abel-mainline-a4.tex "$(SINGLE_DIR)/"
	cd "$(SINGLE_DIR)" && latexmk -norc -g -pdf -halt-on-error \
		-interaction=nonstopmode abel-mainline-a4.tex
	cmp "$(SINGLE_DIR)/abel-mainline-a4.pdf" "$(OUT)/abel-mainline-a4.pdf"

reproduce:
	$(PYTHON) -B tools/restore.py

archive: verify
	$(PYTHON) -B tools/bundle.py --write
