export SOURCE_DATE_EPOCH = 1797897600
export FORCE_SOURCE_DATE = 1

.PHONY: pdf
pdf:
	mkdir -p build
	cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../build bounded-intersections.tex
	cp build/bounded-intersections.pdf paper/bounded-intersections.pdf
