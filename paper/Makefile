# make         builds paper.pdf
# make clean   removes the build files, but not paper.pdf
#
# Needs TeX Live (or MacTeX) with latexmk. A TeX Live under ~/texlive is found even if it is not on the PATH.

TEXBIN := $(firstword $(wildcard $(HOME)/texlive/*/bin/*))

paper.pdf: paper.tex circuits54.tex strong.tex targets.tex particles.tex rule252.tex figures/fig-252.tex staggered.tex $(wildcard figures/*.pdf)
	PATH="$$PATH:$(TEXBIN)" latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
	@touch $@

.PHONY: clean
clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fls paper.fdb_latexmk paper.synctex.gz
