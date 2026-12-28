TEXBIN := $(firstword $(wildcard $(HOME)/texlive/*/bin/*))
ARTICLES := finite-start intrinsic census

.PHONY: all $(ARTICLES) index clean
all: $(ARTICLES)

# latexmk tracks each article's own inputs, including files under shared/.
$(ARTICLES):
	cd $@ && PATH="$$PATH:$(TEXBIN)" latexmk -pdf -interaction=nonstopmode -halt-on-error $@.tex

index: all
	python3 -B proofs.py

clean:
	rm -f $(foreach name,$(ARTICLES),$(addprefix $(name)/$(name).,aux log out toc fls fdb_latexmk synctex.gz))
