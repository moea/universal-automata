TEXBIN := $(firstword $(wildcard $(HOME)/texlive/*/bin/*))
DOCUMENTS := finite-start/finite-start finite-start/supplement intrinsic/intrinsic intrinsic/optimisations census/census census/supplement census/rule110 census/clock

.PHONY: all finite-start finite-start-supplement intrinsic optimisations census supplement rule110 clock $(DOCUMENTS) index clean
all: finite-start intrinsic census
finite-start: finite-start/finite-start finite-start-supplement
finite-start-supplement: finite-start/supplement
intrinsic: intrinsic/intrinsic optimisations
optimisations: intrinsic/optimisations
census: census/census supplement rule110 clock
supplement: census/supplement
rule110: census/rule110
clock: census/clock

# latexmk tracks each article's own inputs, including files under shared/.
$(DOCUMENTS):
	cd $(dir $@) && PATH="$$PATH:$(TEXBIN)" latexmk -pdf -interaction=nonstopmode -halt-on-error $(notdir $@).tex

index: all
	python3 -B proofs.py

clean:
	rm -f $(foreach doc,$(DOCUMENTS),$(addprefix $(doc).,aux log out toc fls fdb_latexmk synctex.gz))
