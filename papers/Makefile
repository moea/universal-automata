TEXBIN := $(firstword $(wildcard $(HOME)/texlive/*/bin/*))
DOCUMENTS := finite-start/finite-start intrinsic/intrinsic intrinsic/optimisations census/census census/supplement
TARGETS := $(notdir $(DOCUMENTS))

.PHONY: all $(TARGETS) index clean
all: $(TARGETS)
intrinsic: optimisations
census: supplement

# latexmk tracks each article's own inputs, including files under shared/.
$(TARGETS):
	cd $(dir $(filter %/$@,$(DOCUMENTS))) && PATH="$$PATH:$(TEXBIN)" latexmk -pdf -interaction=nonstopmode -halt-on-error $@.tex

index: all
	python3 -B proofs.py

clean:
	rm -f $(foreach doc,$(DOCUMENTS),$(addprefix $(doc).,aux log out toc fls fdb_latexmk synctex.gz))
