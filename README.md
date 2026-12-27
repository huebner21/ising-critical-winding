# Critical winding and boundary effects in the three-dimensional Ising model

K. Hübner · 27 December 2026

[Read the paper](Paper/Critical-winding.pdf) · [pdfLaTeX source](Paper/main.tex) · [Lean proof map](Lean/README.md) · [Licenses](LICENSE.md) · [Attribution](NOTICE.md)

At the bulk critical coupling a long tube loses memory of a reversed seam on a length scale comparable with its width. When the tube is much wider than its period, suppressing odd winding has a log cost comparable with the square of the aspect ratio. The film theorem controls how the choice of lateral boundaries affects a related free-energy difference.

The critical inputs are stated in Section 2. Appendix A gives an alternative proof from two-point and plus-boundary estimates, with precise upstream references. The bulk coupling is an input. The paper does not compute it, assume critical exponents or establish a universal limiting amplitude.

## Reproduction

Run these commands from this directory. The paper is self-contained and uses pdfLaTeX from a full TeX Live installation.

~~~sh
shasum -a 256 -c SHA256SUMS
mkdir -p build
pdflatex -no-shell-escape -halt-on-error -output-directory=build Paper/main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build Paper/main.tex
pdflatex -no-shell-escape -halt-on-error -output-directory=build Paper/main.tex
python3 -I -B Checks/finite.py
~~~

Compare the Python output with [the saved results](Checks/finite.log). The finite check uses only Python's standard library. Its test coupling is log(2)/2, chosen so all weights after removing the common factor are integers. The check compares direct spin enumeration, transfer traces and the signed-sector identity for five small tubes with free transverse edges. Three of the smallest also use independent enumeration of FK subsets. Four free films check the terminal normalization and two-film quotient. These examples test signs and factors of two. They cannot establish the uniform bounds.

The [Lean guide](Lean/README.md) includes rebuild instructions, exact scope and the remaining mathematical inputs. The workflow recorded in [Build.log](Checks/Build.log) used Lean directly against the pinned dependencies. In a separate copy [Lake](Checks/Lake.log) also built the library with the matching dependency caches. Audit and replay results agreed.
