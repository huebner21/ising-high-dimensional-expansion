# Strict log-convexity and the high-dimensional expansion of the Ising critical coupling

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527) · k.a.huebner@web.de

[Paper](Paper/main.pdf) · [One-page comparison](Figure/table1.pdf) · [Numerical sources](Checks/Benchmarks.md) · [LaTeX source](Paper/main.tex) · [Lean guide](Lean/README.md) · [Exact arithmetic](Checks/README.md)

## What changes when we add one dimension?

Let \(K_d\) denote the zero-field Ising critical coupling per bond on the hypercubic lattice in spatial dimension \(d\), with spins \(\pm1\). Adding a dimension lowers \(K_d\). Theorem 2 shows how the size of that decrease changes.

\[
K_d K_{d+2}>K_{d+1}^2\qquad\text{and}\qquad (d+1)K_{d+1}<dK_d\qquad(d\ge2).
\]

The first inequality says that the percentage drop gets smaller with each added direction. The second says it always exceeds the drop predicted by \(K_d=1/(2d)\). Section 7 proves both assertions independently of the asymptotic expansion. It also shows that with \(q=2d\) neighbours per spin, the formula \(T_d=1/q+1/q^2+7/(3q^3)\) underestimates \(K_d\) for \(d\ge3\), with relative error below one percent for every \(d\ge7\).

## How accurate is the expansion?

Theorem 1 bounds the remainder after \(p\) terms in the expansion of \(qK_d\) by \(C^p p!/q^p\). The proof controls the inverse susceptibility up to the moving critical point. Section 6 derives strict signs for differences and determinants in growing dimension. Sections 8 and 9 compute the two highest coefficients at general order, prove divergence of the inverse-susceptibility expansion at almost every fixed \(qK\), and check an eleventh-order discrepancy conditional on published series data.

Section 11 on page 18 shows how cancellation of the terms of order \(1/d\) leaves two effects of order \(1/d^2\). It explains why convergence of the critical series and an exact evaluation of \(K_3\) remain open. The numerical estimates on page 13 are independent comparisons. Neither theorem uses them.

## Reproduce the results

1. Compile `Paper/main.tex` in its own directory with pdfLaTeX three times for cross-references. The bibliography and illustrations are included. Use TeX Live with New PX fonts and TikZ. No shell escape is needed.
2. Follow the [Lean guide](Lean/README.md) to check the formalized parts. Section 10 explains which steps rely on the written proof.
3. Reproduce the seven [arithmetic checks](Checks/README.md) using the Python standard library. The [source notes](Checks/Benchmarks.md) explain the estimates and their uncertainties.
4. Compile `Figure/table1.tex` and `Figure/dimensions.tex` twice each with pdfLaTeX and TikZ. The [one-page comparison](Figure/table1.pdf) includes published estimates for dimensions three through nine. The [extended plot](Figure/dimensions.pdf) shows the proved bounds through dimension twenty.

Companion v1.2.1 · [License terms](LICENSE.md) · [Attribution and disclosure](NOTICE.md)
