# Sources for the comparison across dimensions

[Table 1 and Figure 1](../Figure/table1.pdf) · [Calculation](benchmarks.py) · [Output](benchmarks.txt) · [Proof and bibliography](../Paper/main.pdf)

We use the coupling \(K=J/(k_{\mathrm B}T)\) per undirected nearest-neighbour bond, with spins \(\pm1\). These are selected high-precision estimates for the infinite hypercubic lattice. Parentheses give the uncertainty in the final digits as quoted by the authors. The studies use different methods to assess uncertainty. Small quoted errors need not capture all finite-size or series extrapolation effects.

| Spatial dimension | \(\widehat K_d\) | Where to find it | How it was estimated |
|---:|---:|---|---|
| 3 | 0.221654628(2) | [Ferrenberg, Xu and Landau, Eq. (43) and Table X](https://arxiv.org/pdf/1806.03558#page=10) | Crossings of cumulants in Monte Carlo data. A constrained analysis of the same data gives 0.221654626(5). |
| 4 | 0.149693785(10) | [Lundow and Markström, §VIII.C](https://arxiv.org/pdf/2209.05292#page=14) | The combined estimate. An individual analysis in the same paper has a larger uncertainty. |
| 5 | 0.11391498(2) | [Lundow and Markström, p. 3](https://arxiv.org/pdf/1502.07613#page=3) | Finite-size estimates with fits repeated after omitting individual sizes. |
| 6 | 0.0922982(3) | [Lundow and Markström, p. 7](https://arxiv.org/pdf/1502.07613#page=7) | The same study reports data for six dimensions up to side length 20. |
| 7 | 0.07770891(4) | [Xiao, Li, Zhou, Fang and Deng, §III.A](https://arxiv.org/pdf/2310.11712#page=6) | Loop simulations. The authors report an estimate based on several finite-size fits. |
| 8 | 0.067155(1) | [Butera and Pernici, Table II](https://arxiv.org/pdf/1209.3592#page=10) | Modified-ratio extrapolation of the high-temperature susceptibility series. |
| 9 | 0.059148(1) | [Butera and Pernici, Table II](https://arxiv.org/pdf/1209.3592#page=10) | Same extrapolation. We found no independent estimate of comparable reported precision for this dimension. |

## Why the eighth dimension needs a note

[Berche et al., Table 2](https://arxiv.org/pdf/0807.2546#page=14) report a Monte Carlo temperature \(k_{\mathrm B}T_c/J=14.8933(8)\). Taking the reciprocal and propagating the quoted uncertainty to first order gives \(K_8\simeq0.067144(4)\). The two quoted ranges do not overlap. The figure uses the series value for consistency with dimension nine and the table gives both. The discrepancy does not affect either theorem. Section 9 examines a separate inconsistency involving Table I and equation (12) in the Butera and Pernici preprint.

## How to read the errors

Set \(q=2d\) and \(T_d=1/q+1/q^2+7/(3q^3)\). The numerical column evaluates \(1-T_d/\widehat K_d\) at the central value, rounded to the nearest 0.01 percentage point. The proof gives \(T_d<K_d\le H_d\). Since \(1-T_d/K\) increases with \(K>0\), rounding \(1-T_d/H_d\) **up** to the next 0.01 percentage point gives a rigorous ceiling. The code uses the full rational value of \(T_d\) throughout. The plotted upper bounds come from [dimensions.py](dimensions.py), which takes no numerical estimates as inputs.
