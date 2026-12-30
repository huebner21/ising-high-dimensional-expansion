# Reproducing the arithmetic tests

The coefficient target is equation (12) in [Butera and Pernici, arXiv:1209.3592v1](https://arxiv.org/pdf/1209.3592v1#page=8). Set \(q=2d,\ v=\tanh K,\ t=1/q\). The printed quantity is \(1/(qK_c)\). The correction relates to its coefficient of \(t^{11}\) only.

Run in this directory with Python 3.10 or later. Leave assertions enabled. On a Unix system the following commands compare all seven reports to the supplied outputs without modifying them.

```sh
set -eu
for name in dimensions benchmarks forward table_cross top_coefficients independent higher
do
  python3 -B "$name.py" > "$name.actual"
  diff -u "$name.txt" "$name.actual"
done
```

| File | Test |
|---|---|
| [dimensions.py](dimensions.py) | Certify the three walk growth bounds of Pönitz and Tittmann by a positive vector, compute exact moment bounds, check the inequalities between dimensions, and generate the plot data. |
| [benchmarks.py](benchmarks.py) | Reproduce Table 1 and Figure 1 from the proved endpoints and the [published estimates](Benchmarks.md). The estimates serve only as comparisons. |
| [forward.py](forward.py) | Solve first for the root in \(qv\) using terms through \(v^{20}\), then add the two missing diagonal contributions. |
| [table_cross.py](table_cross.py) | Start at the printed reciprocal. Substitute it into the inverse susceptibility and compute the residual. This imports functions from [top_coefficients.py](top_coefficients.py). |
| [top_coefficients.py](top_coefficients.py) | Compute the two leading graph coefficients via connected pairings. Directly test the theta weight on path lengths through five. The two leading entries at order twelve do not determine the full twelfth coefficient. |
| [independent.py](independent.py) | Take numerical samples at 21 even coordination numbers, invert as series, interpolate and solve. This uses all of Table I, including its lower powers of \(q\). |
| [higher.py](higher.py) | Check uniqueness of the needed Table I entries using [higher.dat](higher.dat) and connected subsets of at most seven sites. Imports [independent.py](independent.py). |

In [dimensions.txt](dimensions.txt) the first numeric column is the dimension. The endpoint columns are in millionths and the last two columns give upper bounds for relative errors in basis points. Thus 97 means \(0.97\%\). This check is independent of the coefficient inputs.

[Independent.md](Independent.md) gives the derivations and the dependence on input data. The programs use exact arithmetic. Their agreement does not independently prove the accuracy of the published tables. [axioms.txt](axioms.txt) is the separately generated Lean audit. See the [Lean guide](../Lean/README.md).
