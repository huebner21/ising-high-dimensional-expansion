# Lean companion

Lean 4.29.0 and Mathlib v4.29.0 are specified in the toolchain, Lake configuration and manifest. Run from this directory with Elan and Git available. The first run needs access to the pinned dependencies or an existing package cache.

```sh
lake exe cache get
lake build
lake env lean Audit.lean > audit.actual
diff -u ../Checks/axioms.txt audit.actual
```

The checked build used an existing Mathlib package cache and a fresh project build directory. The supplied [audit](../Checks/axioms.txt) covers 106 named theorems. All reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. None of these proofs uses `sorry` or `native_decide`.

| File | Coverage |
|---|---|
| [History](History.lean) | Signed coordinate words, queue cancellations, parity, depths, marking and the linear cutoff in Lemma 5. Includes pairing enumeration, the record count, axis assignment and relabelling. |
| [Response](Response.lean) | Finite conditional contact algebra given conditional means, the implication of association for an increasing majorant, and summation bounds. |
| [Estimates](Estimates.lean) | Product bound, stable division, endpoint passage, scalar root estimate, factorial scaling, exponential truncation, local absolute Borel convergence and the exponentially small ambiguity. |
| [HighD](HighD.lean) | `discarded_matching` combines the geometric cutoff with the numerical product bound for one matching under the two-point estimate. |
| [Hankel](Hankel.lean) | Strict positivity of a contiguous determinant given the coercive bound for its integral part and the smaller entrywise error of Corollary 7. |
| [Coefficient](Coefficient.lean) | Finite coefficient, recurrence and substitution identities for Section 9, including separate tests of the printed and corrected values. |
| [Dimension](Dimension.lean) | Integer moment recursion and finite arithmetic in Section 7 given the walk growth caps and the integral inequality. Includes the comparison and three-term error tests for centers 3 to 9, with lower data through 10. |
| [Audit](Audit.lean) | Axiom dependencies of every named theorem in the seven modules above. |

## Arithmetic conventions

Outer rows index powers of \(y=q\tanh K\). Inner entries index powers of \(t=1/q\), with missing entries on the right equal to zero. The initial data and their reciprocal are scaled by 45. `inverse_table` checks all 21 by 12 products modulo \(y^{21},t^{12}\). The lists `ys`, `xs` and `rs` represent \(15 y,\ 3465\,qK,\ 467775/(qK)\). Polynomial multiplication is by integer convolution. The change of variable uses \(d(ty)/dt=(1-(ty)^2)d(tX)/dt,\ X=qK\), and \(XR=1\). The expression `oneMinusSquare` only depends on \(y\) through degree nine, which is common to both substitutions. The finite computations are checked with kernel reduction.

## Formal boundary

The Lean definitions start with finite words, lists, sums and inequalities. No axiom equating these objects with an infinite-volume Gibbs state is introduced. The proof on paper supplies that interpretation, the statistical mechanics estimates, local Taylor remainders, the passage from the spin recursion to a sum over records and the complex analytic steps. The determinant test uses the integral lower bound as a hypothesis. Lean does not prove the graph classification, authenticate the transcription or formalize the separate higher-susceptibility reconstruction. The walk automaton and proof of the integral and all large-dimension comparisons are outside Lean. Neither main theorem is fully formalized.
