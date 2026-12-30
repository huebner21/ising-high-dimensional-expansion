# Attribution and scope

K. Hübner, 2026. Companion v1.2.1.

The coefficient inputs in the programs and in `Checks/higher.dat` are transcribed or transformed from [P. Butera and M. Pernici, arXiv:1209.3592v1](https://arxiv.org/pdf/1209.3592v1), Table I, equation (12) and Tables IV to X. See [Independent.md](Checks/Independent.md) for indexing, conventions and two signs in the fourth susceptibility. The original paper is not distributed here. The code license covers the original implementation. It does not relicense third-party material. The third-party numerical inputs remain subject to any applicable original terms.

The growth bounds for walks of memory eight in `Checks/dimensions.py` and `Lean/Dimension.lean` are from [Pönitz and Tittmann, Table 2](https://doi.org/10.37236/1499). The program also certifies them by exact integer comparisons. The plots use the resulting data in `Checks/dimensions.txt`. The [numerical source notes](Checks/Benchmarks.md) credit the published estimates in Table 1, Figure 1 and `Checks/benchmarks.py` and document the alternative estimate for dimension eight.

The project specifies Lean 4.29.0 and Mathlib v4.29.0. Those packages are distributed separately. The TeX sources reference fonts and packages available separately through TeX Live.

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.
