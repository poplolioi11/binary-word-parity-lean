# AI use and review record

This statement applies to version `v1.0.0` of `poplolioi11/binary-word-parity-lean`.

Chen-Yu Chu initiated the project, set the research direction, and requested literature checking, Lean formalization, and public release. [GitHub profile](https://github.com/poplolioi11) · [ORCID](https://orcid.org/0009-0003-9738-6914)

OpenAI Codex and its task-specific AI agents considered and screened candidate research questions, identified Ilić–Klavžar–Rho's Conjecture 5 as a point of departure, and derived the general first-imbalance formula and proof. They implemented the Lean formalization and the Python check, ran and inspected the local verification commands, drafted and revised the mathematical exposition, and performed a targeted comparison with prior literature and public research records.

The local verification used the official Lean 4.8.0 kernel on the theorem as encoded in the supplied definitions. The reported axiom dependencies are `Classical.choice`, `propext`, and `Quot.sound`. The separate Python program compares the formula with exact counts over a stated finite range. Independent human peer review remains unrecorded. [Lean proof](lean/ParityTheorem.lean) · [Verification script](lean/verify.sh) · [Finite check](lean/cross_check.py)

The prior-work comparison credits the parity index, earlier special cases, and the boundedness conjecture to Ilić, Klavžar, and Rho, and the underlying bivariate counting identity to Baccherini, Merlini, and Sprugnoli. The targeted search did not locate an earlier general exact threshold. [2012 article](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v19i3p44) · [2007 author manuscript](https://labdisia.disia.unifi.it/merlini/papers/PatternRiordan.pdf)
