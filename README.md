# The first parity imbalance for binary pattern avoidance

This repository contains a [research note](manuscript/parity-imbalance.pdf) and a [Lean 4 proof](lean/ParityTheorem.lean) of an exact threshold in binary pattern avoidance.

Fix a nonempty binary word $f$ of length $m$. Among the length-$n$ words that avoid $f$ as a contiguous substring, let $A_n$ be the number with an even number of ones minus the number with an odd number of ones. For $1 \le d \le m$, a shift $d$ is a period if two copies of $f$, displaced by $d$ positions, agree throughout their overlap. We include $d=m$, where the copies meet end to end.

Let $p$ be the smallest positive period, and let $r$ be the smallest period that is not a multiple of $p$, if it exists.

- If $r$ exists, the first $n$ with $|A_n| \ge 2$ is $m+p+r$, and $|A_{m+p+r}|=2$.
- If $r$ does not exist, $|A_n| \le 1$ for every $n$.

For example, `01001` has positive periods 3 and 5. Its first imbalance occurs at length $5+3+5=13$. The finite check counts 3,074 avoiding words with an even number of ones and 3,072 with an odd number of ones at that length.

## Verify

Use Lean 4.8.0 and Python 3. The Lean sources use only the core library. With Elan, the runner picks up the toolchain pinned in [lean/lean-toolchain](lean/lean-toolchain). You can also download the standalone compiler and pass the path to `bin/lean` as the runner's first argument. [Elan](https://github.com/leanprover/elan) · [Lean 4.8.0 release](https://github.com/leanprover/lean4/releases/tag/v4.8.0)

Run both commands from the repository root.

```sh
./lean/verify.sh
python3 lean/cross_check.py
```

The shell script uses the `lean` executable on your path by default. It recompiles the proof modules in a fresh temporary directory with `--trust=0`, then checks the examples and prints axiom dependencies. The main theorem is `ParityWord.parity_imbalance_dichotomy`. Its axiom audit reports `Classical.choice`, `propext`, and `Quot.sound`, the standard Lean axioms used by the proof.

For every forbidden word of length 1 through 9, the Python check uses a prefix automaton to compute signed counts through length $3m+2$. It also enumerates all length-13 binary words for the `01001` example.

## Manuscript and citation

The English manuscript includes a generating-function proof and a worked example. Its LaTeX source can be rebuilt from the repository root with `tectonic manuscript/parity-imbalance.tex`. Cite the [versioned GitHub release](https://github.com/poplolioi11/binary-word-parity-lean/releases/tag/v1.0.0) for a stable reference to the manuscript and code.

## Prior work and credits

Ilić, Klavžar, and Rho introduced the parity index, proved boundedness for powers of unbordered words, and gave results for several word families. Their Conjecture 5 asks for the converse, which follows from the general dichotomy above. The signed counting identity specializes the bivariate generating function of Baccherini, Merlini, and Sprugnoli. The period argument uses a consequence of the Fine–Wilf theorem stated by Rivals and Rahmann. The targeted literature and public-research search did not locate an earlier general exact threshold. [Ilić–Klavžar–Rho (2012)](https://doi.org/10.37236/2178) · [Baccherini–Merlini–Sprugnoli (2007)](https://doi.org/10.1016/j.disc.2006.07.023) · [Rivals–Rahmann (2003)](https://doi.org/10.1016/S0097-3165(03)00123-7)

Chen-Yu Chu initiated the project and set its research direction. The [AI use statement](AI-USE.md) records responsibility for deriving, writing, formalizing, and checking the result. Independent human peer review remains unrecorded. [GitHub profile](https://github.com/poplolioi11) · [ORCID](https://orcid.org/0009-0003-9738-6914)
