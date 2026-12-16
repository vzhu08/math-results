# Checking both restricted-run tableau conjectures in Lean

Vincent Zhu (research direction) · 15 December 2026 · Version 3

[Revised paper (PDF)](KZ-1a-1b.pdf) · [LaTeX source](KZ-1a-1b.tex) · [Statement and argument](README.md) · [Prior work](../../PRIOR-WORK.md#restricted-tableau-runs) · [Original questions, pp. 6–7](https://arxiv.org/pdf/2006.10205v2#page=7)

OpenAI Codex developed the proofs, computations and formalizations. Lean checks the two final conclusions with no mathematical premises. The definitions below make it possible to audit their correspondence with the paper. The correspondence, priority and any recognition by the authors require separate judgments.

## Paper and proof versions

[Version 2](https://github.com/vzhu08/math-results/blob/d23ccfb209580785e86ebab49893e41150255f46/results/young-runs/KZ-1a-1b.pdf) placed the formal comparison in Section 9. In the revised note, Theorem 1 gives the quantified statement, Proposition 2 gives the logarithmic expansion and [Appendix A](KZ-1a-1b.pdf#page=10) compares the two arguments with their formalizations. To typeset the paper, run `tectonic KZ-1a-1b.tex` in this directory.

Both Lean source trees, including their manifests, are identical to those built for version 2. The Git tree IDs are `1da2ddf179d48c5fb57a557045fe1d439a25b001` for 1a and `e2199a9d39e36f4051cd14bb6db3de8ee02108da` for 1b.

## Reproduce the results

These are two independent Lean projects. They share mathematical ideas and some files, and each contains the full local dependency tree for its own theorem. Keep them in separate directories because their module names overlap. Only Git, Elan with Lake, and the pinned dependencies are needed. Allow network access and disk space for the first download. The projects have been tested on Linux.

From a checkout of this repository, run the following commands from the repository root. The optional Mathlib cache downloads precompiled dependencies. It can be omitted if building Mathlib locally. The first build can take substantial time.

~~~sh
cd results/young-runs/1a
lake exe cache get
lake build Check
lake env lean Check.lean

cd ../1b
lake exe cache get
lake build Check
lake env lean Check.lean
~~~

Both projects use Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Each manifest fixes all nine package revisions. The release builds used local copies of these dependencies. No Python or numerical input enters either Lean proof.

The build must succeed. The last command in each block prints the declaration types and their axiom dependencies, even if the build used cached objects. For each listed declaration the axiom set should be `propext`, `Classical.choice` and `Quot.sound`. The imports may produce style or module-system warnings. No admission or native computation axiom is needed.

## What the statements mean

For $a=G$ or $H$, each result implies that for every $d,N\ge 0$ and every family $p_0,\ldots,p_d\in\mathbb C[X]$ with at least one nonzero member, some $n\ge N$ satisfies

$$
\sum_{j=0}^{d}p_j(n)a(n+j)\ne 0.
$$

No common upper bound on the order, degree or starting index is imposed. The empty tableau contributes one at $n=0$ and cannot affect eventual nonrecurrence. The proofs use three rows and $n$ columns throughout.

### 1a · Runs of length at least two

Start with [Check.lean](1a/Check.lean). The main declarations are

- [`YoungRuns1a.kauers_zeilberger_conjecture_1a`](1a/AstraLive/YoungRuns1a/TargetProof.lean), which negates [eventual P-recursiveness](1a/AstraLive/YoungRuns1a/Euler.lean) of the count $G$.
- [`YoungRuns1a.maximal_interval_nonrecurrence`](1a/AstraLive/YoungRuns1a/IntervalTheorem.lean), which gives the quantified failure above for the count defined by maximal intervals.

[Definitions](1a/AstraLive/YoungRuns1a/Definitions.lean) uses a bijection from the cells to `Fin (3 * n)`, with strictly increasing rows and columns. A label has to have a neighbor in its own row differing by one. [SourceScope](1a/AstraLive/YoungRuns1a/SourceScope.lean) independently uses one-based labels and inclusion-maximal closed intervals. It proves the equivalence, finiteness and equality of counts. [Proofs](1a/AstraLive/YoungRuns1a/Proofs.lean) additionally checks the expanded conclusions. [LogDegrees](1a/AstraLive/YoungRuns1a/LogDegrees.lean) gives the all-orders expansion for the actual radial series and the exact degree at every order $3m$, $m>0$.

### 1b · All runs odd

Start with [Check.lean](1b/Check.lean). Both main declarations appear in [HConclusion](1b/AstraLive/HConclusion.lean).

- `YoungRuns.conjecture1b` proves [the named conjecture](1b/AstraLive/KauersZeilberger1b.lean).
- `YoungRuns.odd_tableau_count_not_p_recursive` unfolds [the recurrence](1b/AstraLive/OddRunEuler.lean) and uses the cardinality of the actual tableau type.

[OddRunTableaux](1b/AstraLive/OddRunTableaux.lean) again requires an increasing bijective filling. Each nonempty consecutive label interval in a row that cannot extend to either side has odd length. This permits singletons. Translating all labels by one preserves the run lengths. [ComponentProofs](1b/AstraLive/ComponentProofs.lean) checks the expanded definition. Some intermediate implications take hypotheses. `YoungRuns1b.actual_data` supplies the required analytic and arithmetic facts for the final theorem.

## How the proofs work

The shared idea is to prove unbounded logarithmic degrees for the actual generating functions. A single logarithm would be consistent with a differential equation. The successive first occurrences of all the higher powers force one nonzero polynomial to vanish at infinitely many distinct integers.

| Step | 1a | 1b |
|---|---|---|
| Identify the tableau series with the origin entry of the walk inverse | [OriginSeries](1a/AstraLive/YoungRuns1a/OriginSeries.lean) | [OddResolvent](1b/AstraLive/OddResolvent.lean) |
| Normalize the constant product on rapidly decreasing vectors | [Normalizer](1a/AstraLive/YoungRuns1a/Normalizer.lean) | [HNormalizer](1b/AstraLive/HNormalizer.lean) |
| Construct the expansion data | [ExpansionData](1a/AstraLive/YoungRuns1a/ExpansionData.lean) | [HSetup](1b/AstraLive/HSetup.lean) |
| Identify the corner contribution | [GPairExact](1a/AstraLive/YoungRuns1a/GPairExact.lean) and [GTailReal](1a/AstraLive/YoungRuns1a/GTailReal.lean) | [HPairExact](1b/AstraLive/HPairExact.lean) and [HTailExact](1b/AstraLive/HTailExact.lean) |
| Invert the expansion and track leading log powers | [Inversion](1a/AstraLive/TriangularInversion.lean) and [degrees](1a/AstraLive/Leading.lean) | [Inversion](1b/AstraLive/TriangularInversion.lean) and [degrees](1b/AstraLive/Leading.lean) |
| Transfer a differential equation to the expansion and obtain the contradiction | [Weak comparison](1a/AstraLive/WeakEulerTransfer.lean) and [obstruction](1a/AstraLive/Solution.lean) | [Weak comparison](1b/AstraLive/WeakEulerTransfer.lean) and [obstruction](1b/AstraLive/Solution.lean) |

The [written inverse construction](RESOLVENT.md) uses $\delta=1-3r(t)$ and a reflected wave on each side of the integral. The formal proofs use $s=t_*-t$, the elementary alternating input column and a corrected output wave. They invert the constant product on rapidly decreasing vectors and allow one extra order in the remainder for the subcritical inverse bound. They also establish the corner estimates internally. The [Python calculation](corner.py) is a separate way to check the numerical margins in the paper.

## Verification history

Before packaging, the pinned Lean verifier accepted the original 1a target and a second comparison with seven declarations, including literal intervals and the log-degree formula. The complete 1b comparison covered 150 declarations including the expanded theorem. The broader comparisons used separately named copies of the proof modules and explicit type checks. They test reproducibility and scope, and provide no independent translation of the source paper.

For version 2 we reconstructed the original comparison inputs and matched their source digests. The public projects omit the duplicate comparison snapshots, normalize line endings and remove local revision identifiers from comments. Each has its own Lake configuration and a short entry point. We built both from source with the pinned dependencies and checked the seven displayed declarations in 1a and the two in 1b. The [earlier 35-declaration project](lean/Check.lean) is retained to document the partial stage of the argument.
