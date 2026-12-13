# Checking the sparse alignment result

Vincent Zhu (research direction) and OpenAI Codex (mathematics, programming and verification) · 13 December 2026 · Version 1

### Program

[The implementation](match.py) uses vertices numbered from zero. Call `align(X,Y)` on symmetric zero-diagonal matrices of zeros and ones. It returns the images of the vertices of $`X`$ in $`Y`$. Use Python 3.7 or later with assertions enabled.

~~~sh
python -B check.py
~~~

The output is

~~~text
Entire algorithm on ordered graph pairs 4165
600 layered trials, reachability checks 1945 paths removed 1345
~~~

[The tests](check.py) check each trial for a bijection on every ordered pair of simple graphs through order four. They check the returned overlap against the best of the completed trials. In 600 additional seeded examples the checker independently recomputes every reachable pair from the two input matrices before the first path and after every deletion. It also checks path edges and anchor requirements. Separate tests check the work caps, including a transition to an ineligible pair at the exact boundary.

These are consistency tests. They provide no large-sample performance guarantee or claim of exact maximization. The asymptotic [probability argument](README.md) and [runtime analysis](ALGORITHM.md) are written proofs.

### Lean

The formal result covers the deterministic coincidence inequality used in the interior case. It allows arbitrary finite index sets, weights on directed edges, and possibly empty sets of coincident positions. Orient the path from $`i`$ to $`i+1`$ for $`i<t`$, with unit weights, and take

```math
b_i=\lceil ix\rceil-ix,\qquad \eta=1-\max_i b_i>0.
```


The [definitions](AstraLive/Model.lean) then give $`r_i=x+b_i-b_{i-1}`$ with $`b_0=0`$. The internal weight $`h(S)`$ counts path edges inside $`S`$. For $`\beta=2\alpha-1`$ with $`1/2<\alpha<1`$, $`\beta(1+x)\le1-\delta`$ and $`\delta\ge0`$, the [formal proof](AstraLive/Solution.lean) of `AnchorTree.overlap_bound` gives

```math
|S|+|T|+a-\alpha(e_1+e_2)
\ge 1+\min(1-\alpha,\delta+\beta\eta)
```


under the two edge-count bounds for each side and $`e_1+e_2\ge1`$. In the [interior argument](README.md) set $`\alpha=\alpha_n`$ and $`\delta=\beta\log B/(tL)`$. The instantiation with paths, counting, Janson inequality, limit arguments and program are outside the formal proof.

From this directory with [elan](https://github.com/leanprover/elan) installed, run

~~~sh
lake exe cache get
sh check-lean.sh
~~~

[The entry point](AstraLive.lean) prints the axioms. [The script](check-lean.sh) exports the proof and runs the kernel checker. With Lean 4.36.0 and Mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, expect `Lean default kernel accepts the solution`. The axioms are `propext`, `Classical.choice` and `Quot.sound`. Module import warnings are expected with this pin.

Separate AI sessions reviewed the written proof, the implementation and the finite inequality, and contributed the Lean draft. The implementation review prompted the exact cap test. These results have not been peer reviewed.
