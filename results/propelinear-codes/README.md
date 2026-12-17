# Strict improvement for binary propelinear subgroup codes

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Finite checks](check.py)

[Full strict comparison in Lean](AstraLive/Result.lean) · [Verification guide](#verification)

This paper answers two questions of Bailera, Crnković and Švob.

- **[Conjecture 5.5](https://arxiv.org/pdf/2612.24104#page=17).**
  Binary propelinear subgroup codes strictly improve on binary
  constant-dimension codes for every $n\ge4$, $2\le k\le n$ and $2\le d\le 2k$.
- **[Problem 8.3](https://arxiv.org/pdf/2612.24104#page=33).**
  The exact support-overlap identity below gives the requested application
  to the conjecture. The problem offers a second application concerning
  numerical gains at length six. We do not estimate that entire gain.

## Why permutations help

A codeword is a subgroup of binary translations and coordinate permutations.
Each vector in its support carries a unique permutation label. For codewords
$C,D$ let $S$ be the intersection of their supports. At a common vector
$x$, write the labels as $\pi_x,\sigma_x$. Then

$$
|S|=|C\cap D|\cdot|\{\pi_x^{-1}\sigma_x:x\in S\}|.
$$

Each relative permutation occurs equally often. Thus the supports can
even coincide while the subgroups meet only in the identity.

For $r=\lceil d/2\rceil$ and $r\le m\le\min(k,n-k)$, the construction
keeps every original translation codeword and adds at least

$$
\left\lfloor\frac{\binom n2}{m}\right\rfloor
A_2(n-m,d,k)\left(2^{k(m-r+1)}-1\right)
$$

new codewords. In the remaining range the subspace optimum is one.
Starting with a four-coordinate block from the source, we construct
two full-order subgroups with trivial intersection in every length
$n\ge4$, then pass to the required subgroup orders.

We believe the comparison for all triples and the quantitative
augmentation are new. The [prior-work comparison](../../PRIOR-WORK.md#binary-propelinear-subgroup-codes)
credits the related public work on asymptotic growth.

## Verification

The [first preprint](paper.pdf) describes the original four formal steps.
The expanded Lean project now proves the strict comparison in full.
[`BinaryCube.improve`](AstraLive/Result.lean) sends every admissible
binary constant-dimension family to a strictly larger propelinear family.
Applying it to an optimizer proves Conjecture 5.5.

[The binary model](AstraLive/Model.lean) uses Boolean vectors. A $k$-dimensional
subspace contains zero, is closed under XOR and has $2^k$ elements. A motion is a
translation and a coordinate permutation, specified by the input coordinate
read at each output. Injectivity of the orbit map at zero is precisely the
nondegeneracy condition. Since intersections have order a power of two,
the distance requirement in [Definition 3.6](https://arxiv.org/pdf/2612.24104v1#page=6)
is equivalent to the cap $2^{k-r}$, also for odd $d$.

* When $k+r\le n$, [one extra subgroup](AstraLive/Matching.lean) suffices.
  Duplicate each of $r$ bits on its own pair of coordinates and let that
  bit control the swap of its pair. The other $k-r$ bits account for the
  pure translations. The proof embeds [the original family](AstraLive/Subspace.lean)
  as translations and uses the support formula to adjoin this subgroup.
* When $k+r>n$, the fiber count for sums of two subspaces bounds the
  original family by one. [`BinaryCube.regular`](AstraLive/Regular.lean)
  constructs two disjoint regular subgroups at every length from four.
  A [four-coordinate base](AstraLive/Base.lean) and a [one-coordinate
  extension](AstraLive/Extension.lean) give the construction. Subgroup
  descent then gives the required orders.

The larger quantitative gain from many matchings and rank-distance maps
remains a written argument. The Lean result covers the first alternative
of Problem 8.3 via the support identity and strict comparison.

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get $(sed -n 's/^import \(Mathlib\.[a-zA-Z0-9_.]*\).*/\1/p' AstraLive/*.lean | sort -u)
lake build Check
python -B check.py
~~~

[Orbit.lean](AstraLive/Orbit.lean) proves `Propelinear.support_formula`
for arbitrary finite group actions with injective orbit maps at the given point.
[Solution.lean](AstraLive/Solution.lean) proves
`Propelinear.cross_bound`, `Propelinear.augment` and `Propelinear.descend`.
These check the disjoint permutation image bound, the union criterion
and subgroup descent. [Check.lean](Check.lean) prints all six statements.
A clean build and a separate comparison against the two new formal
targets passed. The only reported axioms are
`propext`, `Classical.choice` and `Quot.sound`.

The Python program independently checks lengths 4–12 for the regular pair,
75,229 rank maps and 645,516 pairs across six parameter choices.

Vincent Zhu directed the research. OpenAI Codex developed the proof,
wrote the paper and checks, and formalized the results described above.
A separate Codex session reviewed the argument. The preprint has not
been peer reviewed.
