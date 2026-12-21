# A uniform lower bound for Eulerian orientations

Vincent Zhu · Research direction

Mathematical development, writing and formalization with OpenAI Codex · 17 December 2026

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean proof of (1)](uniform/README.md) · [Lean proof of (2)](packing/README.md)

**Version 4 · Uniform bound verified in Lean.** We believe the uniform
numerical bound (1) is new. See the [dated comparison](../../PRIOR-WORK.md#eulerian-orientations)
and the [project and verification guide](README.md). A separate
Lean supplement covers the weighted packing bound (2). The work
has not received independent peer review.

## Statement and comparison

The uniform bound strengthens
[Conjecture A of Srimani, Verstraete and Yang, arXiv:2611.29726v1,
p. 4](https://arxiv.org/pdf/2611.29726v1#page=4).
Fix an even $d\ge4$ and write $q=d-1$. In an $n$-vertex $d$-regular
pseudograph $G$, edges are distinct, a loop supplies two incidences
and it has two directions. Write $\varepsilon(G)$ for the number of
orientations with equal indegree and outdegree at every vertex. Put

$$
S_d(n)=\left(2^{-d/2}\binom d{d/2}\right)^n,\qquad
Z(G)=\varepsilon(G)/S_d(n).
$$

**Theorem.** Uniformly over these pseudographs, as $n\to\infty$,

$$
Z(G)\ge (1-o(1))e^{-\gamma/2}
\sqrt{\frac{\pi d n}{4\log_q n}}. \tag{1}
$$

Here $\gamma$ is Euler's constant. The coefficient is $\sqrt{d/2}$
times the proposed coefficient in Conjecture A. The [upper examples
in Theorem 6.1 of the same paper](https://arxiv.org/pdf/2611.29726v1#page=23)
have an upper bound with twice the coefficient in (1). Our later
[greedy construction](GREEDY.md) reduces that factor to $\sqrt2$.
The best universal coefficient remains open.

The argument is stronger when many short cycles are available. For
$L=\lfloor n^{1/10}\rfloor$ and $M=\lceil(\log n)^2\rceil$, write
$P_n(G)$ for the sum over sets of at most $M$ vertex-disjoint
simple cycles of lengths at most $L$, weighted by the product of
$q^{-|C|}$. Include the empty set, loops and digons, identifying
rotations and reversals. Then we also have

$$
Z(G)\ge (1-o(1)) e^{-\gamma/2}
\sqrt{\frac{\pi d n}{2L}}\, P_n(G). \tag{2}
$$

## Proof

The [circuit-partition identity](README.md#result) gives
$Z(G)=F_G(1)$ for

$$
F_G(x)=\mathbb E\prod_C (1+x^{|C|}).
$$

The circuits come from pairing the incidences independently and
uniformly at each vertex. A term in the expansion marks some
circuits, paying $x$ per marked edge. Two ingredients estimate the
same generating function.

* The [penalized smoothing estimate](PENALTY.md) gives, for all
  sufficiently large $R$ and $n\ge R^{25/16}$,

$$
F_G(e^{-R/n})\ge(1-o_R(1))e^{-\gamma/2}
\sqrt{\frac{n}{R L}}\,P_n(G). \tag{3}
$$

This is the lower bound for $D_n$ at the end of that argument,
before estimating $P_n$. The error vanishes as $R$ increases,
uniformly in the indicated range. The proof suppresses random
sets of paired vertices, retaining short cycle packings in the
smaller graph. The penalty lets the descent stop at orders tending
to infinity, where a weighted trace sum still gives the constant.

* On locally tree-like sequences, the [two-color estimate](COLORS.md)
  gives for each **fixed** $s\ge0$

$$
\limsup_{n\to\infty}\frac{F_G(e^{-4s/(dn)})}{Z(G)}
\le e^{-s} I_0(s).
$$

It uses [a pressure bound](PRESSURE.md) in two orthogonal color
bases. The two mixed-color statistics sum to a constant in
expectation, giving a differential inequality. Here
$I_0(s)=\pi^{-1}\int_0^\pi e^{s\cos t}\,dt$.

To prove (2), consider any sequence on which $Z(G)$ divided by its
proposed main term is bounded above. This suffices, since a failure
of the uniform bound would provide such a sequence. As in the
[packing argument](README.md#packing-short-cycles), the total
simple-cycle weight $\ell=\sum_C q^{-|C|}$ is at most the expected
number of circuits, so $\log Z(G)\ge(\log 2)\ell$ and
$\log P_n(G)=O_d(1+\log^3 n)$. Therefore $\ell=O_d(1+\log^3 n)$
along the sequence. For each fixed radius $h$, any non-tree
neighborhood contains a simple cycle of length at most $2h+1$
by taking a breadth-first tree. There are only $O_{d,h}(1+\log^3 n)$
such cycles, and each affects boundedly many vertices at distance
at most $h$. Thus the sequence is locally tree-like.

Set $s=dR/4$. Combine the two estimates with $n\to\infty$ first,
holding $R$ fixed, to get

$$
\liminf_{n\to\infty}
\frac{Z(G)}{e^{-\gamma/2}\sqrt{n/L}\,P_n(G)}
\ \ge\ \frac{1-o_R(1)}{\sqrt R\,e^{-s} I_0(s)} .
$$

Now let $R\to\infty$. Since $e^{-s} I_0(s)\sim1/\sqrt{2\pi s}$,
the right side tends to $\sqrt{\pi d/2}$. This proves (2).

For (1) restrict likewise to sequences with $Z(G)=O(\sqrt{n/\log n})$.
Then $\ell=O(\log n)$. Apply the [interval estimate (2)](PENALTY.md#a-weighted-interval-estimate)
to $P_n(G)$ with no forbidden vertices, lower length
$\lceil2\log_q n\rceil$, upper length $L$, cap $M$ and no penalty.
It yields $P_n(G)\ge(1-o(1))\sqrt{L/(2\log_q n)}$. Substitution
in (2) proves (1).

In fact the right side of (1) may still be multiplied by the
packing sum through lengths strictly below $\lceil2\log_q n\rceil$,
with cap $\lfloor M/2\rfloor$. To see this, restrict to a sequence
where the ratio to that strengthened main term is bounded. The same
argument gives $\ell=O_d(1+\log^3 n)$. Extend each short packing
separately, forbidding its vertices and applying the same interval
estimate with cap $\lceil M/2\rceil$. Splitting the union by length
recovers both packings, so the lower bound for $P_n$ gains the
stated multiplier.

## Checks and scope

The [first Lean proof](uniform/AstraLive/Solution.lean) verifies (1).
The [second Lean proof](packing/AstraLive/Result.lean) verifies (2)
with the same conventions for loops and parallel edges. Run
`lake build Check` separately in the [uniform](uniform/README.md)
and [packing](packing/README.md) projects.
The written proof uses the analytic and graph-limit inputs in the
linked notes. Run these finite checks from this folder.

```sh
python3 -B check_packings.py
python3 -B check_colors.py
```

The first compares the two ways to count marked subsets through
1,460 conditional identities, including loops and digons. The second
tests both identities (2)–(3) in the color argument at a fixed field
on 88,200 locally even assignments. These checks test individual identities.
Both formal bounds are uniform for each fixed even degree at least four.
The additional gain from very short cycles in the last paragraph of
the proof remains written. The best universal coefficient is open.
