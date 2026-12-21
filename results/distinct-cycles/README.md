# A sharp threshold for distinct cycle lengths and oscillations under every higher cap

**Vincent Zhu** · Research direction · 20 December 2026 · Version 1

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Integer certificate](check.py) · [Lean lemma](AstraLive/Solution.lean) · [Prior work](../../PRIOR-WORK.md#distinct-cycle-lengths-after-thirty)

Choose a permutation of $n$ letters uniformly at random. Let $q_m(n)$
be the probability that each length appears at most $m-1$ times in
its cycle decomposition. For example, two fixed points count as two
cycles of length one. They violate the condition for $m=2$ and are
allowed for $m=3$.

## The last increase for distinct lengths

When every cycle length must be distinct, the last increase occurs
from size 29 to 30. [Theorem 1](paper.pdf#page=1) gives

$$
q_2(30)>q_2(29),\qquad q_2(n)<q_2(n-1)\quad(n\ge31).
$$

This answers [TheoremDB P2540](https://theoremdb.org/statements/P2540/).
[X. Zeng](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7380519)
announced the same threshold in a preprint that SSRN now lists as
withdrawn. Its text was unavailable for comparison. We give an
independent proof and claim no priority for the announcement or for
the method relative to Zeng. See the [dated comparison](../../PRIOR-WORK.md#distinct-cycle-lengths-after-thirty).

The proof separates the factor $1+z$ contributed by fixed points.
The remaining even and odd coefficient sums combine to give a strict
decrease from $n=8001$ onward. An integer calculation covers the
earlier comparisons and supplies the initial bounds for the tail.

## When repeated lengths are allowed

For every fixed integer $m\ge3$, the probability increases infinitely
often and decreases infinitely often. Write
$\Delta_m(n)=q_m(n)-q_m(n-1)$. [Theorem 2](paper.pdf#page=1) shows that
for all sufficiently large $n$,

$$
\Delta_m(n)>0\quad(n\equiv2\bmod m),\qquad
\Delta_m(n)<0\quad(n\equiv0\bmod m).
$$

For example, allowing each length twice gives increases at $3k+2$ and
decreases at $3k$ for all sufficiently large $k$.

[Lemma 4](paper.pdf#page=3) identifies the limit on every residue class.
Set $q_m(0)=1$ and $H_m(z)=(1-z)\sum_{j\ge0}q_m(j)z^j$. For
$0\le a<m$ the coefficient sum below converges absolutely and

$$
\lim_{\substack{n\to\infty\\ n\equiv a\bmod m}} n^m\Delta_m(n)
=-\frac{m^m}{m!}\sum_{\substack{j\ge0\\j\equiv a\bmod m}}[z^j]H_m(z).
$$

The proof isolates the largest degree contributed by a single factor
of the generating function. It establishes nonzero limits in the two
classes used above. Other limits may vanish, and the onset may depend
on $m$. We believe the [scaled limit and oscillation result](../../PRIOR-WORK.md#oscillations-under-higher-cycle-caps)
for higher caps is new, with moderate confidence.

## Verification

Run the following commands in this directory with Python 3.7 or later
and the pinned Lean toolchain.

```console
python -B check.py
lake build Check
```

The [integer certificate](check.py) is part of the proof of Theorem 1.
It rounds down at scale $10^{23}$ and bounds the accumulated error.
It certifies the increase at 30, every decrease through 8,000 and
the initial estimates for [Lemma 3](paper.pdf#page=2). The
[printed calculation](paper.pdf#page=3) was also replayed.

The pinned Lake Comparator verified only [`AstraLive.parity_sign`](AstraLive/Solution.lean).
Given the four coefficient and parity bounds in its hypotheses, this
lemma proves $u+v<0$ for $n\ge8001$. The analytic estimates, the
finite calculation and the higher-cap theorem remain outside Lean.
The [build check](Check.lean) uses Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and reports only
`propext`, `Classical.choice` and `Quot.sound`.

Vincent Zhu directed the research. OpenAI Codex agents developed the
proofs, wrote the manuscript and certificate, and reviewed the work.
Two independent AI reviews supported the arguments. The paper has
not been peer reviewed.
