# Beyond the ternary grid

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#ternary-periods) · [Study index](../../VERIFY.md#december-15-studies)

[Nussbaum’s question](https://sites.math.rutgers.edu/~zeilberg/EM10/RogerNussbaumMessage.txt) about real sup-norm periods extends beyond the [ternary formula problem](README.md). The [earlier group study](https://www.kent.ac.uk/smsas/personal/bl81/ejclemmens2.pdf) and the [analytic case](https://arxiv.org/abs/2407.16671) require different hypotheses. The December 15 argument below derives a restriction on minimal witnesses. The [December 24 manuscript](../sup-norm-periods/README.md) gives a proposed proof of the general period bound.

## A reduction by minimizing the number of equalities

Let $G$ be a nontrivial finite abelian group acting by sup-norm isometries
on an orbit of the same size in $\mathbb R^n$. For example, divide by the stabilizer
of a point first. Among all such orbits with this $G,n$ choose one
minimizing the number of triples $(g,h,i)$ with $g\ne h$ and
$$
 |x_{g,i}-x_{h,i}|=\|x_g-x_h\|_\infty=\ell(g-h).
$$
Call such a coordinate a witness. The lengths may change in this
minimization. Transitivity only requires translation invariance of the
distances. We will show that in this orbit

* $\ell(d+e+f)<\ell(d)+\ell(e)+\ell(f)$ for all nonzero $d,e,f$, including repetitions,
* the graph on nonzero increments joining $d,e$ when
  $\ell(d-e)=\ell(d)+\ell(e)$ consists of isolated vertices
  and complete bipartite components, each side closed under negation.

Call isolated increments terminal. In particular the longest lengths
are terminal. Any $d$ extends to a terminal $d+r$ with
$\ell(d+r)=\ell(d)+\ell(r)$, by repeatedly extending and using
finiteness. Equality on a sum forces equality for all subsums in any
order by commutativity and the triangle inequality. Any witness on the
whole sum works throughout each of those paths with consistent sign.

### Profiles

This is a finite form of the minimal-point construction in Section 4
of Lemmens, Scheutzow and Sparrow. Let $f:G\to\mathbb R$ satisfy
$f(u)+f(v)\ge\ell(u-v)$ for all $u,v$, with an equality partner
for every $u$. Put
$$
 X_i(f)=\max_u(x_{u,i}-f(u)).
$$
One may reverse any ambient coordinates at the outset. The map $X$
is 1-Lipschitz in sup distance. Its value is within $f(u)$ of every
$x_u$, by the inequalities. The partners force exact distances.
Thus $X$ is isometric, since the reverse inequality follows by comparing
the distances to all $x_u$. It sends the profile $\ell(\cdot-g)$
to $x_g$. With $f=\ell+\epsilon s$ and $\epsilon>0$ sufficiently
small, use translates $X(f(\cdot-g))$ as the new orbit. It is still
injective and has translation-invariant distances. No old strict
inequality can become an equality. Minimality therefore **preserves
every witness**. In particular every old additive relation still
holds, by following a witness of its sum and preserving its signs.

Take $s(0)=1$, $s(t)=-1$ on terminal increments and zero elsewhere.
All inequalities hold for small $\epsilon$ since equality away from
zero requires a graph edge. A terminal is paired with zero, and
each remaining nonzero increment with a neighbor. Thus the construction
applies. In sup distance between two profiles the old maximum for a
terminal $t$ can be realized only at the two centers. Hence its
length drops by $2\epsilon$. If $d$ is one of at least three nonzero
increments in an additive sum, choose another $e$ of them. Both
$e$ and $d+e$ are nonterminal. Comparing $f(e)$ with $f(d+e)$ shows
that the length of $d$ does not decrease. No such sum can occur,
since it could be extended to a terminal length, contradicting
preservation of additivity.

It follows also that each nonterminal $d$ drops by exactly
$\epsilon$. Away from the two centers any old profile comparison
attaining its length has shorter argument nonterminal and longer
argument terminal, by the exclusion just proved. At the centers the
same drop follows directly.

### Maximal independent sets

Let $P$ be any maximal independent set of the graph, so $P$ includes
all terminals. Take $s=-1$ on $P$, $+1$ elsewhere. These profiles
again satisfy the conditions by independence and maximality.

For $d\in P$ choose a terminal extension $d+r$, and orient one
witness to increase from $h=g+d$ through $g$ to $g-r$. The coordinate
of the new $h$ increases by $\epsilon$, using the terminal argument
$-d-r$ in the maximum defining $X$. At $g$ every old maximizing
argument outside zero would point along an increasing witness
from $g$. It conflicts with $d$, whose witness points down to $h$.
Thus no maximizing argument is in $P$ and the coordinate of $g$
decreases by $\epsilon$. Preservation of that witness forces the
length of $d$ to drop by $2\epsilon$. This requires $-d\in P$ as
well, by comparing the profiles at the other center. For $d\notin P$
the center shows the length cannot decrease.

Every graph edge has terminal difference by the three-increment
exclusion. Hence $P$ meets it in exactly one end by preservation of
additivity. On any connected component with edges this partitions
the vertices into two independent sides. Every maximal independent
set must use that bipartition or its reverse. Two vertices on opposite
sides must be adjacent since otherwise some maximal independent set
contains both. Each side is symmetric since $P=-P$. This proves the
reduction.

### Remaining issue

For the first perturbation the coordinate velocities are $-1,0,1$.
A terminal edge is witnessed between opposite nonzero velocities.
A nonterminal edge is witnessed between a zero and a nonzero velocity,
in both orders using the two terminal extensions. Interpreting zero
as free thus produces distinct ternary faces. A nonterminal pair might
have opposite velocities on a coordinate that did **not** witness its
original distance. The resulting intersections need not be controlled
by the original metric. Our verified face theorem needs invariance
of intersections. The [December 24 proof](../sup-norm-periods/README.md) instead uses signed distance witnesses and does not require that intersection relation.

A direct case of the verified theorem applies whenever diameter
extremes alone give distinct faces. Use only coordinates of global
range equal to the diameter and fix bits at the two ends of their
ranges. Opposition now occurs exactly at the diameter. The faces are
distinct if the diameter difference set has trivial period subgroup
since their opposite neighborhoods distinguish them. They are also
distinct whenever every increment extends additively to a diameter,
by looking at a diameter witness with one of the two given points
at the endpoint and the other strictly inside, or at the other endpoint.
These sufficient conditions concern the original orbit.


This reduction is written. Lean covers the ternary theorem only.
