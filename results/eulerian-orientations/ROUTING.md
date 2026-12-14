# Circuit sizes after fixing the graph

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

When the local pairings on a graph are random, how much of the
variation in the long circuits comes from the graph itself?
Here are two conditional limit laws. They include graphs whose
girth is nearly the logarithm of their order.

Fix $d=2r\ge4$, $m=rn$ and $q=d-1$. Use labeled ports. We allow an
integer $g\ge0$ depending on $n$, with $q^g=o(n)$, conditioning
only on possible events. A girth condition always concerns the
underlying undirected graph, counting loops and parallel pairs
as cycles of lengths one and two.

**Theorem.** In each case below, given the graph (including its
orientation in the directed case), use independent uniform routings
at the vertices. List the circuit lengths in decreasing order, divide
by $m$ and pad by zeros. The conditional law of this list converges
weakly in probability, in the $\ell^1$ topology.

* **Undirected, limit $\mathrm{PD}(1/2)$.** Use a uniform perfect
  matching of the $dn$ ports conditional on girth greater than $g$,
  or the [greedy construction](GREEDY.md) with its own cutoff,
  conditional on success. A routing pairs the $d$ ports at a vertex.
* **Directed, limit $\mathrm{PD}(1)$.** Give each vertex $r$ outgoing
  and $r$ incoming ports. Use a uniform bijection from outgoing to
  incoming ports conditional on girth greater than $g$. A routing
  matches the incoming to the outgoing ports at a vertex.
* The directed conclusion also holds if one first draws an
  undirected graph by **either law with the girth ranges in the
  [concentration theorem](SATURATION.md#two-random-graph-laws)**,
  then picks a uniform Eulerian orientation. We condition on both.

Here $\mathrm{PD}(\theta)$ is the ranked sequence obtained by taking
a $\mathrm{Beta}(1,\theta)$ fraction of the remaining mass at each
step, independently, starting with mass one. For example, the
conditional probability that two uniform independent edges lie on
the same circuit tends in probability to $2/3$ and $1/2$ respectively.
The directed result also gives the $\mathrm{PD}(1)$ limit given just
the underlying graph for the pairing law tilted by two per circuit
in the last case, by averaging over orientations. We believe this
pair of conditional limit theorems for the stated random graphs
is new. See the [dated comparison](../../PRIOR-WORK.md#conditional-circuit-sizes)
and [scope of the checks](README.md#verification).

The key is to leave the choices at a few random vertices open.
Exchanging ends of distant edges makes the connections between
these vertices asymptotically uniform. To get a conditional result,
we must also show that two fresh choices of routings on this *same*
small graph have asymptotically independent size statistics.

## Tests and the uniform models

For a partition $\pi$ of $[k]$, test a circuit system by $F_\pi$,
the chance that $k$ independent uniform samples with replacement
induce exactly $\pi$ by membership in circuits. Samples can be
uniform edges, uniform ports in the undirected case, or uniform
outgoing ports in the directed case. Every circuit gets its length
fraction as probability.

For a uniform permutation on $b$ labels, the ranked cycle fractions
have limit $\mathrm{PD}(1)$. For a uniform perfect matching on
$2b$ labels alternating with a fixed matching $N$, the component
sizes in $N$-edges divided by $b$ have limit $\mathrm{PD}(1/2)$.
Here is one proof. Insert the next label as a new cycle or after
a specified old label. For matchings, insert the new $N$-edge as
a new component or splice it across an old random-matching edge in
either of two ways. All constructions at a step are equally likely
by uniqueness of deletion. Thus given $i$ old items, a component
of size $a$ receives the new item with probability $a/(i+\theta)$
and a singleton starts with probability $\theta/(i+\theta)$.

After the first item the indicators of joining its component have
the law of independent Bernoulli trials with a common random
parameter $U\sim\mathrm{Beta}(1,\theta)$, by integrating the
probability of any binary string. Conditional on these indicators,
the complement evolves by the original rule independently of them.
Iterate to obtain the stated stick fractions, since the expected
remaining limiting mass after $j$ steps is
$(\theta/(1+\theta))^j$. This proves convergence including the
tails, and sorting does not increase $\ell^1$ distances.

We often replace sampling from all items by sampling from a
specified subset of $b'$ items, where the law of the partition
is invariant under relabeling. As $b'\to\infty$ the difference
of the tests tends to zero in $L^2$. Indeed we may use a uniform
subset for this estimate. Compute the first two moments given the
partition. Except for collisions of probability $O_k(1/b')$, up
to $2k$ samples from that subset are a uniform ordered list of
distinct items, as are samples from the full population given no
collision. This proves the claim. Deleting unsampled items uses
first return along a permutation or contraction along the alternating
circuits. The remaining permutation or matching is uniform by
symmetry of the matching, or by the insertion rule for permutations.

## A small uniform graph with two routings

Take $s$ vertices of the same degree as above and a uniform random
connection $M$ of the ports, without girth conditions. Write
$F_N(M)$ for any one fixed test, using local routings $N$.
Let $N,N'$ be independent uniform local routings. We show

$$
\mathbb E_M\big(\mathbb E_N F_N(M)-c_\pi\big)^2\longrightarrow0
\qquad(s\to\infty), \tag{1}
$$

where $c_\pi$ is the corresponding Poisson–Dirichlet test mean.
The first moment is known from the uniform models. For the second
we compare $F_N(M)$ and $F_{N'}(M)$ for fixed routings typical of
this pair.

### Directed comparison

The two permutations on outgoing ports have the form $\sigma$ and
$R\sigma$, where $\sigma=NM$ is uniform and $R=N'N^{-1}$ permutes
within vertex blocks. The number $b$ of points moved by $R$ tends to
infinity in probability by independence and $r\ge2$. Restrict both
tests to these points by the preceding sampling estimate. First
return commutes with left multiplication by $R$ restricted to this
set, since $R$ fixes its complement. Thus on $b$ points we have a
uniform permutation and its product with a fixed derangement $D$.

For the resulting real class function $f$ on $S_b$, Schur
orthogonality gives

$$
\mathbb E f(\sigma) f(D\sigma)=
\sum_\chi |\langle f,\chi\rangle|^2\frac{\chi(D)}{\chi(1)}
$$

using uniform measure and the irreducible characters. The trivial
term is the square of the mean. The sign coefficient tends to zero.
Indeed, up to error $O_k(1/b)$, fix distinct sampled labels by
symmetry. Given their induced permutation, insert the remaining
labels. At step $j$ only the singleton construction preserves sign,
so the conditional mean sign has magnitude at most
$\prod_{j=k+1}^b |2-j|/j=o(1)$.

For nonlinear characters the ratios tend to zero uniformly by the
Larsen–Shalev bound for derangements, in the form
$|\chi(D)|\le\chi(1)^{1/2+o(1)}$ recalled by
[Teyssier and Thévenin, (1.6)](https://arxiv.org/pdf/2411.04347#page=5).
Indeed, for $b\ge5$ every nonlinear irreducible is faithful by
simplicity of $A_b$ and triviality of the center of $S_b$.
Restriction to $\lfloor b/2\rfloor$ disjoint transpositions requires
at least that many dimensions by simultaneous diagonalization.
Parseval now gives (1).

### Undirected comparison

In this case $N,N'$ are perfect matchings respecting the blocks.
Select one $N'$-edge different from an $N$-edge at each vertex
where they differ. Its ends lie in two distinct $N$-edges.
Let $T$ consist of all the selected ends. Then $b=|T|\to\infty$
in probability and $T'=N(T)$ is disjoint from $T$.
The group $H$ of permutations of $T$ preserving the selected
matching fixes $F_{N'}$. Permutations of $T$ here act on $M$
and fix all other ports. Write $P_H$ and $P_S$ for the averaging
projections on functions of $M$, for $H$ and $S=S_T$ respectively.

For $f=F_N$ we have, for $b\ge6$,

$$
0\le\|P_H f\|_2^2-\|P_S f\|_2^2\le 2/b. \tag{2}
$$

In fact the matrix coefficient $\langle f,\tau f\rangle$ for
$\tau\in S$ is central, because each permutation of $T$ extends
to a simultaneous permutation of $T,T'$ preserving $N$. On
averaging over conjugacy and decomposing the unitary action it is
a sum of normalized characters with nonnegative weights totaling
$\|f\|_2^2\le1$. The $H$-average of each normalized character
is its fixed-space dimension divided by its degree. This dimension
is at most one. To see this, the double cosets of $H$ in $S$ are
classified by alternating cycle sizes between two matchings, so
each is stable under inversion. Inversion reverses convolution,
making the double-coset algebra commutative. This algebra acts as
the full commuting algebra on the permutation module on $S/H$
by invariant kernels. Each irreducible therefore has multiplicity
at most one, which equals its $H$-fixed dimension by reciprocity.
Sign has no fixed vectors since $H$ contains a transposition.
The degree bound above now proves (2).

It remains to show $P_S f\to c_\pi$ in $L^2$. First sample only
the $b$ edges of $N$ meeting $T$, suppressing the rest, with
$o(1)$ error in $L^2$ as before. This yields a uniform matching
$M_*$ of $T\cup T'$ and the fixed bridges $N:T\to T'$.
Suppression commutes with the $S$ action because the discarded
$N$-edges are outside $T\cup T'$. In this reduced test we can
equally sample the $b$ edges of $M_*$.

Let $J$ count edges of $M_*$ internal to $T$. Replace the test
by $4^k$ times the probability that the samples all lie on such
edges **and** give the desired partition. This again has $o(1)$
error in $L^2$. For this estimate choose the end in $T$ of each
bridge by a separate fair coin, by symmetry. Among up to $2k$
independent uniform sampled matching edges, the probability any
is a bridge is $O_k(1/b)$ in expectation over $M_*$. The chance
two touch the same bridge is also $O_k(1/b)$ by bounded degree.
Otherwise the required coins are disjoint and each sampled edge
lies in $T$ independently with probability $1/4$. Expansion of
the square gives the estimate. In particular $4J/b\to1$ in $L^2$.

For fixed $M_*$ the $S$-average of the replacement test is

$$
(4J/b)^k\,c_{\pi,J},
$$

where $c_{\pi,J}$ is the mean for a uniform matching against a
fixed matching on $2J$ points, taking the expression as zero if
$J=0$. Indeed permuting $T$ is equivalent to using uniform bridges
with $M_*$ fixed. After removing the $J$ internal edges of $T$,
follow paths through bridges and the residual edges. They induce
a uniform matching on the $2J$ exposed points by symmetry.
Components missing these points are irrelevant. Since
$c_{\pi,J}\to c_\pi$ and $4J/b\le4$, this proves the $L^2$ claim.

By (2), $P_H f\to c_\pi$ in $L^2$ as well. In the inner product
with $F_{N'}$ we may replace $f$ by $P_H f$ exactly. This yields
the required second moment and proves (1).

## Exposing a few vertices

Sample $s\ge2$ distinct vertices uniformly in order, independently
of the graph. Expose the routings outside them. Following the
resulting paths between their ports gives a matching $M$ of the
$ds$ ports, or a bijection $M$ from the $rs$ outgoing to the
$rs$ incoming ports. Index them by sampled vertex and local rank
within the appropriate type of port. We claim that, **for fixed
$s$**, the marginal law of $M$ is within $o(1)$ in total variation
of uniform. There is no assertion of uniformity conditional on the
exposed data.

Choose two specified ports in different sampled blocks, outgoing
in the directed case. Exchange their partners in the full graph.
This transposes the corresponding ends of $M$, by relabeling in
the undirected case and by right composition in the directed case.
These transpositions generate the full symmetric group on the
relevant labels. Hence approximate invariance under each suffices
by averaging over the fixed finite group.

In a uniform configuration conditional on girth, the exchange is
a weight-preserving involution wherever it is valid. With probability
$1-O_d(q^g/n)$, all ends of one edge are farther than $g$ from both
ends of the other, by a ball bound at the random vertices. In that
case no cycle of length at most $g$ is created. One new edge would
need a short old path across the distance. Two new edges would need
such a path or a residual path between the ends of an old edge of
length less than $g$. The latter would contradict the original
girth. This proves the claim for the two uniform configuration laws.

For the uniform undirected graph followed by a uniform orientation,
use [concentration](SATURATION.md). Choosing uniformly a designation
of outgoing ports at each vertex, then a uniform directed configuration
conditional on girth, biases the undirected graph law by its number
$\varepsilon(G)$ of Eulerian orientations. Given the graph its
orientation is uniform, by counting each compatible designation
and bijection once. The bias changes total variation by $o(1)$
because $Z/A_{n,g}\to1$ in $L^1$, with $Z$ a deterministic multiple
of $\varepsilon$. The directed configuration argument applies
for every designation.

### Changing two edges of a greedy history

Keep the order of the pairs. On full histories of girth greater
than $g$ use the weight

$$
w(H)=\prod_{k=1}^m(B_k-F_k)^{-1},
\qquad B_k=\binom{2k}2,
$$

where $F_k$ counts forbidden pairs in the prefix with $2k$ free
ports. The weight is the probability under the greedy process
without the failure test, stopping if stuck. The total mass is at
most one, and that of successful histories is $1-o(1)$ by
[the construction](GREEDY.md#survival-of-the-greedy-construction).
Success here includes the original per-port tests with
$\delta=(\log n)^{-4}$.

First choose two distinct edges uniformly in order, designating
one end of each by fair coins. Exchange their other ends, keeping
times with the designated ends. This auxiliary operation is
involutive on the histories with these choices. For every successful
history, except with probability $o(1)$ over the choices, the
switched history $H'$ has the required girth and

$$
w(H')\ge (1-o(1))w(H). \tag{3}
$$

The same ball estimate gives girth. For a valid switch the loss
$\log(w(H)/w(H'))$ is at most

$$
\sum_k\frac{(F_k-F'_k)_+}{B_k-F_k}.
$$

Bound this sum by charging original forbidden pairs lost at each
step. The free set can change only when one selected edge has
appeared and the other has not, of probability at most $2k/m$.
At most two original free ports are then lost, each involved in
at most $\delta(2k-1)$ forbidden pairs. For a pair still free to
become allowed, a fixed witness path of length less than $g$ in
the original prefix must use a selected edge. Its probability
of being hit is at most $2g/m$. Since $F_k\le\delta B_k$, the
expected total charge divided stepwise by $B_k-F_k$ is
$O(\delta+g\delta)=o(1)$. Markov's inequality gives (3) with a
uniform vanishing error.

In particular, the switched history is itself successful with
probability $1-o(1)$ under the successful history law and the
auxiliary choices. Indeed the involution and (3) bound the mass
sent into unsuccessful full histories, outside the exceptions,
by $1+o(1)$ times their total mass. The same reasoning applies
to any exceptional set of histories of weight $o(1)$, in particular
the exceptions to $Z/A_{n,g}=1+o(1)$ using a sufficiently slow
vanishing tolerance in [the concentration theorem](SATURATION.md).

Now use the actual two ports selected by vertex and rank. Even
given a graph, its history and any orientation, each ordered pair
of designated ends has probability at most $1/(n(n-1))$,
bounded by a constant depending only on $d$ times its auxiliary
probability for distinct edges. Coincidence of the edges has
probability $O_d(1/n)$. Hence all the preceding good events still
hold with probability tending to one. The actual operation retains
the sampled vertices, ranks, outgoing designations if present, and
the routings off the sample. On the good states it is invertible.
The ratio of switched to original probabilities is $w(H')/w(H)$,
with the additional factor $\varepsilon(G)/\varepsilon(G')$
for a uniform orientation. This factor is $1+o(1)$ on the stated
typical histories. Thus on a set of probability $1-o(1)$ the image
has at least $1-o(1)$ times the original point masses. Pairing
these masses proves the required approximate invariance in total
variation, completing the claim about $M$.

## Conditional convergence

For the fixed graph, including its orientation when applicable,
average the test over routings. Replacing the samples by independent
uniform ports of the requisite kind in the $s$ sampled vertices
and averaging over the subset changes this average by $O_k(1/s)$.
Indeed, conditional on using distinct vertices, both experiments
use the same uniform list of vertices and ports.

The restricted test uses just $M$ and the fresh routings on the
sampled vertices. By Jensen's inequality the mean squared distance
of its conditional average from $c_\pi$ is bounded by the mean
square after also conditioning on those vertices and the outside
routings. For fixed $s$ this last quantity differs by $o(1)$ from
the left side of (1), by the marginal claim. Send $n$ to infinity
and then $s$ to infinity. This gives $L^2$ convergence for each
conditional test mean.

On the compact space of decreasing nonnegative sequences of sum at
most one with coordinatewise convergence, the sums $\sum_i x_i^j$,
$j\ge2$, are continuous by $x_i\le1/i$. They separate points
because their values determine the finite measure
$\sum_i x_i^2\delta_{x_i}$ on $[0,1]$. Products of these functions
on mass-one lists are sums of the partition tests, by grouping
the samples and demanding coincidence within each group.
Stone–Weierstrass gives weak convergence in probability in this
compact space. Along any subsequence take a further subsequence
with all countably many test means converging almost surely.
Since the limit and the approximating laws are supported on
mass-one lists, this also gives weak convergence in $\ell^1$.
Indeed weak convergence restricts to a common subspace of full
measure by the open-set criterion, and coordinatewise convergence
there implies $\ell^1$ convergence by truncation. This proves
the theorem.
