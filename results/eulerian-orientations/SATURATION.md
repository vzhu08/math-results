# When the marked-cycle lower bound is attained

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

Use the notation of [the numerical lower bound](CONJECTURE-A.md).
Here $d=2r\ge4$ is fixed, $m=dn/2$, $q=d-1$, $L=\lfloor n^{1/10}\rfloor$
and $M=\lceil(\log n)^2\rceil$. Write

$$
B_n(G)=e^{-\gamma/2}\sqrt{\pi m/L}\,P_n(G).
$$

Recall that $P_n$ counts sets of at most $M$ vertex-disjoint simple
cycles through length $L$ with product weights $q^{-|C|}$ and that
$Z(G)$ is the ratio of the Eulerian orientation count to Schrijver's
bound. The numerical result gives $Z\ge(1-o(1)) B_n$ uniformly.

On a fixed graph, choose the local pairing system with probability
proportional to $2^{\#\text{circuits}}$, relative to the uniform
pairing law. Equivalently take a uniform Eulerian orientation and at
each vertex independently choose a uniform bijection of the incoming
to the outgoing edges. This follows by counting compatible pairs.
Then mark each circuit with probability $1/2$ independently and
let $V$ be the fraction of the $m$ edges marked.

**Deterministic equality criterion.** Along any deterministic
sequence with $Z(G)/B_n(G)\to1$, the law of $V$ converges to the
arcsine law on $[0,1]$, with density $1/(\pi\sqrt{v(1-v)})$.
The probability that two independently sampled uniform edges belong
to the same circuit tends to $1/2$, under the same weighted law.

**Proof.** Such sequences are locally tree-like by the argument
preceding (3) and its application in the
[numerical theorem](CONJECTURE-A.md#proof). In detail
$\log P_n=O_d(1+\log^3 n)$ implies $\log Z=O_d(1+\log^3 n)$ and
hence only $O_{d,h}(1+\log^3 n)$ cycles of each fixed length $h$.

Put $X=1-2V$ and let $f(s)$ be any subsequential limiting moment
generating function of $X$, passing to a weak limit on $[-1,1]$.
Equation (3) of the numerical theorem and
$e^{-s}\mathbb E e^{sX}=F_G(e^{-4s/(dn)})/Z(G)$ yield, with
$R=4s/d$ and $s$ sufficiently large and fixed,

$$
e^{-s}f(s)\ge (1-o_s(1))\frac1{\sqrt{2\pi s}}.
$$

The [color argument](COLORS.md#passing-to-the-limit) gives
$(s f')'\le s f$ for $s>0$. The function $g=I_0$ has
$(s g')'=s g$ and $g>0$, as seen from its series. Then
$(s(f'g-fg'))'\le0$, so $s(f'g-fg')\le0$ by its value at zero.
It follows that $f/g$ is nonincreasing, starting at one. Since
$e^{-s}g(s)\sim1/\sqrt{2\pi s}$, the preceding lower bound forces
$f=g$ everywhere on the positive ray. The integral for $I_0$ is
the moment generating function of the cosine of a uniform angle
on $[0,\pi]$. Uniqueness on bounded intervals gives the asserted
law in every subsequential limit.

Conditioned on the circuits, $X$ is a sum of independent fair signs
times their respective length fractions. Its second moment is the
sum of squared fractions, precisely the conditional probability of
the two-edge event. The limiting second moment is $1/2$.

## Two random graph laws

Let $H_j=\sum_{i=1}^j1/i$, and put $A_{n,g}=\sqrt{\pi m}\,e^{-H_g/2}$.
Consider either of the following graph distributions.

1. A uniform simple $d$-regular graph of girth greater than $g$,
   where $g\to\infty$ and $g^6 q^{2g}/n\to0$.
2. The [greedy process](GREEDY.md) conditional on success with its
   stated $g=\lfloor\log_q(n/(\log n)^{32})\rfloor$.

**Theorem.** For both distributions,

$$
\frac{Z(G)}{A_{n,g}}\longrightarrow 1\quad\text{in }L^1,
\qquad
\frac{Z(G)}{B_n(G)}\longrightarrow1\quad\text{in probability}.
$$

Consequently the conditional law of $V$ given $G$ converges weakly
in probability to the arcsine law. The two-edge probability given
$G$ tends in probability to $1/2$. These statements do not identify
the full joint law of the ordered circuit lengths. For those, see
[the separate routing argument](ROUTING.md). We believe this
concentration result for the two growing-girth laws is new. See
the [dated comparison](../../PRIOR-WORK.md#orientation-concentration)
and [scope of the checks](README.md#verification).

The first moment upper bound
$\mathbb E Z\le(1+o(1)) A_{n,g}$ is available in both cases.
For the first use [Srimani, Verstraete and Yang, Theorem 6.1](https://arxiv.org/pdf/2611.29726v1#page=23).
For the second use (1) of the greedy proof. It remains to establish
a typical lower bound, including the factor $P_n$.

## Comparing small prescribed sets of edges

Set $h=\lceil 2\log_q n\rceil-1$. In case 1 use the entire graph.
In case 2 initially use the *partial* graph at
$k_*=\lceil m/(\log n)^6\rceil$ free pairs before conditioning on
success. To this stage there cannot be failure for large $n$, since
$O_d(q^g)$ bounds the number of forbidden partners per port. A
high-probability lower bound on its packing sum transfers to the
completed graph after conditioning, as the old cycles persist and
success has probability $1-o(1)$.

Use labeled ports, and let $p_j=\prod_{i=0}^{j-1}(2m-2i-1)^{-1}$.
For either graph just specified we claim the following estimates,
where $\xi=(\log n)^{-2}$.

* Any prescribed matching of $j\le2h$ port pairs is present with
  probability at most $(1+O_d(\xi))p_j$.
* For one prescribed simple cycle of length $g<j\le h$, the
  probability is also at least $(1-O_d(\xi))p_j$.

**Case 1.** The uniform complete pairing conditioned on girth
greater than $g$ projects to the required graph law, since a simple
regular graph has the same number of port presentations as any
other. Denote the girth event by $A$ and a prescribed matching by
$J$. We compare $\Pr(A\mid J)$ with $\Pr(A)$, without an additive
error on the scale of these possibly tiny probabilities.

To unforce a pair $ab$ from a uniform matching containing $J$, exclude
all ports of the other forced pairs. Transpose $b$ with a uniformly
random remaining port $x\ne a$, allowing $x=b$. This makes the
matching uniform with the other pairs still forced, by symmetry
or by the uniform new partner of $a$ and uniform residual matching.
If $x\ne b$, with $xy$ its old pair, the new edges are $ax,by$.
Starting with girth greater than $g$, this preserves $A$ whenever
both ends of $xy$ are at distance greater than $g$ from both ends
of $ab$. A short cycle using just one new edge would contradict
the distance. A cycle using both requires either an old path between
the two distant sets or a residual path between the ends of a
removed edge, the latter of length at least $g$. Only $O_d(q^g)$
choices are excluded. Unforce every pair to obtain
$\Pr(A)\ge (1-O_d(j q^g/n))\Pr(A\mid J)$, giving the upper estimate.

Conversely force each successive prescribed pair by joining its
two ports together and joining their former partners, leaving it
alone if already present. The resulting law is uniform conditional
on $J$, by symmetry on the unconstrained ports. Suppose $J$ is a
simple cycle longer than $g$. Given $A$, with probability
$1-O_d(j^2 q^g/n)$ all its specified vertices are originally at
mutual distances greater than $g+2$, by vertex symmetry and the
size of a ball. On this event the switches simultaneously insert
the desired cycle and a matching on former neighbors, called tips.

To check girth, group each specified vertex and its two tips.
Different groups were at distance greater than $g$. A residual
path within a group between its center and a tip has length at
least $g$, and one between distinct tips has length at least $g-1$,
since their two incident edges to the center were removed. All new
edges go between groups. A short cycle using any nonempty residual
segment must either traverse between groups in the residual graph
or use at least two new edges in addition to such a segment within
a group. Both are impossible. The new edges alone have only the
desired cycle. This proves $\Pr(A\mid J)\ge(1-O_d(j^2q^g/n))\Pr(A)$
and yields the lower estimate by Bayes' formula.

**Case 2.** For the upper estimate apply the [schedule comparison
(3)](GREEDY.md#process-and-likelihood-comparison). In a reference
partial matching, inclusion is no more likely than in the complete
matching. For the lower estimate fix distinct scheduled steps for
the $j$ pairs of the cycle before reaching $k_*$. Until their
scheduled steps protect both ports of each pair. At other steps
call a pair neutral if it avoids every protected port.

Compare the actual and uniform schedule probabilities. With $2k$
free ports and $w\le2j$ still protected, the reference fraction
$p$ of neutral pairs is $1-O(w/k)$, bounded below by $1/2$.
Excluding a fraction at most $\delta=(\log n)^{-4}$ of all pairs
leaves neutral probability at least $(p-\delta)/(1-\delta)$.
Relative to $p$ the loss is $O(\delta w/k)$. Each prescribed
choice, when allowed, is at least as likely as in the reference
process. Therefore the probability of the schedule is at least
$1-O_d(\xi)$ times its reference probability, multiplied by the
probability that every prescribed choice is allowed in the following
auxiliary experiment. Force the scheduled choices, and at all
other steps choose uniformly among allowed neutral pairs. This
comparison follows by multiplying the conditional probabilities
along each successful history and summing. It does not assume that
conditioning on future choices leaves the transitions unchanged.

In the auxiliary experiment ignore the forced steps and consider
the neutral matching on the $2m-2j$ ports outside the prescribed
pairs. There are always at least $2k_*-2j$ such unpaired ports.
The forbidden fraction per neutral port is at most $2\delta$ by
the ball bound, even if a forced choice was inadmissible. Thus
the upper schedule comparison applies to this matching on its own
with parameter $2\delta$. Its proof uses only that degree bound,
so forced steps affecting admissibility do not change it. For a
specified path of length $l\le g$ on neutral edges its inclusion
probability is at most $2(2m)^{-l}$ for large $n$, by (3) and
$j,l=O_d(\log n)$.

Between two distinct specified vertices there are at most
$n^{l-1}d^2(dq)^{l-1}$ choices of a simple path of length $l$
including its ports. A union bound gives probability
$O_d(j^2 q^g/n)$ of a neutral path of length at most $g$ between
any two distinct cycle vertices. In its absence every prescribed
step is allowed. Indeed a shorter route before inserting an edge
must contain a neutral segment between two distinct cycle vertices
or use only cycle edges, which would already require at least $g$
steps. This proves the schedule lower estimate. Finally the sum of
the reference schedule probabilities is at least
$p_j(1-j k_*/m)$, since the step order in a uniform full matching
is uniform. All the errors are $O_d(\xi)$ as required.

## Cycle weight and packing

In the specified full or partial graph let $Y_i$ be the number of
simple cycles of length $i$, and set

$$
W=\sum_{i=g+1}^h q^{-i}Y_i,\qquad S=\frac{H_h-H_g}{2}.
$$

The comparison and the count $(n)_i(dq)^i/(2i)$ of specified
cycles give $\mathbb E W=S+O_d(\xi S)=S+o(1)$. Here $(n)_i$
is the falling factorial, and $(n)_i d^i p_i=1+O_d(h^2/n)$.
Similarly the contribution of ordered vertex-disjoint pairs to
$\mathbb E W^2$ is at most $(1+O_d(\xi))S^2$. Since $S=O(\log\log n)$
this is at most $S^2+o(1)$.

The expected total product weight of ordered intersecting pairs,
including identical cycles, is $o(1)$. Identical pairs cost
$O_d(\sum_{i>g} q^{-i}/i)=o(1)$. For distinct pairs, the upper
comparison on at most $2h$ prescribed edges lets us use the
unrestricted uniform matching up to a factor $1+O_d(\xi)$.
Condition on one specified $i$-cycle. A distinct intersecting
$j$-cycle can be traversed from a vertex of that cycle using at most
$i d q^{j-1}$ instructions. It must use a fresh edge. At the last
such edge it must reach the old vertex set. During a successful
traversal the partner of each new port is freshly exposed, since
the new cycle is simple. At each exposure the chance of landing in
that set is $O_d(i/n)$, so a union bound costs $O_d(ji/n)$.
After weighting by $q^{-j}$, then summing over the first cycle
and all lengths, this gives $O_d(h^4/n)$.
This exposure argument is related to the overlapping cycle estimate
in [the proof of SVY Theorem 6.1](https://arxiv.org/pdf/2611.29726v1#page=25).

It follows that $W=S+o_{\mathbb P}(1)$ by the second moment
bound and that the intersecting product weight is $o_{\mathbb P}(1)$.
In the exponential series $e^W$ discard intersecting lists and lists
longer than $\lfloor M/2\rfloor$. The relative costs are at most
half the intersecting weight and $2^{-\lfloor M/2\rfloor}e^W$
respectively. Hence the packing sum through length $h$ with this
cap is at least $(1-o_{\mathbb P}(1)) e^S$.

## Finishing the proof

The first moment bound gives $Z\le n$ with probability tending to
one. On this event $\ell=O(\log n)$ by Jensen. Extend each of the
last packings by cycles from lengths $h+1$ through $L$, as at the
end of the [numerical proof](CONJECTURE-A.md#proof). The extra
factor is at least $(1-o(1))\exp((H_L-H_h)/2)$. Consequently

$$
B_n(G)\ge(1-o_{\mathbb P}(1))e^{-\gamma/2}
\sqrt{\pi m/L}\,\exp((H_L-H_g)/2)
=(1-o_{\mathbb P}(1)) A_{n,g}.
$$

Since $Z\ge(1-o(1))B_n$, the negative part of $Z/A_{n,g}-1$
tends to zero in probability and is bounded by one. Its expectation
tends to zero, so the same follows for the positive part by the
first moment upper bound. This proves both ratio claims. Every
subsequence admits a further one with $Z/B_n\to1$ almost surely.
Applying the deterministic criterion there proves the claimed
conditional distributional limits.
