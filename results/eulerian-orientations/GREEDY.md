# Greedy high-girth graphs with few Eulerian orientations

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

Fix even $d\ge4$. Put $m=dn/2$, $q=d-1$,
$S_d(n)=[2^{-d/2}\binom d{d/2}]^n$ and $H_g=\sum_{i=1}^g1/i$.
An independent uniform perfect matching of the ports at each
vertex of a regular graph decomposes the edges into $X$ circuits.
Write $Z_z(G)=\mathbb E z^X$. By the circuit-partition identity,
$Z_2(G)=\varepsilon(G)/S_d(n)$ where $\varepsilon$ counts Eulerian
orientations.

**Theorem.** Set

$$
g=\left\lfloor\log_q\frac{n}{(\log n)^{32}}\right\rfloor .
$$

The process below succeeds with probability $1-o(1)$ and gives
simple $d$-regular graphs of girth greater than $g$. For any fixed
real $z>1$, conditional on success, its output satisfies

$$
\mathbb E Z_z(G)
\le(1+o(1)) e^{-(z-1)H_g/2}
\prod_{k=1}^m\left(1+\frac{z-1}{2k-1}\right). \tag{1}
$$

In particular for every sufficiently large $n$ some such graph has

$$
\frac{\varepsilon(G)}{S_d(n)}
\le (1+o(1)) e^{-\gamma/2}
\sqrt{\frac{\pi d n}{2\log_q n}}. \tag{2}
$$

Indeed $g\sim\log_q n$, and at $z=2$ the product is
$4^m/\binom{2m}m\sim\sqrt{\pi m}$. This improves the upper example
coefficient in [Srimani, Verstraete and Yang,
Theorem 6.1](https://arxiv.org/pdf/2611.29726v1#page=23) by a
factor $\sqrt2$. Their estimate is for a uniform graph conditioned
on girth. Our sampling law is different. High-girth greedy
construction itself has precedents including [Linial and
Simkin](https://arxiv.org/abs/1911.09640), whose algorithm starts
from a Hamilton cycle and pairs minimum-degree vertices. The
orientation estimate is the point here. We believe this upper
example coefficient is new. See the
[dated comparison](../../PRIOR-WORK.md#greedy-orientation-bound)
and [scope of the checks](README.md#verification).

## Process and likelihood comparison

Start with $d$ labeled free ports at each vertex. At a stage with
$2k$ free ports, call a pair forbidden if its vertices have distance
less than $g$ in the current partial graph. Distance across components
is infinite. Put $\delta=(\log n)^{-4}$. If some port has more than
$\delta(2k-1)$ forbidden partners, declare failure. Otherwise join
a uniformly random allowed pair, and repeat. A successful process
has no cycle of length at most $g$ because the endpoints of each new
edge were at distance at least $g$. For estimates after failure,
continue by uniform unrestricted pairing, without changing the
failure flag. All randomness of this process is independent of
the local matchings used to count circuits.

Our reference process pairs two uniformly random free ports at each
step with no restrictions. Its state at $k$ is a uniform partial
matching with $m-k$ edges. We will use the following upper comparison
for the continued process, including histories with a failure. If an
event at stage $k$ prescribes $h$ disjoint pairs already present and
$l$ other specified ports free, its probability is at most its
reference probability times

$$
\exp\{O(\delta(2h+l)\log(2m))\}. \tag{3}
$$

To prove this, fix the exact distinct steps of the $h$ prescribed
pairs before stage $k$. Each prescribed step costs at most a factor
$(1-\delta)^{-1}$ relative to uniform. At any other step with $2j$
free ports one must avoid all $w\le2h+l$ still protected ports,
including ends of future prescribed pairs. The reference probability
$p$ of avoiding them is $\binom{2j-w}2/\binom{2j}2$. Infeasible
schedules can be dropped. The conditional probability of touching
them under the actual rule is at least
$1-p-\delta w(2j-1)/\binom{2j}2$, by counting forbidden choices
incident to those ports and dividing by the total number of pairs.
Thus when $j\ge 2(2h+l)+2$, so $p$ is bounded below, the avoidance
ratio is at most $1+O(\delta(2h+l)/j)$. For the $O(2h+l)$ smaller
steps use $(1-\delta)^{-1}$. This proves (3) by multiplication
and summation over schedules. The case $h=l=0$ is immediate.

## Survival of the greedy construction

Order the ports at each vertex. From a free port one can name every
other free port at distance less than $g$ by one of $D=O_d(q^g)$
instructions. A shortest path selects a first port different from
the starting free port, thereafter avoiding the incoming port, and
finally selects a free port at its last vertex. Include also the
distance-zero instructions. Revisiting a vertex can be disallowed
within each instruction.

Fix the starting port and $s$ instructions. In the reference state
the probability that the start and $s$ distinct other outputs are
all free and the instructions work is at most

$$
(2k/m)^{s+1} \tag{4}
$$

for $s\le\lceil\log n\rceil$ and large $n$. Reveal just the free
status of the starting port, the pairs along the instructions as
needed and the free status at each output. A required new free
status always concerns an unexposed port on success. A previously
exposed paired end cannot be free and a previously tested free
output would violate distinctness. The remaining reference matching
is uniform with at most $2k$ free ports among at least
$2m-O(sg+1)\ge m$ ports. Multiplying these conditional bounds gives
(4), even with shared path segments. Each successful transcript of
the deterministic exposure prescribes at most $sg$ pairs and $s+1$
free ports. Applying (3) to each disjoint transcript increases (4)
by a factor at most two, since $\delta\log^3 n=o(1)$.

For $k\le(\log n)^7$, use $s=1$ and count all possible starts and
instructions. The expected number of ordered forbidden pairs is at
most $O_d(k^2 q^g/m)$. Summing over those $k$ gives $o(1)$.
For larger $k$, use $s=\lceil\log n\rceil$. A port with more than
$\delta(2k-1)$ forbidden partners has at least $(\delta k/2)^s$
ordered instruction lists giving distinct other free ends.
By (3)–(4), the probability at a given stage that such a port exists
is at most

$$
\frac{2m\cdot D^s\cdot 2(2k/m)^{s+1}}{(\delta k/2)^s}
\le 8m\left(\frac{4D}{\delta m}\right)^s .
$$

This too sums to $o(1)$. The rule therefore reaches completion
without failure with probability tending to one.

## Lengths of the open paths

Fix the local matchings. Together with the partial graph edges they
form an alternating union on the ports of completed circuits and
$k$ open paths. Each free port is an endpoint. The length of an
open path here counts **graph edges** only. Let $L_k$ be the number
of open paths of length at least $g$.

In the reference state the expected fraction $L_k/k$ is

$$
p_k=(1-k/m)^g+O(g^2/m). \tag{5}
$$

A uniform free port samples the paths uniformly. Starting there,
follow the fixed local pair, test whether its other end has a
graph edge, cross it if present, and repeat. The probability of
$g$ consecutive crossings is the product, for $i=0,\ldots,g-1$,
of $2(m-k-i)/(2m-2i-1)$, interpreted as zero once the numerator
vanishes. Indeed after $i$ crossings there are $2m-2i-1$ unexposed
ports and $m-k-i$ unexposed graph edges. The next local partner
must be unexposed because the exploration began at a free end and
every earlier local pair was fully traversed. Comparison of the
factors with $1-k/m$ gives (5).

Under the actual process, including its continuation, for each $k$

$$
\Pr\{|L_k-kp_k|>C\delta m + m^{2/3}\}
\le 2\exp(-c m^{1/3}) \tag{6}
$$

for absolute positive constants $C,c$. Here is the bounded
differences argument. With $k$ fixed as target, assign to each
current partial matching its expected final $L_k$ under an
unrestricted continuation to that target. For different choices
of the next pair these values differ by at most an absolute
constant. Transport continuations by a permutation of at most
four free ports sending one choice to the other. This changes at
most four graph edges by deletion and four by insertion. Each edit
affects only boundedly many paths or circuits, with the local
matching held fixed. The conditional drift of this potential at
an actual step is therefore $O(\delta)$, since at most a fraction
$\delta$ of choices is excluded. Center each increment by its
conditional expectation. The resulting martingale has bounded
increments over at most $m$ steps. Azuma's inequality gives (6)
since the potential starts at $k p_k$ and ends at $L_k$.
All bounds are uniform in the fixed local matchings.

## The cost of closing circuits

Let $Y_k$ count completed circuits at stage $k$, including in the
unrestricted continuation. Each of the $k$ paths has exactly one
pair of endpoints whose joining closes it. The chance of creating
a circuit is at most $1/((1-\delta)(2k-1))$ at every step, also
after failure. Multiplying the corresponding conditional factors
gives

$$
\sup_k \mathbb E z^{2Y_k}
\le\prod_{j=1}^m\left(1+\frac{z^2-1}{(1-\delta)(2j-1)}\right)
\le m^{O_z(1)}. \tag{7}
$$

Write $A_k$ for no failure in the steps already taken at stage
$k$, and $W_k=\mathbb E[{\bf1}_{A_k}z^{Y_k}]$. On histories which
pass the next test, a path of length less than $g$ cannot close
at this step. The endpoints already have a walk of that length
between them. On histories failing the test the next indicator is
zero. Thus, with $a=z-1$,

$$
W_{k-1}\le W_k+
\frac{a}{(1-\delta)(2k-1)}
\mathbb E[{\bf1}_{A_k} z^{Y_k} L_k/k]. \tag{8}
$$

Set $k_0=\lceil m/(\log n)^2\rceil$. For $k\ge k_0$, (5)–(7)
and Cauchy–Schwarz bound the last expectation by

$$
W_k\left((1-k/m)^g+O((\log n)^{-2})\right)
+O_z(\exp(-c' m^{1/3})).
$$

For $k<k_0$ use $W_k$. The exponential errors remain negligible
after multiplication by a polynomial as in (7). Iterating (8)
from $W_m=1$ and comparing the factors with the full product
gives

$$
\log W_0\le
\sum_{k=1}^m\log(1+a/(2k-1))
-\frac a2\sum_{k=1}^m\frac{1-(1-k/m)^g}{k}+o(1).
$$

Indeed the uniform fraction error and $\delta$ cost
$O_z((\log n)^{-1})$ in total. For $k\ge k_0$ the logarithm
expansions and replacement of $2k-1$ by $2k$ cost $O_z(1/k_0)$.
Inserting the omitted savings for smaller $k$ costs at most
$O_z(g k_0/m)=o(1)$.

The last sum equals $H_g+O(g/m)$. It is a right Riemann sum
for the decreasing function
$[1-(1-x)^g]/x=\sum_{i=0}^{g-1}(1-x)^i$ on $[0,1]$.
Average the bound for $W_0$ over the independent local matchings
and divide by the probability of success. This proves (1).
