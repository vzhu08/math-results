# A square-root correction for Eulerian orientations

Vincent Zhu · Research direction

Mathematical development, writing and formalization with OpenAI Codex · 17 December 2026

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean uniform bound](uniform/README.md) · [Lean packing bound](packing/README.md)

**Version 4 · Uniform bound verified in Lean.** For each fixed even $d\ge4$, the
[numerical bound](CONJECTURE-A.md) gives every $d$-regular
pseudograph a factor of at least

$$
(1-o(1))e^{-\gamma/2}\sqrt{\frac{\pi d n}{4\log_{d-1}n}}
$$

above Schrijver’s lower bound. We believe this uniform coefficient,
$\sqrt{d/2}$ times that in [Conjecture A](https://arxiv.org/pdf/2611.29726v1#page=4),
is new. See the [dated comparison](../../PRIOR-WORK.md#eulerian-orientations)
and [scope of the checks](#verification). The best coefficient is open.

Version 3 adds [greedy upper examples](GREEDY.md) with a coefficient
$\sqrt2$ times our lower bound. For high-girth random graphs,
[concentration](SATURATION.md) identifies the typical number and
[the routing theorem](ROUTING.md) gives two Poisson–Dirichlet
limits for the ranked lengths of circuits on a typical fixed
graph. The laws of the graph and the allowed girth ranges are
specified separately in those statements. See the comparisons for
[upper examples](../../PRIOR-WORK.md#greedy-orientation-bound),
[concentration](../../PRIOR-WORK.md#orientation-concentration)
and [conditional circuit sizes](../../PRIOR-WORK.md#conditional-circuit-sizes).

The [numerical argument](CONJECTURE-A.md) uses a [length penalty](PENALTY.md)
and a [two-color calculation](COLORS.md) with a [tree limit](PRESSURE.md).
A separate [port correlation inequality](PORTS.md) has its own
[comparison](../../PRIOR-WORK.md#free-eulerian-ports).

The proof below is the first version’s general moment argument.
It applies even to graphs with varying degrees.
A local pairing can close a circuit or leave it visible in a
smaller graph. Our argument keeps track of both possibilities.
It transmits an entire family of short cycle packings to the
next scale. The spectral estimate only has to supply cycles in
the new length interval.

## Result

Use the conventions of [Srimani, Verstraete and Yang (SVY),
arXiv:2611.29726v1](https://arxiv.org/pdf/2611.29726v1), §§1–3.
Edges are distinct. A loop has two incidences and two directions.
Let $G$ be a pseudograph with all degrees even. At every vertex take
an independent uniform perfect matching of the incidences. This
partitions the edges into $X$ circuits, which can revisit vertices.
Write $Z_z(G)=\mathbb E z^X$ and let

$$
m=\sum_v (d_v/2-1)_+.
$$

**Theorem.** For each fixed real $z>1$ there is a constant $c_z>0$
such that on every such graph

$$
Z_z(G)\ \ge\ c_z\left(\frac{m+2}{\log(m+2)}\right)^{(z-1)/2}.
$$

In particular the number of Eulerian orientations is at least

$$
c_2\sqrt{\frac{m+2}{\log(m+2)}}\prod_v 2^{-d_v/2}\binom{d_v}{d_v/2}.
$$

Indeed, an orientation compatible with all the matchings directs
each circuit consistently. Counting compatible pairs in the other
order gives $\prod_v (d_v/2)!$ choices of matchings per orientation.
This is the classical circuit-partition identity in SVY (2.1)–(2.2).

For fixed even $d\ge4$ the bound gives the order requested in SVY
§7, first bullet, on all $d$-regular pseudographs. Their Theorem 6.1
gives examples of matching order. This first argument leaves the coefficient
unspecified. The [later proof](paper.pdf) gives an explicit constant.

## Reduction to degree four

Discard isolated vertices. Pair through each degree-two vertex,
suppressing paths and setting aside components consisting entirely
of degree-two vertices. Each such component contributes a factor $z$.
For a vertex of degree $2r\ge4$, take a path of $r-1$ new vertices.
Supply each vertex with enough ports to bring its valency to four,
counting path edges. There are $4(r-1)-2(r-2)=2r$ ports. Assign the
old incidences to these ports by an independent uniform bijection.
This also works for a path of one vertex.

Independent uniform local pairings on the new vertices pair up the
ports. No circuit lies entirely in the path edges, since a tree has
no nonempty closed trail. The random bijection makes the induced
matching on the old incidences uniform by symmetry, independently
at each old vertex. Consequently, apart from the factors set aside,
$Z_z(G)$ is an average of $Z_z$ on 4-regular pseudographs of order
$m$. When $m=0$ the assertion follows from $Z_z\ge1$.

## Packing short cycles

We give the proof for any fixed even regular degree $d\ge4$ and
order $n$. All implied constants may depend on $d,z$. Put $q=d-1$,
$a=z-1$, $b=a/2$. All unmarked logarithms are natural. Write

$$
L_n=\lfloor n^{1/10}\rfloor,\qquad M_n=\lceil(\log n)^2\rceil.
$$

A packing is an unordered set of vertex-disjoint simple cycles,
including loops and digons and identifying rotations and reversals.
Its weight is the product of $p_C=a q^{-|C|}$ over its cycles.
Let $P_n(G)$ sum these weights over packings with at most $M_n$
cycles of lengths at most $L_n$, including the empty packing.

For a fixed packing, its cycles are circuits of the random pairing
with probability $\prod_C q^{-|C|}$, by independence at distinct
vertices. Expanding $(1+a)^X$ over marked subsets of circuits gives
$Z_z(G)\ge P_n(G)$. Also

$$
\ell=\sum_{C\text{ simple}} q^{-|C|}\le\mathbb E X\le dn/2,\qquad
\log Z_z\ge(\log z)\ell
$$

by Jensen. Hence $P_n\le\sum_{k\le M_n}(a\ell)^k/k!$ and
$\log P_n=O(1+\log^3 n)$. Whenever $\ell>\log^4 n$ and $n$ is
large enough we already have $Z_z\ge(n/L_n)^b P_n$. In the estimates
below take $\ell\le\log^4 n$.

## A supply of additional cycles

The following uniform estimate also permits a forbidden set of
at most $M_n L_n$ vertices. Take integers
$2\log_q n\le A<B\le 2n^{7/25}$ with $B/A\to\infty$.
For any cap $K\ge(\log n)^2/2$, the sum of weights over packings
avoiding the forbidden set, of at most $K$ simple cycles with
lengths in $[A,B]$, is at least

$$
(B/A)^b \exp\{-O(1/A+n^{-1/10})\}. \tag{1}
$$

**Prune concentrations.** Delete the forbidden vertices. While
some remaining vertex lies on simple cycles of lengths at most $B$
of total $q^{-|C|}$ weight greater than $\delta=n^{-1/2}$, delete it.
Each further deletion destroys more than $\delta$ of the original
sum, with no cycle charged twice. The resulting induced graph $H$
misses $k=O(n^{1/2}\log^4 n)$ vertices. Its average degree is at least
$d-dk/(n-k)$.

**Count walks.** Let $w_i$ count rooted directed closed walks on $H$
with immediate reversals forbidden also across the root.
By SVY Proposition 3.1 these are traces of powers of the
nonbacktracking matrix, whose eigenvalues have modulus at most $q$.
One eigenvalue is real and at least $q-O(k/n)$, and the at most
$2n$ nonreal eigenvalues have modulus at most $\sqrt q$.
Use the subinterval starting at the first even length and ending at
the last odd length. A negative real eigenvalue contributes a
nonnegative sum on each even-odd pair, since $x^i/i+x^{i+1}/(i+1)
\ge0$ for even $i$ and $-1\le x\le0$. The positive eigenvalue loses
$O(kB/n)$ against $q$ by Bernoulli's inequality. The nonreal terms
cost at most $n\sum_{i\ge A}q^{-i/2}/i=O(1/A)$. Thus

$$
\sum_{A\le i\le B}\frac{w_i}{2i q^i}
\ge \tfrac12\log(B/A)-O(1/A+kB/n).
$$

**Remove nonsimple walks.** Put $W=\sum_{i=1}^B w_i/(2i q^i)$.
Let $R_v$ be the sum of $q^{-j}$ over nonempty closed walks from
$v$ of lengths $j\le B$ without internal immediate reversal,
allowing reversal across the root. Strip opposing first and last
edges repeatedly. A nonempty cyclically reduced core remains, since
otherwise there would have been an internal reversal. A fixed rooted
core admits at most $d q^{h-1}$ tails of length $h\ge1$ on each
out-and-back extension, of added length $2h$. Hence

$$
\sum_v R_v\le (1+\sum_{h\ge1}d q^{h-1-2h})
\sum_{j\le B}w_j q^{-j}=O(BW).
$$

Each nonsimple walk counted in $W$ can be rotated to give a directed
simple cycle based at a repeated vertex $v$ followed by a nonempty
walk counted by $R_v$. Use a shortest positive gap between two equal
vertices on the cyclic list. For length $i$ the concatenation has at
most $i$ rooted rotations, even for a periodic walk. Each simple cycle
at $v$ has two directions, including a loop. The nonsimple part is
therefore at most $\sum_v\delta R_v=O(\delta BW)$. Since the simple
part is at most $\ell$, we get $W=O(\log^4 n)$, and the nonsimple
part is $O(n^{-1/10})$. This establishes simple-cycle mass in the
interval of at least $\tfrac12\log(B/A)-O(1/A+n^{-1/10})$.

**Pack.** Retain cycles from this interval until their total
$p_C$ weight $s$ reaches $b\log(B/A)$, or exhaust them. Overshoot
is at most $a\delta$. Thus $s=O(\log n)$ and the shortfall is
$O(1/A+n^{-1/10})$. In the exponential series $e^s$, interpret
$s^j/j!$ as weighted ordered lists of $j$ cycles divided by $j!$.
The terms with two intersecting entries, repetitions included,
weigh at most

$$
\tfrac12 e^s\sum_C p_C\sum_{D:V(C)\cap V(D)\ne\emptyset}p_D
\le \tfrac12 e^s s B a\delta.
$$

Lists longer than $K$ weigh at most $2^{-K}e^{2s}$.
The surviving lists count packings with their correct weights.
Both losses are $O(n^{-1/10}e^s)$, giving (1).

## Smoothing with a packing carried forward

Choose a uniform set $T$ of $t=\lfloor n^{4/5}\rfloor$ vertices,
independent of the matchings. Expose all matchings outside $T$.
Each chain between free incidences becomes an edge of a $d$-regular
pseudograph $G_T$ on $T$. Let $Y$ count the completed circuits
disjoint from $T$. Conditional on the exposure, the remaining
matchings are fresh and uniform. In particular

$$
Z_z(G)=\mathbb E[z^Y Z_z(G_T)].
$$

We claim that under $\ell\le\log^4 n$,

$$
\mathbb E[z^Y P_t(G_T)]\ge
P_n(G)\left(\frac{n L_t}{t L_n}\right)^b
\exp\{-O(n^{-1/50})\}. \tag{2}
$$

To see what the left side counts, complete all matchings. Mark a
subset of circuits, paying $a$ per mark. Among those meeting $T$,
require at most $M_t$ marked circuits, each with at most $L_t$ visits
to $T$, and require all those visits to be at distinct vertices
across the marked family. There is no constraint on marked circuits
missing $T$. The expected sum is precisely the left side of (2).
Indeed, a circuit meeting $T$ projects by following the chains, and
each projected circuit lifts uniquely because the chains are fixed.
For a simple packing on $G_T$ the required pairings at $T$ have
probability equal to the product of $q^{-1}$ per visit. The choices
of marks outside $T$ give the remaining factor $z^Y$.

Start with any packing counted in $P_n$. Adjoin a packing avoiding
all its vertices, using (1) with

$$
A=L_n+1,\qquad B=\lfloor (1-n^{-1/50}) n L_t/t\rfloor,
\qquad K=M_t.
$$

These parameters satisfy (1) for large $n$ since $B\sim n^{7/25}$
and $M_t\sim(16/25)\log^2 n$. The union determines both original
packings by length. For each such union the probability that $T$
meets any cycle in the first packing is at most
$M_n L_n t/n=O(n^{-1/10}\log^2 n)$. For any cycle in the second,
the number of visits to $T$ has hypergeometric distribution of
mean at most $(1-n^{-1/50})L_t$ and variance at most $L_t$.
Chebyshev and a union bound over the second packing give probability
at most $M_t n^{1/25}/L_t=O(n^{-1/25}\log^2 n)$ of exceeding the
length cap anywhere. Otherwise, when the first packing also misses
$T$, all marking constraints hold. The choice of $T$ is independent
of the prescribed pairings. Thus each union contributes at least
$1-O(n^{-1/50})$ times its weight to the expectation. Summing and
using (1) proves (2), including the rounding errors in $B/A$.

## Closing the induction

Let $F(n)$ be the lesser of 1 and the minimum over all $d$-regular
pseudographs on $n$ vertices of

$$
\frac{Z_z(G)}{(n/L_n)^b P_n(G)}.
$$

It is positive for each $n$. The large-$\ell$ case needs no recursion.
In the other case insert the bound defining $F(t)$ into the smoothing
identity and apply (2). For some fixed $C,N$ and all $n>N$,

$$
F(n)\ge F(\lfloor n^{4/5}\rfloor)\exp(-C n^{-1/50}).
$$

The error sum is bounded uniformly along this descent. For example,
choose $N$ so that each step at least halves the argument and sum
backwards by a geometric series. The finitely many base values
therefore give $\inf_n F(n)>0$.

Finally, if $\ell\le\log^4 n$, use (1) with no forbidden vertices,
$A=\lceil2\log_q n\rceil$, $B=L_n$ and $K=M_n$. It gives
$P_n\ge (1-o(1))(L_n/(2\log_q n))^b$. For larger $\ell$ Jensen
alone suffices. This proves $Z_z(G)\gg_{d,z}(n/\log n)^b$ and
completes the theorem by the degree-four reduction.

The positive constant depends on a finite starting range and the
accumulated errors. The [penalized descent](PENALTY.md) sharpens
the estimates at the final scales to obtain the explicit coefficient
in [the regular case](CONJECTURE-A.md).

## Verification

The [standalone project](uniform/README.md) proves equation (1) of
[the numerical bound](CONJECTURE-A.md). Its final declaration
[`PortField.uniform`](uniform/AstraLive/Solution.lean) quantifies over
all port pairings, with one threshold for each degree and tolerance.
A clean build and an isolated comparison with the independently stated
target passed with only `propext`, `Classical.choice` and `Quot.sound`.
The [preprint](paper.pdf) gives the mathematical proof.

The [weighted packing proof](packing/README.md) verifies equation (2)
of the same note. Run `lake build Check` in `packing` to check
[`PortField.uniform_packing`](packing/AstraLive/Result.lean) and its
three supporting declarations. The additional very short cycle gain,
the variable-degree moment argument on this page and the greedy and
random graph results remain written arguments.
The earlier three formal lemmas and the finite tests below have their
own narrower scopes. Vincent Zhu directed the research. OpenAI Codex
developed and formalized the argument, wrote the paper and checkers
and performed the local checks. There has been no independent peer review.

From this project directory run `python3 -B check_packings.py` with
Python 3.7 or later and assertions enabled. The [checker](check_packings.py)
compares the polynomial in $a$ for each number and maximum length
of retained marked circuits. It enumerates both the original
matchings and degree-two edge subsets on the suppressed graph.
It also checks the orientation count and symmetry of the exposed
ports on paths through degree eight. Expected output follows.

```text
Conditional marking identities: 1460
Distinct port matchings: [3, 15, 105]
```

The formal lemma
[`CircuitDescent.uniform_bound`](CircuitDescent.lean) verifies
the last recurrence argument. Set $F(0)=1$. We may weaken the loss
to $C/\log n$ above a fixed threshold. Since $t^5\le n^4$, the
quantity $F(n)\exp(-4C/\log n)$ is bounded below by its value at $t$.
Lean assumes positivity and this proof's one-step estimate for $F$.
The pairing, spectral and packing estimates are outside that lemma.

For version 2, also run `python3 -B check_colors.py` and
`python3 -B check_ports.py`. The [color check](check_colors.py)
compares exact sums for 88,200 assignments on ten graphs.
The [port check](check_ports.py) tests 61,983 inequalities in
948 systems and gives the four-point counterexample.

Two further lemmas are in [CircuitChecks.lean](CircuitChecks.lean).

* `CircuitDisk.contract` proves the scalar Asano contraction used
  to [locate zeros](PRESSURE.md#a-circle-argument). It tests
  opposite interior points and uses the parallelogram identity.
* `CircuitBessel.ratio_antitone` compares the two functions in
  [the limit argument](COLORS.md#passing-to-the-limit). For a
  subsolution $f$ and a positive solution $g$ of
  $xg''+g'=xg$, the derivative of $x(f'g-fg')$ is nonpositive.
  It follows that $f/g$ is nonincreasing on the positive ray,
  including zero by continuity. With $g=I_0$, the series in
  the note gives the differential equation and positivity.
  The formal statement assumes the derivative relations.

These two lemmas alone leave the graph estimates and the identification
of the limiting differential inequality to the written argument. The
standalone project above proves the uniform numerical conclusion.

For version 3 run `python3 -B check_greedy.py` and
`python3 -B check_routing.py`. The [path checker](check_greedy.py)
enumerates 150,500 partial matchings and checks open path tails,
closability and the unrestricted moment recurrence. The
[routing checker](check_routing.py) tests the projection and
internal-edge identities on 10,503 matchings and the sign formula
on 46,232 permutations. The limiting estimates and the
concentration and routing theorems have written proofs only.

For the three earlier lemmas, install [elan](https://github.com/leanprover/elan) and use the
[pinned Lean 4.36.0 toolchain](lean-toolchain) and
[mathlib revision](lakefile.toml). Both commands should exit successfully.

```sh
lake exe cache get
sh check-lean.sh
```

The [script](check-lean.sh) builds the modules, exports the three
theorems and replays them in the Lean kernel.
