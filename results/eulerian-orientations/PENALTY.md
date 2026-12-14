# Counting marked circuits with a length penalty

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

**Version 2 · Written argument.** Part of [the proposed proof](CONJECTURE-A.md)
for [Eulerian orientations](README.md).

Fix an even degree $d=2r\ge4$ and put $q=d-1$. Retain the circuit,
packing and nonbacktracking walk conventions of
[the unpenalized proof](README.md). Each local pairing is uniform
and independent. For any $d$-regular pseudograph $G$ of order $n$ set

$$
F_G(x)=\mathbb E\prod_{\text{circuits }C}(1+x^{|C|}).
$$

**Theorem.** Uniformly over such graphs, for sufficiently large $R$
and $n\ge R^{25/16}$,

$$
F_G(e^{-R/n})\ \ge\
(1-o_R(1))\,e^{-\gamma/2}
\sqrt{\frac{n}{2R\log_q n}}, \tag{1}
$$

where $\gamma$ is Euler's constant and the error tends to zero
as $R\to\infty$. The point is to keep the constant even though
the graph reductions may pass through many scales.

## A weighted interval estimate

Use $L_n=\lfloor n^{1/10}\rfloor$, $M_n=\lceil(\log n)^2\rceil$ and
$P_n(G)$ from the unpenalized proof with weight $q^{-|C|}$ per
simple cycle. Write $\ell_{\le B}$ for the sum of these individual
weights through length $B$. Suppose
$2\log_q n\le A<B\le n^{19/50}$ are integers and
$\ell_{\le B}\le\log^6 n$. For any forbidden set of at most $M_n L_n$
vertices, consider packings avoiding it, of at most $K$ cycles
of lengths in $[A,B]$, with $K\ge(\log n)^2/2$. With cycle weights
$q^{-i} e^{-\tau i}$ at length $i$ and any $\tau\ge0$, the logarithm
of their total weight is at least

$$
\tfrac12\sum_{i=A}^B\frac{e^{-\tau i}}i
-O_d(1/A+n^{-1/12}). \tag{2}
$$

Here are the details of the changes to the
[interval argument](README.md#a-supply-of-additional-cycles).

* Delete the forbidden set and successively remove vertices of
  incident simple-cycle weight above $\delta=n^{-1/2}$ using
  **all** lengths through $B$ without the penalty. The number
  $k$ deleted is $O(n^{1/2}\log^6 n)$. The remaining graph has
  average degree at least $d-dk/(n-k)$.
* By [Srimani, Verstraete and Yang, Proposition 3.1](https://arxiv.org/pdf/2611.29726v1#page=13)
  the nonbacktracking matrix has a real eigenvalue at least
  $q-O_d(k/n)$, all eigenvalues have modulus at most $q$, and at
  most $2n$ are nonreal, of modulus at most $\sqrt q$. On multiplying
  the length-$i$ trace by $e^{-\tau i}/(2i q^i)$ the negative real
  terms still have nonnegative sum on even-odd pairs. Restriction to
  whole pairs costs at most $O(1/A)$ in the main sum. The nonreal
  terms cost $O_d(n q^{-A/2}/A)=O_d(1/A)$ and the loss from the
  principal eigenvalue is $O_d(kB/n)$.
* The unpenalized walk sum $W$ through $B$ has nonsimple part
  $O_d(\delta B W)$, by extracting a simple cycle at a repeated
  vertex and summing the weights of possible tails, exactly as in
  the linked proof. Thus $W=O_d(\log^6 n)$, using only
  $\ell_{\le B}$. Removing nonsimple terms costs
  $O_d(n^{-3/25}\log^6 n)$ even before applying the penalty.
* Select cycles up to the main sum in (2) or exhaustion, with
  overshoot at most $\delta$. Their total penalized weight $s$
  is $O(\log n)$. In $e^s$ the relative loss from lists with
  intersecting entries is at most $s B\delta/2$ and from lists
  longer than $K$ at most $2^{-K} e^s$. The remaining lists
  count packings. All errors fit (2).

## Scale choices

Take $R$ large and set

$$
a_n=R(1+n^{-1/10}),\qquad
Q_n(G)=F_G(e^{-a_n/n}),\qquad
N=R^{25/16}.
$$

From each $n>N$ descend to $t=\lfloor n^{4/5}\rfloor$.
Stop at the first $n\le N$. Terminal orders are between
$R^{5/4}/2$ and $N$, including when the initial order equals $N$.
Throughout the descent we seek a lower bound for

$$
D_n(G)=\frac{Q_n(G)}{P_n(G)}\sqrt{\frac{R L_n}{n}}.
$$

At each order the argument below specifies a cutoff $B$ with
$a_n B/n\le\log\log n$. If $\ell_{\le B}>\log^6 n$, Jensen gives

$$
\log Q_n(G)
\ge\mathbb E\sum_C \log(1+e^{-a_n |C|/n})
\ge\ell_{\le B}\log(1+1/\log n).
$$

Indeed each simple cycle occurs as a circuit with probability
$q^{-|C|}$. Also $\log P_n=O_d(\log^3 n)$ since the sum of
individual simple-cycle weights is at most the expected number
of circuits, at most $dn/2$, and there are at most $M_n$ marks.
Hence $D_n\ge1$ in this case for large $R$.

## Terminal estimate

At a terminal order set

$$
A=L_n+1,\qquad B=\left\lfloor\frac{n}{a_n}\log\log n\right\rfloor .
$$

Here $a_n=O(n^{4/5})$, $R\ge n^{16/25}$, so $B\le n^{19/50}$
for large $R$, and $B/L_n\to\infty$. In the small-mass case
extend each packing counted in $P_n$ by packings disjoint from its
vertices, using (2) with $K=M_n$ and $\tau=a_n/n$. The combined
packing determines its two parts by length. Each is a possible
marked subset of the full random pairing with its prescribed
product weight, including the penalty. The penalty on the old
packing costs at most $a_n M_n L_n/n=o(1)$ in the logarithm.
For the new packing,

$$
\sum_{i=A}^B\frac{e^{-a_n i/n}}i
=\log\frac{n}{a_n L_n}-\gamma+o(1).
$$

In fact the infinite series starts at one and equals
$-\log(1-e^{-a_n/n})$. The first $L_n$ terms sum to
$\log L_n+\gamma+o(1)$ since $a_n L_n/n=o(1)$. The omitted tail
is $o(1)$ by integral comparison. We obtain, uniformly at terminal
orders,

$$
D_n(G)\ge e^{-\gamma/2}(1-o_R(1)). \tag{3}
$$

## Descent with a penalty

For $n>N$ choose a uniform $t$-set $T$ independently of all pairings.
Expose the pairings outside $T$. Let $Y$ count the completed
circuits missing $T$, and let $G_T$ be the $d$-regular pseudograph
on $T$ obtained by turning each remaining chain between free ports
into an edge.

The required comparison of penalized counts is

$$
Q_n(G)\ \ge\ \mathbb E[2^Y Q_t(G_T)]. \tag{4}
$$

Fix the *full* pairing and any subset of its circuits to be marked.
Write $k_v\le r$ for the number of visits of the marks at $v$,
$k=\sum_v k_v$. In (4) the left-hand weight of these marks is
$e^{-a_n k/n}$. On the right, marks missing $T$ cost nothing and
the other marked circuits project bijectively onto marked circuits
of the induced pairing on $G_T$, with one edge per visit to $T$.
Thus their weight is $e^{-(a_t/t)\sum_{v\in T}k_v}$. Its average
over $T$ is at most

$$
\left(\frac1n\sum_v e^{-a_t k_v/t}\right)^t
\le \exp\left[-\frac kn a_t\left(1-\frac{r a_t}{2t}\right)\right].
$$

The first inequality is the elementary symmetric mean bound. For
example, averaging two entries with their sum fixed increases their
product and cannot decrease the elementary symmetric function.
Repeatedly averaging the largest and smallest entries converges to
the constant vector by decrease of the variance. For the second use
$e^{-u}\le1-u+u^2/2$ for $u\ge0$ and $k_v^2\le r k_v$.

Now $a_t-a_n\ge R t^{-1/10}/2$ for large $n$, while
$r a_t^2/(2t)=O_d(R^2/t)=O_d(R t^{-1/5})$ since
$t\ge R^{5/4}/2$. Thus the last exponential is at most the weight
on the left. Sum over marks and average over full pairings, whose
unexposed part is uniform, to get (4). The slight change in $a_n$
is essential to the direction of this comparison.

Take
$A=L_n+1$, $B=\lfloor(1-n^{-1/50})n L_t/t\rfloor$.
Here $B\sim n^{7/25}$ and $a_n B/n=O(n^{-2/25})$ since
$R<n^{16/25}$. For $\ell_{\le B}\le\log^6 n$, use (2) with
$\tau=0$, $K=M_t$. We get

$$
\mathbb E[2^Y P_t(G_T)]\ge
P_n(G)\sqrt{\frac{n L_t}{t L_n}}\exp(-O_d(n^{-1/50})). \tag{5}
$$

For completeness, extend each old packing as at the terminal stage.
With probability at least $1-M_n L_n t/n$ the old packing misses $T$.
For each new cycle the number of retained vertices has mean at most
$(1-n^{-1/50})L_t$ and variance at most $L_t$ by sampling without
replacement. The chance that any new cycle has more than $L_t$
retained vertices is at most $M_t n^{1/25}/L_t$ by Chebyshev.
Both losses together are $O(n^{-1/50})$. On the good event the
projected marks are vertex-disjoint simple cycles, at most $M_t$
in number. All other marks are completed, contributing through
$2^Y$. As in the [packing transfer](README.md#smoothing-with-a-packing-carried-forward),
after completing the pairings the left side counts such marked
subsets in expectation. Their lifts are unique, and membership of
the old or new packing is determined by original length. Independence
of $T$ and the full pairing therefore gives the stated multiplier
from (2), since $\sum_{i=A}^B1/i=\log(n L_t/(t L_n))+O(n^{-1/50})$.

## Conclusion

For each order put $d_n=\min(1,\min_G D_n(G))$. The large-mass
case already gives $D_n\ge1$. Otherwise (4) and (5) give
$d_n\ge d_t\exp(-C_d n^{-1/50})$. The sum of the errors is
$o_R(1)$ uniformly over initial orders, by summing backwards from
the terminal scale using $t\le n/2$. Hence (3) propagates to
all orders $n\ge N$.

At the initial order we may assume $\ell_{\le L_n}\le\log^6 n$,
since otherwise the direct Jensen estimate through $L_n$ already
exceeds (1). Apply (2) to $P_n$ with no forbidden set,
$A=\lceil2\log_q n\rceil$, $B=L_n$, $K=M_n$ and $\tau=0$.
It gives $P_n\ge(1-o_R(1))\sqrt{L_n/(2\log_q n)}$. Insert this
in the bound for $D_n$ and use $F_G(e^{-R/n})\ge Q_n(G)$.
This proves (1).
