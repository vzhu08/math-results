# Separation by a small grammar

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#sparse-separation) · [Study index](../../VERIFY.md#december-15-studies)

[Shallit 2](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=19)
counts productions in Chomsky normal form. [Prior work](../../PRIOR-WORK.md#sparse-separation)
includes an upper bound for small Hamming distance. Here is a variant
that also permits large Hamming distance, followed by a reason to stop
one attempt at the general bound. Neither closes the worst-case gap.

## Sparse multiples

For distinct binary strings of length $n$ let
$A=\sum_{i=0}^{n-1}(w_i-x_i)z^i$. If a nonzero multiple of $A$ in
$\mathbb Z[z]$ has $h$ nonzero coefficients and degree at most $n^C$
for a fixed $C$, then the separation cost is
$O_C(\log(h+1)+\log\log(n+2))$. In particular $h\le2r$ works for
$r$ maximal nonzero constant runs of the letterwise difference,
by multiplying by $1-z$. This also works with the XOR polynomial over
$\mathbb F_2$ and a nonzero multiple subject to the same degree and sparsity bounds.

To see this, isolate one exponent of the multiple from all the others
modulo some $q=O_C(1+h\log(n+2))$. The positive product of the absolute
differences is at most $n^{C(h-1)}$. Pick $q$ that does not divide
this product. Indeed $\operatorname{lcm}(1,\ldots,j)\ge2^j/(j+1)$,
as it is divisible by every binomial coefficient of order $j$ by
the factorial valuation formula. Reduction modulo $z^q-1$ now leaves
the multiple nonzero, hence leaves $A$ nonzero. On some residue class
the two counts of ones differ. By the same argument they differ
modulo a positive $p=O(\log(n+2))$. In characteristic two take $p=2$.

Skip a fixed initial offset shorter than $q$. Read complete blocks of
length $q$ as zero-first or one-first, with respective symbols $Z,U$.
The trailing fragment has fixed length and needs at most two cases,
with the target adjusted according to its first bit if present.
A complete block string has the form $Z^*(UZ^*)^k$ where $k$ counts
the ones sampled. Build a prescribed residue of $k$ modulo $p$ by
binary doubling to that residue followed by arbitrarily many groups of
$p$ units. Doubling also constructs the fixed wildcard lengths and
costs $O(\log(q+1)+\log(p+1))$ productions in total. Use nonempty
closures via $S\to SS$ and the base alternatives. For each optional
component omit it in a separate alternative at a bounded-arity join.
Build each unit from $U$ or $UZ^+$, so the doubled powers need no
empty productions. Inline the bounded number of unit alternatives
and split long concatenations into binary nodes. Neither test word
is empty.

## Failure of a deterministic prefix approach

Suppose a scanner skips $d<b$ letters, then reads aligned $b$-letter
blocks with finite deterministic states and nonnegative integer
transition weights. At a chosen boundary $i$ it may test the state
and a forward window, and requires $n=i+$ accumulated weight $+c$
for a nonnegative cost $c$ from this test. Such tests arise from
grammars that emit a block on the left and wildcard padding on the
right. Permit either reading direction and arbitrary unions of tests.

For all large $s$ let $H=\operatorname{lcm}(1,\ldots,s)$, $T=H^2$,
$R=0^T1^T0^T$, $L=3T$, $K=2^{100s}$ and
$J=K+\lfloor K/(4sL)\rfloor$. Consider
$$
R^{K+T}0^T R^{J+2T},\qquad R^{K+2T}0^T R^{J+T}.
$$
The unique run of $3T$ zeros moves. With width and number of states
at most $s$ and weights, window and $c$ at most $W=2^s$, every such
test agrees. Here $\log_2 n=\Theta(s)$ since $H\le2^{4s}$ by iterating
$H(2j)\mid H(j)\binom{2j}{j}$ at powers of two, with $H(j)$ the
corresponding lcm. The divisibility follows prime by prime.

In either direction put $N=K$ or $J$ according to which end came
first. The offset makes a repeating block $B=0^{T-d}1^T0^{T+d}$,
of length $L$ divisible by $b$. After $N$ copies the central pieces
are $B^T0^T B^{2T}$ and $B^{2T}0^T B^T$ in some order. The scanner
enters a cycle under $B$ with period $q\le s$ and total weight $v$.
After $N$ copies the weight differs from $Nv/q$ by at most $2sLW$.
At a boundary from $NL-W$ through $(N+3T)L+T+d$, the stopping rule
would thus put $n$ within $2^{30s}$ of $NL+Nv/q$ for large $s$, since
$T\le2^{8s}$ and an extra letter costs at most $W$. But
$n=(K+J+3T)L+T$ differs from $2NL$ by an absolute amount between
$K/(8s)$ and $K/(2s)$. The mesh $N/q$ is at least $K/s$.

Before this interval the windows agree. After it the states and
weights agree. Indeed $T$ is divisible by every cycle length up to
$s$, so $T$ and $2T$ copies of $B$ give the same state. At either
insertion that state is already on a zero-block cycle due to the
trailing zeros in $B$. The extra $T/b$ zero blocks complete whole
cycles since $T/b$ is a multiple of $H$. Their costs agree, and the
ordinary block trajectory is unchanged. This excludes the scanner
for $O(\log n/\log\log n)$ states and width with costs at most
exponential in that bound. A general grammar can split the word in
other ways, so this observation gives no such lower bound for it.
