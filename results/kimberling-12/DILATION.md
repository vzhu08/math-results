# A prime dilation test for the separator array

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Prior work](../../PRIOR-WORK.md#prime-dilation) · [The array](README.md) · A separate AI session reviewed the argument under the cited inputs.

AI developed the argument. We give a conditional answer to
[Kimberling 12](https://faculty.evansville.edu/ck6/integer/unsolved.html)
using a general recurrence statement for sets of integers.

Let $S\subseteq\mathbb N$. Form a point $x_0$ by pairing the
two-sided indicator of $S$ (zero at nonpositive indices) with $0$
in the profinite integers $\widehat{\mathbb Z}$. Write $T$ for left
shift paired with addition of one. Let $\mu$ be any weak limit of
$$
 \frac1{H_N}\sum_{n=1}^N\frac{\delta_{T^nx_0}}n,\qquad
 H_N=\sum_{n=1}^N1/n .
$$
It is invariant, and its residue coordinate is Haar distributed.

**Theorem.** If $\mu$ is ergodic, then for each $k\ge1$ there
is a set of primes with positive lower relative logarithmic density
such that for each of these primes $p$ the integers $n$ with
$$
  n+i\in S\quad\Longrightarrow\quad p(n+i)\in S
  \qquad(1\le i\le k)                                      \tag{1}
$$
have positive upper logarithmic density. For primes we normalize the
sum of reciprocal primes by that over all primes up to the same bound.
The residue coordinate in the hypothesis is important.

## Consequence

Use the union $S$ of [the first row](https://oeis.org/A129259)
and [first column](https://oeis.org/A129260), omitting 1 from
both. Call the two parts $A,B$. They alternate, contain every prime
between them and are disjoint from $AB$. Indeed at each stage the
first missing number $a$ exceeds the previous axis entries, and
the second $b$ is below $2a$ by Bertrand's postulate. Newly formed
interior products are at least $2a$, so both choices survive.
The minimum missing number increases without bound.

If the first row had bounded gaps, long enough blocks would contain
both colors by alternation. But (1) excludes every member of the
color opposite to $p$ in that block. Thus **bounded gaps imply that
every joint logarithmic limit above is nonergodic**. We do not know
that an ergodic limit exists. The theorem needs only the support
indicator paired with the residues, without its coloring.

## From dilations to a joining

Write $X$ for the compact space above, $f$ for the indicator at
index zero, and $r$ for the residue coordinate. Pass to a further
subsequence so that, simultaneously for each prime $p$, the
logarithmic joint distributions of
$$
 (T^n x_0,\ (T^{p(n+i)}x_0)_{i\in\mathbb Z})
$$
converge. These laws are invariant for $T$ paired with the shift
on $X^{\mathbb Z}$. Their second marginal on a cylinder test $F$
is
$$
 \int p\,1_{p\mid r(x)} F((T^{pi}x)_i)\,d\mu(x).
$$
Indeed change variables to $m=pn$ and remove the upper tail between
$N$ and $pN$, of negligible normalized weight for each fixed $p$.

Fix a modulus $d$. Average these laws with weights $1/p$ normalized
over the primes $p\equiv1\bmod d$. In any subsequential limit the
second marginal is the **prime progression system** $\nu_d$,
given on continuous product tests by
$$
 \int F\,d\nu_d
 =\lim_{P\to\infty}\mathop{\mathrm{avg}}_{p\le P,\ p\equiv1\bmod d}
   \int F((T^{pi}x)_i)\,d\mu(x),                             \tag{2}
$$
where the average on the right is unweighted over primes. Its existence
is part of [Frantzikinakis and Host, §4.1](https://arxiv.org/pdf/1804.08556#page=12).
Partial summation gives the same limit with reciprocal weights.

Here is the removal of $p1_{p\mid r}$, using the entropy decrement
method of [Tao](https://arxiv.org/abs/1509.05422) and
[Tao and Teräväinen](https://arxiv.org/abs/1708.02610).
It suffices to consider $|F|\le1$ depending on finitely many bits
and residues modulo fixed $q$. Let $P$ run through powers of two.
For $P\le p<2P$ translate the integrand of the error by $T^h$
and average over $1\le h\le P$. The result depends only on
$r\bmod p$ and a block $U_P$ of length $CP$ of the binary process
paired with the residues modulo $q$, for fixed even $C$ large enough,
centered at zero (using half-open intervals). Its absolute value
is at most three, since at most one shift meets the divisibility
condition. It has mean zero if $r\bmod p$ is replaced by an
independent uniform residue.

Let $V_P$ consist of the residues modulo all primes below $P$.
By Pinsker's inequality the squared error in the integral is at
most a constant times the mutual information
$I(U_P;r\bmod p\mid V_P)$, since the new residue is independent
of $V_P$. By conditional independence of the new residues **given
$V_P$** and entropy subadditivity,
$$
 \sum_{P\le p<2P} I(U_P;r\bmod p\mid V_P)
 \le H(U_P\mid V_P)-H(U_P\mid V_{2P}).
$$
By stationarity the latter conditional entropy is at least
$H(U_{2P}\mid V_{2P})/2$ since a shift just permutes residue
values. Dividing by $P$ and telescoping gives summability of the
squared errors with weight $1/p$. Cauchy–Schwarz and divergence of
the reciprocal sum in the progression give the required removal.

## A uniform lower bound for shifted primes

For any measurable $E$ of positive measure set
$$
 R(h)=\mu\left(\bigcap_{i=0}^k T^{-ih} E\right).
$$
There is a constant $c>0$ independent of $Q$ such that for each
fixed integer $Q\ge1$ one can take a multiple $d$ of $Q$ with
$$
 \liminf_{P\to\infty}
 \mathop{\mathrm{avg}}_{p\le P,\ p\equiv1\bmod d} R(p-1)\ge c.   \tag{3}
$$
For clarity we derive this variant, including prime powers in $Q$.
Let $W$ be the product of primes below $w$, with $w$ large compared
to $Q$. By [Frantzikinakis, Host and Kra, Corollary 4.2](https://arxiv.org/pdf/1009.1484#page=11)
the lower average of $R(WQm)$ over positive integers $m$ is at
least $2c>0$ independently of $W,Q$. Thus the lower average of
$1_{Q\mid n}R(Wn)$ is at least $2c/Q$.

[Proposition 3.6 of the same paper](https://arxiv.org/pdf/1009.1484#page=10)
allows insertion of the weight
$\varphi(W)\Lambda'(Wn+1)/W$, with $\Lambda'(p)=\log p$ on primes
and zero elsewhere. The limsup error tends to zero with $w$ for
fixed $Q$. To include the filter, use an additional cyclic rotation
of order $Q\operatorname{rad}(Q)$, where the radical is the product
of distinct prime divisors. Require the cyclic coordinate to be zero
initially and after $Wn$ steps, multiplying the integral by the order.
This is exactly $Q\mid n$. All exponents have the form $i(t-1)$
at $t=Wn+1$. Take $w$ large enough for error below $c/Q$.
Restricting to $n=Qm$ and multiplying by $Q$ now gives the claim for
$d=WQ$, since $\varphi(d)/d=\varphi(W)/W$. Use the prime number
theorem in this fixed progression and partial summation to remove
$\log p$.

## Aligning the supports

Assume $\mu$ ergodic. Let $\mathcal Z$ be its infinite-step nilfactor,
which has zero entropy and contains the rational eigenfunctions.
Put $s=\mathbb E(f\mid\mathcal Z)$. Choose $I\subseteq\{1,\ldots,k\}$
so that the event
$$
 C=\{x:\{i:1\le i\le k,\ s(T^ix)>0\}=I\}
$$
has positive measure. Almost surely on $C$, all the actual ones
in the block occur in $I$. If $I$ is empty this proves the theorem.
Let $G(y)=\prod_{i\in I} f(y_i)$ for the progression coordinate $y$.

Write $g(r)=\mathbb E(1_C\mid r)$. In any limiting joining $\lambda_d$
constructed above,
$$
 \int 1_C(x)G(y)\,d\lambda_d=\int g(r(x))G(y)\,d\lambda_d .    \tag{4}
$$
Indeed project the first system to $\mathcal Z$. By
[Frantzikinakis and Host, Theorem 4.5 and Proposition 5.1(i)](https://arxiv.org/pdf/1804.08556#page=14),
the second system has no irrational eigenvalues, its components
have the required nilsystem times Bernoulli form, and the part of
$G$ orthogonal to its rational factor pairs to zero with every
function of the first factor. Each remaining rational eigenfunction
projects under the joining to an eigenfunction of the same eigenvalue
or to zero. By ergodicity each rational eigenspace in $X$ is spanned
by the corresponding residue character. This proves (4).

Choose $\eta>0$ such that the subset
$$
 E=C\cap\{g(r)\ge\eta\}\cap\bigcap_{i\in I}\{s(T^ix)\ge\eta\}
$$
has positive measure, possible since $g(r)>0$ almost surely on $C$.
Take $c$ from (3) for this $E$. For every modulus $d$ supplied by
(3), the integral
$$
 \int g(r(y_0))G(y)\,d\nu_d
$$
is at least $c\eta^{1+|I|}$. To see this, in (2) replace each
$f(T^{pi}x)$ by $s(T^{pi}x)$. This is allowed by
[Frantzikinakis and Host, Theorem 4.3, equation (20)](https://arxiv.org/pdf/1708.00677#page=21).
The restriction $p\equiv1\bmod d$ can be inserted by summing over
$r(x)=a,\ r(T^px)=a+1$ modulo $d$. Multiplying the function at
index one by a residue indicator preserves orthogonality to
$\mathcal Z$ in the telescoping difference. Bounded measurable
coordinate functions in (2) follow by $L^1$ approximation, since
every single coordinate has marginal $\mu$. On the recurrence
event in $R(p-1)$ all factors are at least $\eta$, as
$T^{pi}=T^i T^{(p-1)i}$. This proves the bound.

Finally choose $Q$ so that $g$ is approximated in $L^1$ by a function
of the residue modulo $Q$ with error below $c\eta^{1+|I|}/4$.
Choose $d$ from (3) for this $Q$. In the joining the two residues
$r(x),r(y_0)$ agree modulo $Q$, since $p\equiv1\bmod Q$.
Thus replacing $g(r(y_0))$ by $g(r(x))$ costs at most twice that
error. By (4) the event $C$ and $G=1$ has probability bounded away
from zero in every such limit. It implies the clopen event (1).
The averaged frequencies of (1) therefore have positive liminf.
Each frequency is at most one, so a positive lower relative
logarithmic density of primes gives positive frequencies, first
within this progression and hence among all primes. This proves the
theorem.

The proof is written and uses the cited theorems. There is no Lean
verification. The missing step for the array is control of invariant
components, including their coupling to integer residues.
