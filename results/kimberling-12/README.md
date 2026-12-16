# Prime separator gaps and prime multiplication

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#prime-separator-array) · [Study index](../../VERIFY.md#december-15-studies) · [Prime dilation](DILATION.md) · [Spectral and prediction tests](SPECTRUM.md)

For [Kimberling’s Problem 12](https://faculty.evansville.edu/ck6/integer/unsolved.html), start both axes at 1. At each stage append to the first row and first column, in that order, the two smallest positive integers missing from the current square product table. Are the gaps along the first row bounded? We give a density bound and a [conditional law for simultaneous products](LAW.md). The gap question remains open in this work.

Remove 1 from both axes and call the first row $A$ and first column $B$.
They alternate starting at 2. The positive integers above 1 split disjointly
into $A,B,AB$. Indeed both new entries are missing from the previous
square. By induction the first missing entry exceeds all previous axis
entries. A prime strictly between it and its double exists by Bertrand's
postulate and is missing too. Thus the second entry is below twice the
first. No new product of two entries
above 1 could account for the second. Later products are larger. All missing
entries are eventually covered since the minimum missing number increases.
In particular $2,4\in A$ and $3\in B$.

**Bound.** The common upper logarithmic density $\delta$ of either axis
is at most $13/42$. This permits positive lower density and bounded gaps.

Use a subsequence attaining the upper limit for $A$ of
$(\log X)^{-1}\sum_{n\le X}1_A(n)/n$. Alternation gives the same averages
for $B$ up to $o(1)$ by partial summation. Take a diagonal further subsequence
giving limits $\mu$ for finite Boolean combinations of all fixed dilates
of both color events and divisibility events. Write $S=A\cup B$,
$Z=\mathbb N\setminus S$.

For any such indicator $F$, changing variables gives
$\mu(F(pn))=p\mu(1_{p\mid n}F(n))$. The functions
$(p1_{p\mid n}-1)/\sqrt{p-1}$ are orthonormal as primes vary,
by the logarithmic densities of multiples. Hence
$$
 \sum_p\frac{|\mu(F(pn))-\mu(F(n))|^2}{p-1}\le\mu(|F|^2).
$$
Some prime color $a$ has divergent reciprocal sum, encoding $A,B$ as
$+1,-1$ modulo 3. Given $T,\epsilon$, select $T$ distinct primes of
this color such that for every subproduct $d$ both color probabilities
at $dn$ differ from $\delta$ by at most $\epsilon$. At each step apply
the inequality to both colors at each earlier subproduct with tolerance
$\epsilon/T$. The excluded primes have finite reciprocal sum.

Assume $\delta>1/4$ and $2(\delta-\epsilon)>1-2\delta+2\epsilon$.
Disjoint nonempty subproducts $u,v$ and their product cannot all have
one color $c$. Otherwise the disjoint events that $n$ has color $-c$
and that $un$ has color $-c$ both force $uvn\in Z$, exceeding its measure.
It follows that any nonempty subproduct of length $j$ has color $aj$
modulo 3, using zero for $Z$. Induct on length. For multiples of 3 split
off one prime to force a mixed product. Otherwise no split into opposite
colors exists by induction and unique factorization. For $j>1$ split off
one prime if $j=2\bmod 3$ and two if $j=1\bmod 3$. The two factors have
the same color, so their product must have the other one.

Let $P_t$ be the first $t$ selected primes multiplied together, $P_0=1$.
For fixed $n$ consider three rows $2^iP_t n$ for $i=0,1,2$ and $0\le t\le T$.
In each row a nonzero color $c$ at time $t$ forces zero at all later
times congruent to $t-ac$ modulo 3 by the subproduct law. Track the set
of these forbidden residues. Drop columns where any row adds a residue.
At most nine are dropped, leaving at most ten runs. In each run any
three consecutive columns have at most two nonzero entries per row.
A row with no forbidden residue has no nonzero entries there. A row
attaining two has exactly one forbidden residue $r_i$ and each nonzero
color must be $a(t-r_i)$ to avoid adding another.

All three rows cannot attain two at once. Their $B$ entries would occur
at residues $r_i-a$. Since 2 and 4 have color $A$, a $B$ forces zeros
in all rows above it in exponent. Thus $r_1=r_2=r_0-a$ and $r_2=r_1-a$,
impossible. Grouping each run into triples yields, uniformly in $n$,
$$
 G(n)=2/3-\frac1{T+1}\sum_{t=0}^T1_S(P_tn)\ge-O(1/T),\qquad
 G(n)+G(2n)+G(4n)\ge 1/3-O(1/T).
$$
By change of variables $\mu(G(dn))\le d\mu(G)+O(d/T)$ for $d=2,4$.
Consequently $7(2/3-2\delta+O(\epsilon))\ge1/3-O(1/T)$, giving the bound.

**Where sampling fails.** For any $k$ choose $2k-1$ primes as above,
even without the threshold assumption. Their product either has a color
or is a mixed product with at least one colored factor of length at least
$k$. Thus some subproduct $d$ of length at least $k$ has
$\mu(1_S(dn))$ arbitrarily close to $2\delta$ but
$\mu(1_C(n)1_S(dn))=0$ for the color $C$ opposite to $d$.
At positive density this rules out uniform independence even for very
long subproducts. A way forward would need control over exceptions,
or genuinely additive information from alternation on short intervals.
