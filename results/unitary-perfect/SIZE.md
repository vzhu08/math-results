# No sixth unitary perfect number up to $10^{100}$

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

**Computer-assisted theorem.** If $n$ is a positive integer, $\sigma^*(n)=2n$ and $n\le10^{100}$, then $n$ is one of

$$
6,\quad60,\quad90,\quad87360,\quad146361946186458562560000.
$$

Thus any sixth example has at least 101 decimal digits. This is a size bound on $n$ itself. It neither proves finiteness in [Erdős problem 1052](https://www.erdosproblems.com/1052) nor excludes larger examples with any given small 2-adic valuation.

## Verification

Run the following from this directory with Python 3.9 or later, without optimization.

~~~sh
python3 size.py
python3 replay.py
~~~

The first traversal visited 483,878 states, and the second visited 520,481. Both returned exactly the five numbers displayed above.

Both programs use integer arithmetic and the standard library. The files [primes.txt](primes.txt) and [factors.txt](factors.txt) supply certificates and search hints. Relevant entries are checked before use. No network, factorization package or previous classification is needed for replay. The programs implement the same mathematical search with different arithmetic checks. The second also omits one pruning rule. They share input files and the basic strategy, so agreement cannot rule out shared errors in the argument.

## A branching rule in two directions

Call a full prime power dividing $n$ a component. Write $N=10^{100}$. By the independent choice of each component in a unitary divisor,

$$
\prod_{c\mid\mid n\ {\rm component}}(c+1)=2n.
$$

An odd solution has at most one component by the valuation at 2 and is then impossible. For $2^a\parallel n$, the integer $2^a+1$ divides $n/2^a$, so $2^a(2^a+1)\le N$. This gives exactly the initial exponents $1\le a\le166$ to check.

At a search node, let $M$ be the product of assigned components, starting with $2^a$. The ratio required of the remaining components, in lowest terms, is

$$
\frac{u}{b}=\frac{2M}{\prod_{c\ {\rm assigned}}(c+1)}.
$$

Write $D$ for the product of the remaining components and $S$ for the product of their successors $c+1$. Then $uD=bS$. In particular $D=bk$ and $S=uk$ for a positive integer $k$, with $k\le N/(Mb)$. Since $D$ is coprime to $M$, so are $b$ and $k$. A nonempty remainder requires $u>b$, with $b$ odd and $u=2^r H$ for $H$ odd and $r\ge1$. At most $r$ components remain. The ratio $u/b$ is strictly less than 2 since $M$ includes $2^a$, so $b=1$ cannot occur with $u>b$. Equality $u=b$ terminates the search with $n=M$.

For each prospective component $c=p^e$ of the remainder we require

1. $p\nmid M$ and $p^{e+1}\nmid b$, because $p^e$ must supply the whole $p$-part of $b$.
2. The odd part of $M$ is coprime to $(c+1)/\gcd(c+1,H)$. Indeed $c+1\mid uk$ and $k$ is coprime to $M$.
3. $c\ge b/(u-b)$, because $1+1/c\le u/b$.

The implementation maintains a lower bound on every remaining component, increased by condition 3 or by a split. Each node uses one of the following rules.

**Demand split.** Choose a prime $q\mid b$ and put $v=q^{v_q(b)}$. Some remaining component must be $c=vq^j$, $j\ge0$. Enumerate all such powers satisfying the lower bound and $Mc(b/v)\le N$. This last inequality follows from $c(b/v)\mid D$. In this split the other components need not exceed $c$.

**Minimum split.** Enumerate a first segment of possible values of the least remaining component in increasing order, skipping only impossible values. In each child selecting $c$ as the least, all other components are at least $c+2$. One further child keeps all components unassigned and raises their common lower bound past the last tested value. Alternatively a complete enumeration needs only go up to $ru/(u-b)$, since for the least $c$,

$$
\frac b u =\prod_{x\ {\rm remaining}}\left(1-\frac1{x+1}\right)
\ge1-\frac r{c+1}.
$$

Each selected component updates $M$ to $Mc$ and replaces $u/b$ by the reduction of $uc/(b(c+1))$. Each split exhausts all possibilities. The choice between them is a speed heuristic. In particular no prime has to be guessed on an unresolved cofactor.

## Pruning

The test for insufficient remaining ratio orders all currently eligible prime powers from smallest to largest. For the estimate only, use the first eligible power of each distinct prime base. For any $j$ actual remaining components the $j$ smallest such values are coordinatewise no larger than those actual components after sorting, up to the table limit. Above the limit the first program admits every integer in increasing order, and the second allows repetitions of the first integer beyond the table or of the lower bound, whichever is larger. This preserves the coordinatewise inequality. The estimate for possible minima keeps alternate powers of an already counted base in the candidate list.

Stop before exceeding $r$ slots or product $N/M$. If even this optimistic product of ratios fails to reach $u/b$, no completion exists. In a minimum split, stopping the estimate early once $u/b$ is reached only shortens the first segment to test. The additional child still covers all larger minima.

The first program also charges some of the budget $k\le N/(Mb)$ in advance. For each small prime $p\mid b$ it finds the least exponent $e\ge v_p(b)$ meeting the lower bound and condition 2. Then $p^{e-v_p(b)}\mid k$. These charges are coprime for distinct $p$ and may be multiplied. The second program omits this test.

## Certificates and checks

The prime tables start with a sieve or trial division through 250000. In each subsequent certificate line, $p,g$ are followed by the distinct prime factors of $p-1$. Division checks completeness against the primes already verified. The programs check $g^{p-1}=1\bmod p$ and $g^{(p-1)/q}\ne1\bmod p$ for every listed $q$. The order of $g$ is therefore $p-1$, forcing primality since otherwise $\varphi(p)<p-1$. Factor hints contain an integer and a single certified prime divisor. The first program validates every line. The second checks each divisor at the point of use. Factoring software helped find the witnesses.

[Size.lean](Unitary/Size.lean) formalizes the interval inequalities for the smallest remaining component and the identities $D=bk$, $S=uk$. The program and its traversal are outside the Lean proof.

**Context.** [Maciejewski's small-exponent search](https://certxiv.org/abs/certxiv:2611.00005) works at fixed $a$ without a bound on $n$. [Epiqplayz's computational ledger](https://github.com/Epiqplayz/erdos-1052-unitary-perfect-obstructions/blob/main/docs/CLAIM_LEDGER.md) records a bound on the maximum component. Those are different search regions. The result here is independent of the R1 exclusion. Priority for this numerical range has not been established.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
