# No sixth unitary perfect number up to $10^{100}$

**Vincent Zhu** · Research direction · Research note v2 · 20 December 2026

[Preprint](size100.pdf) · [LaTeX source](size100.tex) · [Lean proof](AstraLive/Solution.lean) · [Replay guide](VERIFICATION.md) · [Main note](README.md)

**Theorem proved in Lean.** A positive integer $n$ satisfies $n\le10^{100}$ and $\sigma^*(n)=2n$ if and only if it is one of

$$
6,\quad60,\quad90,\quad87360,\quad146361946186458562560000.
$$

Thus every other unitary perfect number is strictly greater than $10^{100}$ and has at least 101 decimal digits. The sum $\sigma^*(n)$ includes every positive divisor $d$ with $\gcd(d,n/d)=1$, including $n$ itself. Equivalently, the proper unitary divisors sum to $n$. The classification is unconditional. The existence of a sixth example and the finiteness question in [Erdős problem 1052](https://www.erdosproblems.com/1052) remain open.

The [12 December note](https://github.com/vzhu08/math-results/blob/13e71667f264c22e15a9a81be812d0a550feade2/results/unitary-perfect/SIZE.md) gave the same cutoff with two programs. This revision proves the full statement, including completeness, inside Lean.

## Verification

With the pinned dependencies installed, run `sh check-size.sh` here. See the [verification guide](VERIFICATION.md) for setup, exact declaration names and the expected kernel verdict. No search program has to run for this check.

The proof [derives the component formula](AstraLive/Divisors.lean) for the unitary divisor sum and [reduces the problem](AstraLive/Reduction.lean) to $1\le v_2(n)\le166$. A new certificate uses 459,062 rule applications. Each rule has a proof that a successful check accounts for every completion. When a reduced denominator forces a prime, the [forced split](AstraLive/Demand.lean) covers all its powers up to a checked least common multiple cutoff. A [split on the least component](AstraLive/Minimum.lean) keeps a branch for every larger minimum. The [ratio bound](AstraLive/Greedy.lean) removes one component at a time, using a component with the same prime base if one is present. This prevents counting a base twice. The [paper](size100.pdf) proves the rules and gives the counts by exponent.

The kernel checks the primality witnesses, arithmetic, coverage of each split and [all five examples](AstraLive/Examples.lean). A separate check against an independently specified statement confirmed both divisor conventions and the strict lower bound.

## Earlier searches

The rest of this note describes the original computations. For those checks, use Python 3.9 or later without optimization.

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

[Size.lean](Unitary/Size.lean) proves the interval inequalities for the smallest remaining component and the identities $D=bk$, $S=uk$. The full Lean proof checks its own certificate. It makes no assumption about the correctness of either earlier Python traversal.

## Comparison

We believe the unrestricted classification through $10^{100}$ first reported in our December note is new. We also believe the complete Lean proof of that classification is new. As of 20 December 2026 we found no stronger reported unconditional numerical cutoff for the whole integer. The [dated comparison](../../PRIOR-WORK.md#the-size-bound-for-a-sixth-unitary-perfect-number) explains the search, the restrictions on larger bounds and the limits of this judgment. The proof is independent of the [two-square result](R1.md).

**Contributions.** Vincent Zhu directed the research. AI systems developed the original searches. OpenAI Codex constructed the formal certificate, wrote the Lean proofs and prepared the exposition. Separate AI sessions reviewed the argument and assisted with replay.
