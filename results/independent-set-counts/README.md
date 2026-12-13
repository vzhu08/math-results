# Independent-set counts of caterpillars have density zero

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Lean.** All six statements use actual independent vertex sets. The density conclusion is restricted to caterpillars.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [Finite checks](check.py) · [Many distinct counts with at most four leaves per spine vertex](LOWER.md)

Codex developed the argument, checker and formalization. Fresh Astra sessions
reviewed the argument, drafted the chord estimate and checked the source scope.

## Statement and source

Let $A(N)$ count the distinct positive integers at most $N$ that equal the number
of independent vertex sets of a caterpillar. Count the empty set, allow any
nonnegative numbers of leaves along a path, and include the empty graph so that
1 also occurs. For all integers $k\ge 0$ and $N\ge 2^{19001k}$,

$$
2^k A(N)\le 4002N.
$$

Taking $k=\lfloor(\log_2 N)/19001\rfloor$ gives
$A(N)\le 8004N^{1-1/19001}$. In particular the upper natural density is zero.
This rules out coverage close to half in initial intervals or in intervals of
length at least a fixed positive fraction of their upper endpoint.

A [complementary lower bound](LOWER.md) gives
$A(N)\ge(N/129)^{13/20}$, even for nonempty spines with at most
four leaves per spine vertex when $N\ge129$. In particular, the
lower growth exponent for all trees is at least $0.65$.

The density prediction appears in [Chan, Heilman and Panova, *Independent Sets and
Continued Fractions*, arXiv:2604.19094v1, §6.6, p. 14](https://arxiv.org/pdf/2604.19094v1#page=14).
The authors predict near-half coverage based on numerical evidence. They do
not specify a limit over translated intervals. This argument leaves open what
happens in short intervals far from the origin. It also leaves open their
Conjecture 1.4 for all trees and [Linek's problem as discussed by Han et al.,
arXiv:2311.15334v1, §3.1](https://arxiv.org/pdf/2311.15334v1#page=8)
(catalogue ID `arxiv-2311.15334`).

## Recording the powers of two

Encode a caterpillar by the word of leaf counts along its spine. A word with
$n=\sum_i(1+a_i)$ vertices has at most $2^n$ independent sets. Keep the pair
$(T,E)$ of the total count and the count excluding the current end of the
spine. Start at $(1,1)$. A letter $a$ acts by

$$
M_a(T,E)=(2^aT+E,2^aT).
$$

Indeed, omitting the new spine vertex allows any subset of its leaves, while
including it excludes all those leaves and its predecessor. Thus
$0<E\le T\le 2E$ throughout. This uses the usual rooted counts in §3 of
Chan, Heilman and Panova.

Read the word greedily in blocks $000$, $0a$, $00a$, or $a$ with $a\ge1$,
then a tail of zero, one or two zeros. Call a block of the last type a
*singleton*, and let $b$ be the number of singletons. Then

$$
2^{\lfloor b/2\rfloor}\mid \gcd(T,E).
$$

In fact a singleton makes $E$ even. Each intervening block keeps it even,
since $000$ sends the pair to $(3T+2E,2T+E)$ and the others end in a
positive digit. The next singleton makes both coordinates even. Divide out
a factor of two and repeat with the remaining blocks, using linearity. Any
tail preserves the common divisor. It would be wrong to count a fresh
factor for every singleton. For instance the word $(1,1,1)$ gives $(22,16)$.

## Counting the words with few singletons

Put $L=13T+9E$, $w=1001/1000$ and $z=1/512$. Assign a word weight
$w^n z^b/L$. For a prefix ending at a block boundary the sum of weights
after one more full block is at most $999/1000$ times its weight.

To see this, write $x=E/T$, $H=13+9x$. The sum of the ratios is bounded by

$$
\begin{aligned}
&\frac{w^3 H}{13(3+2x)+9(2+x)}\\
&+\sum_{a=1}^4\left(
\frac{w^{a+2}H}{22\cdot 2^a(1+x)+13}
+\frac{w^{a+3}H}{22\cdot 2^a(2+x)+13(1+x)}
\right)\\
&+\frac{H}{22}\frac{(w/2)^5}{1-w/2}
\left(\frac{w^2}{1+x}+\frac{w^3}{2+x}\right)
+\frac{zw^2}{2-w}.
\end{aligned}
$$

The first two lines use the block maps directly. For $a\ge5$ drop the
positive addends in the denominators of the two fractions before summing.
The singleton ratio is at most $zw(w/2)^a$ since $H\le22$.

The useful coordinate is $y=E/L\in[1/35,1/22]$. Each nonconstant summand
is a positive multiple of the reciprocal of a positive affine function of $y$,
since $T/L=(1-9y)/13$. Hence the sum is convex in $y$ and bounded by its
endpoint maximum. The two endpoint values are less than $0.997450$ and
$0.997585$, respectively, by exact rational substitution.

Sum the geometric bound in the number of blocks, starting with weight $1/22$.
Adding the three possible tails costs a factor of at most $1+w+w^2<4$ since
$L$ is nondecreasing. Thus the total weight of any finite set of words is at most
$4000/22$.

## Passing to distinct values

Choose one word per value. Those with $b\ge2k$ contribute at most $N/2^k$
values by divisibility. Words with $n<19000k$ contribute at most
$2^{19000k}\le N/2^k$. For the remainder $w^{1000}\ge2$ by Bernoulli's
inequality, $z^b\ge 2^{-18k}$ and $L\le22N$. Each such word therefore weighs
at least $2^k/(22N)$. Their count is at most $4000N/2^k$, as required.
Repeated representations can only help this upper bound.

## Checks and limitations

Run `python3 -B check.py` from this directory. It checks
the endpoint arithmetic, enumerates all vertex subsets for 2,048 words through
11 vertices and tests divisibility at every prefix. Exact enumeration including
1 gives 46, 529, 5,591 and 57,155 values through $10^2,10^3,10^4,10^5$,
respectively. This finite trend alone is misleading.

The [pinned Lean replay](VERIFICATION.md) verified the quantitative bound and
density-zero limit from a graph definition using independent vertex sets.
The exponent is not optimized. No priority claim is made.
