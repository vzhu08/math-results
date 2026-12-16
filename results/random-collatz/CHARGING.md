# When can rational paths pay for a long growth phase?

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Prior work](../../PRIOR-WORK.md#fresh-entrances) · [Random signs](README.md) · A separate AI session reviewed this written argument.

The lead AI proposed a comparison, found its small examples and proved
the weighted bound and exponential rate. A separate AI collaborator
found the unbounded counterexamples and the example at level 142.
This is a partial result on [Althöfer's Prize 0](https://althofer.de/collatz-prizes.html).
The all-start absorption problem remains open here.

## Rational model and results

Start at $a/3^m$ with $m\ge1$, $a$ odd and prime to three,
$|a|<3^m$. With $r$ steps remaining, replace the numerator $u$ by
the odd part of $u\pm3^{r-1}$ with fresh independent fair signs
and decrease $r$ by one. Keep the sign in taking odd parts, and
define the odd part of zero as zero. The reduced denominator drops
by a factor of three until the end. In particular the raw numerator
cannot vanish before the last move.

Let $Y$ be the terminal integer and $Z_m(a)=\Pr(Y=0)$. At each
step one sign gives one halving and the other gives at least two.
Call 1 and 2 the baselines. Assign baseline two to a raw zero since
it is divisible by four. Exactly one of the two raw sums is divisible
by four, so each baseline word specifies a unique sign word from the
given start, even on the final move. Thus the baselines are independent
fair choices.
For $Y\ne0$ let $E$ count total halvings **beyond** these baselines.
Define
$$
 \lambda=\log_2 3,\quad p_0=\lambda-1,\quad
 I(p)=1+p\log_2p+(1-p)\log_2(1-p),\qquad
 \theta_0=I'(p_0)=\log_2\frac{p_0}{1-p_0}.
$$

1. The ratio $\Pr(|Y|=1)/Z_m(a)$ is unbounded. It remains
   unbounded if we count only paths with $E$ below any budget tending
   to infinity, even with **no excess before the last step**.
2. For every $\theta>\theta_0$ and fixed $M\ge1$ there is a finite
   constant $C_{\theta,M}$ independent of $m,a$ such that
   $$
   \mathbb E[2^{-\theta E}\,;\ 0<|Y|\le M]\le C_{\theta,M} Z_m(a).       \tag{1}
   $$
   In particular every fixed excess budget gives a bounded ratio.
   There is no assertion that $\theta_0$ is optimal.
3. The minimum zero probability has the exact exponential rate
   $$
    \min_a Z_m(a)=2^{-m I(p_0)+O(\log(m+1))}.                           \tag{2}
   $$

For the connection, suppose a positive odd integer $x$ has
$D=v_2(3^m x-a)$ large. Use the same signs for its actual iteration
$x\mapsto\operatorname{odd}(3x\pm1)$. While cumulative halvings
$K_j$ stay below $D$, its state $X_j$ satisfies
$$
 3^{m-j}X_j-u_j=(3^m x-a)/2^{K_j}.
$$
In fact both raw sums have the same halving count until the integer
one reaches the remaining threshold. A rational zero forces
$K_m\ge D$. On the other hand $Y=\pm1$ with $K_m<D$ leaves the
integer extremely close to a sign in the two-adic metric if $D-K_m$
is large. There, ordinary growth can persist for many moves. The
comparison (1) loses strength when the excess grows. It supplies no
uniform negative drift for the integer chain.

## Why the unweighted comparison fails

For any integer $R\ge1$ and $m\ge144R^2$, take
$$
 H=\lfloor \lambda m\rfloor,\quad B=2R^2,\quad D=H-B,\quad b=1+2^B,
 \qquad a=3^m-2^D b.
$$
Then $a$ is odd and prime to three since $B$ is even. Also
$-1/4<a/3^m<1/2$. Let $N=m-1$ and $k=D-2-N$. We have
$5N/9\le k\le N$, using $3^{12}>2^{19}$ and $B\le m/72$.
Write $S_i=i+\#\{\text{plus signs through }i\}$. Until and including
the first crossing of $D-2$ by $S_i$, the numerator equals
$3^{m-i}-2^{D-S_i} b$. Indeed while the exponent is at least three,
minus and plus give exactly one and two halvings respectively.
All prefixes with $S_N=D-2$ give $3-4b=-1-2^{B+2}$. Final plus
gives $Y=-1$ with exactly $B$ excess. This counts $\binom Nk$ words.

A zero path must cross by $N$, since otherwise the remaining numerator
has magnitude at least five. If the first crossing leaves $1\le r\le R$
moves, the new numerator is $c-2^{B+d}$ with $c=3^r-2^d$ and
$d\in\{1,2\}$. Follow the same signs from $c$. Its comparison
numerators stay bounded in absolute value by $3^r$ since each
nonfinal move divides by at least two. All its raw sums have absolute
value at most $4\cdot3^{r-1}\le2^{2r}$, and only the last can be zero.
The difference remains a power of two in magnitude, with exponent
before each move at least $B+d-2r(r-1)\ge2r+1$. Indeed the larger
perturbation preserves every nonfinal valuation and loses at most
$2r$ bits each time. It exceeds the absolute comparison sum on the
last move. Thus the perturbed path cannot finish at zero.

Consequently $S_{N-R}\ge D-2$ on every zero path. With the last sign
forced, the number of such words is at most
$$
 2^R\sum_{j\ge k+R}\binom{N-R}j
 \le 5\cdot 2^R\binom{N-R}{k+R}.
$$
Successive terms in this tail have ratio at most $4/5$. For
$j\ge5n/9$ and $j+1\le n-1$ we have
$$
 2\binom{n-1}{j+1}/\binom nj
 =\frac{2(n-j)(n-j-1)}{n(j+1)}\le32/45 .
$$
The indices above stay in range since $k\le(\lambda-1)m-1$
and $2R\le m/72$. Iteration gives a ratio at least
$(45/32)^R/5$. Let $R$ tend to infinity arbitrarily slowly.

## A lower bound with a varying starting size

In this section denote the **real** value with $r$ steps remaining
by $z_r=u/3^r$. The next value is $(3z_r\pm1)/2^j$ where $j$ is
the actual number of halvings. Write $S_t$ now for the sum of the
first $t$ baselines. Every interior start admits a zero path.
Choosing baseline two while $|z_r|<1$ preserves this
strict inequality until the last step where the numerator is
$\pm1$ and one sign gives zero.

More generally, set $0\le b\le\delta r$ with any fixed
$\delta<2-\lambda$. Uniformly for sufficiently large $r$, for any
reduced start $|z_r|\le2^b$,
$$
 \Pr(Y=0\mid z_r)\ge 2^{-r I(p_0+b/r)-O_\delta(\log r)} .       \tag{3}
$$
Reserve $l=\lceil 6\log_2 r\rceil$ moves, $n=r-l$.
Among the first $n$ baselines require exactly
$j=\lceil p_0 n+b\rceil$ twos, feasible for large $r$.
At least a $1/n$ fraction of these words have every suffix sum of
length $v$ at least $\lambda v$. Indeed subtract $\lambda$ from
each baseline, reverse the list and cyclically start just after
a minimum of its cumulative sums. Reverse back. The total is
nonnegative and each cyclic orbit has size at most $n$.

For such words the real absolute value after $n$ moves is at most
$$
 2^b\, 3^n 2^{-S_n}
 +\frac13 \sum_{v=1}^n 3^v 2^{-(S_n-S_{n-v})}\le 1+n/3.
$$
At any level the sufficient condition
$|u|<3^l+4^l/2$ guarantees a zero word of length $l$.
For $l=1$ the odd numerator prime to three has absolute value one.
For $l>1$ use the sign giving at least two halvings and divide
the bound plus $3^{l-1}$ by four to continue inductively.
Since $1+n/3<1+(4/3)^l/2$ for large $r$, a successful continuation
has conditional probability at least $2^{-l}$. This yields
$2^{-r}\binom nj/n$ as a lower bound, giving (3) by Stirling and
boundedness of $I'$ on the relevant compact interval.

Setting $b=0$ proves the lower side of (2). For the upper side take
$a=3^m-2^{\lfloor\lambda m\rfloor}$. As in the earlier calculation,
a zero word must satisfy $S_m\ge\lfloor\lambda m\rfloor-2$ using
one plus the indicator of a plus sign. The binomial upper tail
bound gives the other side of (2).

## Paying for the last excursion

Fix $\theta>\theta_0$. Take a positive $\beta$ small enough for
$p_0+\beta<1$ and $I'(p_0+\beta)<\theta$. Set
$b(r)=\beta r+r^{2/3}$ and $B(r)=2^{b(r)}$ for $r\ge1$.
Fix $r_0$ large enough for (3) with $b=b(r)$ at all $r\ge r_0$.
First suppose $m\ge r_0$. Consider the **last** state with
$r\ge r_0$ and $|z_r|\le B(r)$. It exists by the starting condition.
Condition on a prefix reaching an eligible state without yet imposing
any future condition. We bound continuations satisfying
$$
 |z_i|>B(i)\quad(r_0\le i<r),\qquad 0<|z_0|\le M.                \tag{4}
$$
For large $r$ the first move must reach beyond $B(r-1)$, so
$\log_2|z_r|=b(r)+O(1)$ by the single-step growth bound
$(3|z_r|+1)/2$. For $0\le t\le r$, let $E_t$ count the excess
in the next $t$ moves. Along these continuations,
$$
 \log_2|z_{r-t}| = b(r)+\lambda t-S_t-E_t+O(1).
$$
The errors are uniform since $\sum_{i\ge1}1/B(i)$ converges.
For $i<r_0$ the denominators are bounded, the raw values nonzero
and the relative error small for large numerators, so each of these
finitely many logarithmic corrections is also bounded. Indeed, at
level $i$ the factor $|u\pm3^{i-1}|/|u|$ lies between
$1/(1+3^{i-1})$ and $1+3^{i-1}$ by the triangle inequality applied
in both directions to nonzero integers.
In particular
$$
 S_r+E_r=\lambda r+b(r)+O_M(1).
$$
At $t=\lfloor r/2\rfloor$, (4) and $E_t\ge0$ give
$$
 S_t\le\lambda t+b(r)-b(r-t)+O(1).
$$

Change the law of the $r$ independent baselines to probability
$p_r=p_0+b(r)/r$ of two. Their mean sum at $t$ now exceeds this
last bound by
$$
 b(r-t)-\frac{r-t}{r}b(r)-O(1)
 = (2^{-2/3}-1/2+o(1))r^{2/3}.
$$
Hence (4) has tilted probability at most $\exp(-c r^{1/3})$
by Hoeffding for some $c>0$. A word with $j=S_r-r$ twos has fair
probability divided by tilted probability equal to
$$
 2^{-r I(p_r)-I'(p_r)(j-rp_r)}.
$$
Here $j-rp_r=-E_r+O_M(1)$ and $I'(p_r)<\theta$ for large $r$.
Multiplying by $2^{-\theta E_r}$ therefore bounds the fair weighted
mass of (4) by
$$
 C_M\, 2^{-r I(p_r)}\exp(-c r^{1/3}).
$$
By (3) this is at most a **summable** factor
$r^{O(1)}\exp(-c r^{1/3})$ times the probability of a zero word
from this same prefix.

For the finitely many remaining levels $r\ge r_0$ use (3) and
the finite number of starts in the barrier. If $m<r_0$ the original
admissible starts form a finite set with positive zero probability.

For each fixed $r$ sum over the eligible prefixes, dropping the
weight on earlier excess, which is at most one. The sum of prefix
probabilities times conditional zero probabilities is at most
$Z_m(a)$. Summing the resulting bounds over $r$ proves (1).
All proofs are written. No Lean verification is claimed.

## Reproducible checks

Run `python charging.py` with Python 3.8 or later in this directory.
For $m=14,a=-4719751$ the zero and unit counts are $2642,6359$.
For $m=142,a=3^{142}-2^{210}\cdot65537$ the ratio of unit probability
to zero probability exceeds $10.228241$. In the second example,
crossing level $208$ for the first time with $r$ moves left and
remaining exponent $d\in\{1,2\}$ has multiplicity
$\binom{140-r+d}{66+r}$. For $d=2$ use the whole prefix. For
$d=1$ remove the compulsory final plus. The program counts
continuations for $1\le r\le10$. Earlier crossings contribute at
most $2^{10}\sum_{j\ge77}\binom{131}j$ to the zero count, since
they cross by time 131 and the final sign is forced. The unit count
from these earlier crossings can be discarded for a lower bound.

The same file checks 28,187 cases of the common-sign reduction in
[the integer application](ENTRANCE.md) by direct iteration, including
the cases of a purely integer comparison process and a transition
from a rational to an integer process. The estimates themselves use
no computations.
