# A finite-array modification of Nevai's argument

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026 · AI-assisted proof

The uniqueness theorem at zero is classical. See [prior work](../../PRIOR-WORK.md#the-quartic-freud-recurrence).

For the classical initial condition $A=0$ there is also an elementary
route to the comparison in the [main proof](README.md). This supplement
does not use differential equations. It transports two distinct positive
solutions in finite arrays, keeping a gap between their first entries.
Only the terminal entries will need a subsequence.

Fix $K<0$ and $C=4(1+|K|)$. Given a parameter $K\le k<0$ and any
$0<d\le 1/(40C)$ with $k+2d\le0$, we claim that two solutions for
$k$ with distinct first entries would give two for $k+2d$ with at
least half the same gap. Finitely many such steps reach zero. Nevai's
absolute difference argument there forbids the resulting pair.
Existence follows by the parity lemma.

## One small parameter change

Start with one of the solutions. For $L\ge2$ keep $x_1,\ldots,x_L$
and set the two outside entries $x_0=x_{L+1}=0$. Set $R=2^{L^2}$,
$h=d/R$. In each of $R$ rounds, simultaneously update

$$
 x_i\gets x_i+h v_i,\quad v_i=x_i(x_{i-1}-x_{i+1})
 \quad(1\le i\le L),\qquad k\gets k+2h.
$$

The values on the right belong to the old round. All bounds below
hold for sufficiently large $L$. The sum $M=\sum x_i$ stays fixed by
cancellation, and $M=O_K(L^{3/2})$ since initially
$x_i\le |K|+\sqrt i$. Positivity follows inductively from $hM<1$.

In fact $x_i\le CL$ throughout. For
$E=\sum x_i^2/2+\sum_{i=1}^{L-1}x_i x_{i+1}$, the linear term in $h$
vanishes by cancellation of neighboring terms, since
$\sum_i v_i(x_{i-1}+x_i+x_{i+1})=0$. The quadratic change is at most
$2h^2M^4$ in absolute value, by $\sum |v_i|\le M^2$.
Thus $E$ increases in total by at most $2dhM^4=o(1)$.
Initially $E\le 2(1+|K|)^2 L^2$, proving the bound.

## Keeping the recurrence accurate

In each round put $F_i=x_i(x_{i-1}+x_i+x_{i+1}+k)-i$ and $F_0=0$.
For $1\le i<L$, with $v_0=0$, direct expansion gives

$$
 F_i^{\rm new}=F_i+h x_i(F_{i-1}-F_{i+1})
                  + h^2 v_i(v_{i-1}+v_i+v_{i+1}+2).
$$

All but the last defect are zero initially. At round $j$ put
$G_i(j)=\max_{1\le l\le i}|F_l|$. For a constant $B$ depending only
on $K$, we have $G_L(j)\le B L^2$ and, for $i<L$,

$$
 G_i(j)\le Bdh L^4+2CLh\sum_{q=0}^{j-1}G_{i+1}(q).
$$

Iterate $p=L-i$ times. The repeated sums count strictly decreasing
round indices, giving the bound, uniform for $0\le j\le R$,

$$
 G_i(j)\le Bdh L^4\sum_{s=0}^{p-1}{R\choose s}(2CLh)^s
              +B L^2 {R\choose p}(2CLh)^p .
$$

For fixed $i$ the first term is at most $Bdh L^4 (1+L)^L\to0$,
using $\binom{R}{s}\le R^s$, $2CLd\le L$ and $h=d/2^{L^2}$.
The second is at most $B L^2(2eCLd/p)^p\to0$ since $p\ge L/2$
eventually. Hence each fixed defect vanishes uniformly in the round
as $L$ tends to infinity.

## Retaining separation

Run the two arrays $x,y$ in parallel and write $w_j=y_1-x_1$ at
round $j$, starting with $w_0>0$. Write $\epsilon_L$ for the maximum
absolute first defect in either array over all rounds. As
$v_1=x_1(x_1+k)-1-F_1$, we have

$$
 w_{j+1}=(1+h(y_1+x_1+k))w_j+h(F_1^x-F_1^y).
$$

As long as $w_j>0$, the multiplier is at least $1-h|K|$, so induction
gives $w_j\ge(1-h|K|)^j w_0-2jh\epsilon_L\ge w_0/2-2d\epsilon_L$.
This bound is positive for large $L$ and thus justifies the induction.

For each fixed index $i$, the terminal values are bounded independently
of $L$ since $x_i^2\le i+|F_i|+|K|x_i$ and similarly for $y$.
Take successive convergent subsequences for both arrays at indices
$1,2,\ldots$ and then a diagonal subsequence. The terminal limits are
nonnegative and satisfy (1) exactly at $k+2d$, so each entry with
$i\ge1$ is positive. Their first entries differ by at least $w_0/2$,
which proves the claim.
