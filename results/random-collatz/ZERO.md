# Rational paths that force enough halvings

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#random-signs) · [Study index](../../VERIFY.md#december-15-studies)

We use the [fair-sign model](README.md) and study a stopping time on specific congruence classes. This gives no bound on how often a general trajectory enters these classes.

Choose a positive odd integer $x$ and an odd signed $a$ coprime to 3.
Let $m\ge1$, $D=v_2(3^m x-a)$. Start the fair-sign process at $x$.
Write $K_t$ for cumulative actual halvings. Continue the process at 1
if necessary, since both signs leave it there. Set
$T=\min\{t:K_t\ge D\}\le D$.

**Result.** If $m\le13$, $|a|<3^m$ and $D\ge64$, then
$$
\mathbb E \log_2 X_T \le \log_2 x-D/100.
$$
For example, this holds for every $x$ in the class $3x\equiv1\bmod 2^{64}$.
The argument gives a criterion for any $m$ and any size of $a$.

## Common signs

Take the rational initial value $a/3^m$. At step $j$, $1\le j\le m$,
replace the current numerator $c$ by the odd part of $c\pm3^{m-j}$
and decrease the denominator to $3^{m-j}$. Use the same numerator sign
as for the integer process. The numerator is always prime to 3 before
the last step, so a raw zero can only occur at step $m$. Define the
odd part of zero to be zero. The probability $p$ of this last zero
is $Z_m(a)$, given by
$$
Z_0(a)={\bf1}_{a=0},\qquad
2Z_i(a)=Z_{i-1}(\mathrm{odd}(a+3^{i-1}))
       +Z_{i-1}(\mathrm{odd}(a-3^{i-1})).
$$

Every such zero path forces $T\le m$. In fact, as long as $K_j<D$,
the numerator $c_j$ after $j$ steps satisfies
$$
3^{m-j}X_j-c_j=(3^m x-a)/2^{K_j}.
$$
Before dividing at the next step, the difference has valuation
$D-K_j$. If the integer process uses fewer than $D-K_j$ halvings,
the rational process must use exactly the same number, and the
identity propagates. Otherwise $T\le j+1$. At the final raw zero
there is no way to continue with $K_m<D$.

## A stopping inequality

Let $S_t$ count just the first halving on each step and also the
second whenever it occurs. Its increments have conditional mean
$3/2$ and are at most two. Thus $S_T\le D+1$, and on a zero path
$S_T\le 2m$. By bounded stopping,
$$
\tfrac32\mathbb E T=\mathbb E S_T\le(1-p)(D+1)+2mp.
$$
Given $X_j$, the conditional mean of
$\log_2(1\pm1/(3X_j))$ is nonpositive by concavity. Summing before
$T$ and using $K_T\ge D$ now gives
$$
\mathbb E\log_2 X_T-\log_2 x
\le \frac{2\log_2 3}3\big((1-p)(D+1)+2mp\big)-D.
$$
This also handles absorption before $T$. The coefficient of $D$ is
negative if $p>1-3/(2\log_2 3)$.

Run `python -B zero_paths.py` for an exact
enumeration. It uses the symmetry in $a$ and keeps integer counts
$2^iZ_i$ at level $i$. To include all intermediate values work backwards
from $H_{13}=3^{13}-1$ with $H_i=\lfloor(H_{i+1}+3^i)/2\rfloor$.
For each $1\le m\le13$ this covers $|a|<3^m$. The minimum probability
is $552/4096=69/512$ at $m=12$, $a=517135$. Using $3^{200}<2^{317}$,
$2m\le26$ and $D\ge64$ in the inequality proves the result. The
script also tests the sign coupling by direct simulation of every
sign word for the smaller denominators.

## Why increasing the denominator alone fails

Put $L=\lfloor m\log_2 3\rfloor$ and $a=3^m-2^L$. This is an admissible
numerator in $(0,3^m)$. From $1+u$ the raw values are $2+3u$
and $4+3u$. Label the signs by 1 and 2 in this order and write $S_j$
here for the sum of these independent labels. If $S_m\le L-2$,
the numerator at step $j$ is $3^{m-j}-2^{L-S_j}$,
since each step uses exactly the labeled number of divisions with at
least two powers of two still in the correction term. At step $m$
the numerator cannot vanish. Thus $Z_m(a)\le\Pr(S_m>L-2)$ tends to
zero exponentially by the fair binomial tail bound.

This is an obstruction to using the zero event alone. An arbitrary
trajectory need not enter the contracting residue classes often enough.
In particular it would be circular to posit equidistribution of the
low bits of the integer process. Almost sure absorption for all
starts remains unresolved.
