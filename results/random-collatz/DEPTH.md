# A sharp fixed-time concentration bound for the stochastic problem

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#random-signs) · [Study index](../../VERIFY.md#december-15-studies)

Use the independent baselines and excess from [the excess bound](README.md). The block-return argument there compares random times.
Here the starting point and observation time are arbitrary and we
impose no bound on the number of excess halvings in the window.

Write $X_j$ for the positive odd state and let
$d_j=\max(v_2(X_j-1),v_2(X_j+1))$ when $X_j>1$. Let $E_j$ be total
excess through $j$ steps. With $g=\log_2 3-3/2>0$, let
$h=\min(t,D/g)$, where $D\ge 2$ and $t$ are integers. Then uniformly
in the starting integer and $z$,

$$
\Pr(X_t>1,\ d_t\ge D,\ d_t+E_t=z)
   \ \le\ (1+o(1))\sqrt{\frac{2}{\pi h}}\qquad(h\to\infty).
$$

The leading constant is sharp uniformly over this range of times.
In particular the bound is sharp for each fixed ratio $t/D\le1/g$
in the limit, and for the supremum over $t\ge D/g$.

## Which depths can coexist?

Consider a window of $m$ steps from any fixed odd $x$, and denote
its cumulative halvings by $K_r$ and baselines by $S_r$, for
$0\le r\le m$, initially zero. Use independent baselines even at 1.
If the final state $y>1$ has depth $d$, choose its closer sign
$\sigma$ in the two-adic metric. Using actual numerator signs $s_j$,

$$
3^m x = 2^{K_m}(y-\sigma)+a,\qquad
a=2^{K_m}\sigma-\sum_{r=0}^{m-1}3^{m-1-r}2^{K_r}s_{r+1}.
$$

In particular $v_2(3^m x-a)=v=K_m+d$ exactly. If $|a|\le 2^{K_m+b}$
for every trajectory in some collection and $d\ge D$, distinct
values of $v$ in that collection are separated by at least $D-b-1$.
Indeed for $v<v'$ the difference $a-a'$ is a nonzero multiple of
$2^v$ with absolute value at most $2^{v'-D+b+1}$. This compares
paths with different total halving counts as well.

Deterministically we can take $b=m\log_2(3/2)$ since $K_m-K_{m-j}\ge j$
and $1+\tfrac13\sum_{j=1}^m(3/2)^j=(3/2)^m$. To sharpen the constant
use the event
$$
S_m-S_{m-j}\ge 3j/2-m^{2/3}\quad(1\le j\le m),\qquad
|S_m-3m/2|\le m^{2/3}.
$$
Its complement has probability at most $(m+1)\exp(-2m^{1/3})$
by the fair binomial tail inequality and a union bound. Since each
halving count dominates its baseline we now have
$$
|a|/2^{K_m}\le 1+\tfrac13\sum_{j=1}^m2^{gj+m^{2/3}}
\le (m+1)2^{gm+m^{2/3}}.
$$

## A single binomial atom

Take $m=\lfloor h-h^{3/4}\rfloor$ at the end of the $t$ moves.
Condition on the history before this window, fixing the initial
state $x$ and prior excess $e$. The separation with
$b=gm+m^{2/3}+\log_2(m+1)$ is greater than $2m^{2/3}$ for large
$h$, since $D-gm\ge gh^{3/4}$. But on the event of interest
$$
v=S_m+(E_t-e)+d_t=S_m+z-e.
$$
All such trajectories on the good event must therefore have the
same $S_m$. Given the past, and before imposing the good event, the probability of that atom is
at most $2^{-m}\binom m{\lfloor m/2\rfloor}$. Add the exceptional
probability and use Stirling's formula and $m\sim h$.

For sharpness take $x=1+2^{2t+D+1}$. There is only one phase during
the window, so $E_t=0$ and $d_t=2t+D+1-S_t$. The peak probability
is exactly the central binomial atom at $t$. For the supremum over
late times choose $t=\lceil D/g\rceil$.

## Limitation

Summing over a wide range of adjusted depths loses the improvement.
Indeed in the sharpness family the probability of depth at least
$D$ is one. To deduce absorption we would need control of how the
starting states of successive windows are distributed on the actual
path from **one fixed integer**. Run
`python -B depth_check.py` for finite checks
of the exact spacing and binomial argument.
