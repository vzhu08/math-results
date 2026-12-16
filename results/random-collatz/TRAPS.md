# Bounded real trajectories and returns near a sign

Vincent Zhu (research direction) · 15 December 2026 · Version 1

[Prior work](../../PRIOR-WORK.md#bounded-real-trajectories) · [Random signs](README.md) · [Finite check](traps.py)

Two separate AI sessions reviewed the classification and probability estimates. The second independently reproduced the sharp horizon and the witness.

An AI lead developed this argument for [Althöfer's Prize 0](https://althofer.de/collatz-prizes.html).
It gives an unweighted estimate for a class of returns to a deep
residue class. Almost sure absorption remains open here.

## Two processes using the same divisions

Let $X$ be a positive odd integer. With independent fair signs $\eta_i$ put
$$
 k_i=v_2(3X_i+\eta_i),\qquad X_{i+1}=(3X_i+\eta_i)/2^{k_i}.
$$
A real coordinate follows the same signs and the **integer's** divisions,
$$
 z_{i+1}=(3z_i+\eta_i)/2^{k_i}.
$$
Write $d(x)=\max_{s=\pm1}v_2(x-s)$, using $v_2(0)=\infty$.
For integers $m\ge1$ and $D\ge2$, consider
$$
 F=\{X_m>1,\ d(X_{m-1})<D\le d(X_m)\}.
$$
On $F$ take $z_m$ to be the sign congruent to $X_m$ modulo four
and solve **backwards** for the whole real trajectory.
Its initial value may depend on all the signs.
Let
$$
 h(x)=\max(d(x),d(5x)),\qquad
 N_m=\#\{0\le i<m:h(X_i)\le5\}.
$$

**Return estimate.** Fix $R\ge2$ and $\epsilon>0$. There are
$\rho,c,C>0$ such that for $D\ge(\log_2 3-3/2+\epsilon)m$,
uniformly over the initial positive odd integer,
$$
 \Pr\left(F,\ \#\{0\le i\le m:|z_i|>R\}\le\rho N_m\right)
 \le C(\log(m+2))^{-c}.                                      \tag{1}
$$
No restriction or weight is placed on the extra divisions. Moreover for
$0<\gamma<\log_2(3/2)$, uniformly in the same regime,
$$
 \Pr\left(F,\ \max_{0\le i\le m}|z_i|\le(\log\log m)^\gamma\right)
 \longrightarrow0.                                           \tag{2}
$$
The estimate does not cover returns with large real excursions.
All unmarked logarithms are natural.

## Classification when every choice stays bounded

Allow any odd two-adic $x$ and real $z$. Apply the same rule on the pair,
stopping a branch if the two-adic numerator vanishes. This includes rational
starts with odd numerator and odd denominator. Call a pair bounded if the
real coordinates at **all** nodes, over all finite sign words before
stopping, have a common finite bound.

**Classification.** The bounded pairs have $x=z$ in the sense of a common
rational embedded in the two fields. Up to simultaneously negating both,
their values are exactly
$$
 1,\quad 1/5,\quad -1/3,\quad 5/9,\quad 1/9,\quad
 -1/27,\quad 7/27,\quad 11/27,\quad 29/81,\quad 5/81.            \tag{3}
$$

Let $s=\pm1$ be congruent to $x$ modulo four. Call the choice
$\eta=-s$ branch $U$ and the other branch $V$. The former always
uses one division. Every node of a bounded tree has $|z|\le1$,
since otherwise repeated $U$ expands the excess $|z|-1$ by at least
$3/2$ at each step. At any node with sign $s$ we have $sz\ge-1/3$
by applying this bound to its $U$ child. If $sz=1$ then the real
$U$ child also equals $s$, so the sign must stay $s$ along the
whole $U$ ray. Its two-adic distances from $s$ would lose a bit
at each step unless $x=s$. Conversely if $x=s$, that ray forces
$z=s$ by expansion of the real difference.

Normalize $s=1$ by symmetry. If $3\le d=d(x)<\infty$, write
$x=1+2^d u$, $u$ odd. Any word of ones and twos summing to $d-1$
can be followed using $U,V$ respectively. With remaining sum $w>0$
the distance valuation is $w+1$. Thus a prescribed $V$ has depth
at least three, while the last $U$ can start at depth two.
Each step multiplies the
difference from 1 by $3/2$ or $3/4$ in **both** coordinates.
At the end the two-adic sign is $-1$, so for a word of length $t$,
$$
 \frac23\le\frac{3^t}{2^{d-1}}(1-z)\le2 .
$$
For $d\ge5$ the extreme lengths differ by at least two, impossible.
For $d=3$ both bounds are attained, with real value $-1$ after
$UU$. Thus $x=z=1/9$ by the preceding paragraph and inversion.
For $d=4$ the $U$ child has depth three and $x=z=11/27$ follows.

If $d=2$, $U$ changes the sign. With signs normalized at every node,
its inverse here is $f(v)=(1-2v)/3$. An endless initial string of
depths two gives $x=z=1/5$ since iterating $f$ contracts both
metrics on the respective bounded sets. Otherwise start from one
of $1,1/9,11/27$ and apply $f$ repeatedly. The first excluded
terms on the three lists are $23/243,13/81,71/243$, respectively.
Here are the rejecting paths in normalized coordinates,
$$
 23/243\xrightarrow{V}13/81\xrightarrow{V}-5/27
 \xrightarrow{U}-7/9\xrightarrow{U}-5/3,
$$
$$
 71/243\xrightarrow{V}-19/81\xrightarrow{U}23/27
 \xrightarrow{U}-7/9\xrightarrow{U}-5/3 .
$$
The two children of every term retained in (3) are tabulated below.
The symbol $\star$ means that the two-adic numerator is zero.

| Value | $U$ | $V$ |
| --- | --- | --- |
| $1$ | $1$ | $1$ |
| $1/5$ | $1/5$ | $1/5$ |
| $-1/3$ | $1$ | $\star$ |
| $5/9$ | $-1/3$ | $-1/3$ |
| $1/9$ | $-1/3$ | $-1/3$ |
| $-1/27$ | $5/9$ | $1/9$ |
| $7/27$ | $1/9$ | $1/9$ |
| $11/27$ | $1/9$ | $5/9$ |
| $29/81$ | $-1/27$ | $7/27$ |
| $5/81$ | $11/27$ | $-1/27$ |

## Uniform chance to leave a real interval

Call $h(x)\le5$ a visit. There is an absolute integer $L_0$ such that
from any **positive odd integer** at a visit, with any real input,
some word of length at most $L_0$ reaches $|z|>2$, allowing time zero.

Otherwise take complete trees of increasing depths staying in $[-2,2]$.
By compactness of the odd two-adics and the real interval, pass to a
subsequence converging at every fixed node. At a nonzero two-adic
numerator the limiting transition is the usual one by local constancy
of its valuation. At a zero numerator the divisions tend to infinity,
so the limiting real child is zero. But this child would have a bounded
tree even after ignoring all branches at subsequent zeros, contrary
to (3). Thus there are no zero numerators anywhere. The table then
leaves only $\pm1,\pm1/5$, all excluded by $h\le5$, which is closed.

Following an escape beyond 2 by consecutive $U$ choices gives for
$R\ge2$ a word of length at most
$$
 L=L_0+\lceil\log_{3/2} R\rceil
$$
reaching $|z|>R$. For a real coordinate fixed at the start of a trial
the conditional probability of such an escape is at least $p=2^{-L}$.

### The sharp horizon is 15

Here is an independent finite check with an explicit constant.
The least valid $L_0$ is 15. Run `python traps.py` with Python 3.8+
in this directory. All operations in the proof check are exact.

For each odd residue modulo $M=4096$ store a closed interval containing
every possible real start for which all choices through $n$ steps stay
in $[-2,2]$. Use units $3^{-n}$ for the interval endpoints. At depth
zero initialize each to $[-2,2]$. To go from depth $n$ to $n+1$, set
$S=3^n$, discard classes already empty and start with $[-6S,6S]$.
For a residue $x$ and each sign $\eta$ take $w=(3x+\eta)\bmod M$.

* If $w\ne0$, put $q=2^{v_2(w)}$. The child residue must equal
  $w/q$ modulo $M/q$. Take the interval hull $[a,b]$ of the surviving
  child intervals in that class and intersect the parent interval with
  $[qa-\eta S,qb-\eta S]$. An empty set of choices deletes the parent.
* If $w=0$ the child must have magnitude at most $7/M$ since the
  current magnitude is at most 2. Delete the parent if all surviving
  intervals miss this range. Otherwise impose no condition for this sign.

Induction gives an outer bound, even when the two child choices cannot
be realized by the same integer. The surviving class counts at depths
one through fifteen are
$$
 2048,2048,2048,1572,608,128,34,24,20,20,20,18,14,8,4.
$$
The last four are $1,819,3277,4095$ modulo 4096. None is a visit.
This bound for positive odd integers uses the fact that all branches
continue. It would fail with stopping at a two-adic zero, for example
at $x=z=-1/3$. For the other direction use
$$
 X_0=16432898159795316839954494602590462827900841126773.
$$
It is a visit. For an exact integer use the actual children recursively,
with the same linear pullbacks and no hulls. At depth 14 the exact
allowed real interval is $[262477,311629]/3^{14}$ and contains $5/81$.
This integer was found by starting at $q=1$, applying
$q\gets(2^{40}q-1)/27$ three times, then $q\gets(2^{40}q+5)/81$
and reducing modulo $2^{164}$. These choices use the small values
$-1/27$ and $5/81$ in (3) to keep several successive branches bounded.

## Visits before a prescribed final time

Exactly one of $d(x),d(5x)$ is at least three, by reduction modulo eight.
While $6\le h<\infty$, the two-adic coordinate follows its nearest center
among $\pm1,\pm1/5$. At $\pm1$ the two increments in the number of
divisions are 1 and 2. At $\pm1/5$ they are 1 and 3. The center is
updated by the same choice within its own pair. In both cases $h$ drops
by the chosen increment, since the new distance still has valuation at
least three. In particular, on $F$ with $D\ge6$, time $m-1$ is a visit.
A point already close to $\pm1$ could not increase that depth, and
one close to $\pm1/5$ would stay in that pair's residue classes.

From a fixed integer the first visit time has point masses at times
$j\ge1$ bounded by $C_0/\sqrt j$ uniformly. Indeed if initially deep,
the sum of $j$ independent increments of one of the two types must
belong to the three values $h(X_0)-5,\ldots,h(X_0)-3$. Use the largest
fair binomial atom. The integer 1 never visits.

Let $Q_r(n)$ be the supremum over starts of the probability of a visit
at time $n$ with at most $r$ visits through that time, counting time zero.
For large $n$, splitting at the first visit gives
$$
 Q_r(n)\le C_1 n^{-1/4}+
       \sup_{n'\ge n^{1/4}} Q_{r-1}(n')\qquad (r\ge1).
$$
The first term counts first visits within $2n^{1/4}$ of $n$.
Otherwise restart one move after that visit. As $Q_0=0$, for
$r=\lfloor(\log\log n)/(2\log 4)\rfloor$ iteration gives
$$
 Q_r(n)\le C_1 r\exp(-\sqrt{\log n}/4).                        \tag{4}
$$
Every argument used in the recursion is at least $n^{4^{-r}}$.
This estimate is independent of the real coordinate.

## Removing the dependence on future signs

For (1), first discard the event in (4) at $n=m-1$. Group the remaining
paths by $b\le N_m<2b$ with $b$ a power of two, so $b\gg\log\log m$.
Choose $\rho>0$ sufficiently small depending on $L,p$. If the real count
in (1) is at most $\rho N_m$, there is an index $0\le j\le 2\rho b$
with $|z_j|\le R$. We can take $j\le m/2$.

For every $j\le m/2$, except on a common event of probability
$O_\epsilon(e^{-c_\epsilon m})$, the total number $K$ of divisions
from $j$ to $m$ is at least $(3/2-\epsilon/2)(m-j)$.
Indeed the counts truncated to two at each step are independent fair
choices of 1 and 2, so the binomial tail bound and a union bound suffice.
Fix $j$ and the integer history through $j$. On the retained event
$$
 a=3^{m-j}z_j=3^{m-j}X_j-2^K(X_m-z_m)
$$
is an integer. All possibilities with $|z_j|\le R$ belong to one
residue class modulo
$2^{\lceil(3/2-\epsilon/2)(m-j)+D\rceil}$ and have magnitude at most
$R3^{m-j}$. For large $m$ the modulus exceeds twice this bound,
as the surplus in the exponent is at least $\epsilon m/2$.
Hence there is at most one real start at $j$ to consider.
This is the separation argument of [the earlier estimate](ENTRANCE.md).
Use this start if it exists, then drop all restrictions on future coins.

From time $j$ begin a trial at the first visit, reserving the times
from that visit through $L$ moves later inclusively. Start the next
trial at the first visit after the reserved interval and repeat.
At least $\lfloor b/(3(L+1))\rfloor$ trials fit through $m$ for
$b$ sufficiently large. Indeed at most $2\rho b$ visits precede $j$,
at most $L$ are too late and each trial covers at most $L+1$ visits.
Each trial succeeds with conditional probability at least $p$, with
success meaning a value outside $[-R,R]$ in that interval. For a
fixed number $q$ of trials we may pad missing trials after the finite
horizon by automatic successes. Their probability of fewer than $pq/2$
successes is at most $\exp(-c_2 p q)$ for $c_2=1/2-e^{-1}>0$,
by iterating the conditional moment bound for $e^{-\mathbf1_{\rm success}}$.
On the event considered none of the first $q=\lfloor b/(3(L+1))\rfloor$
trials is padded. Choose $\rho=p/(100(L+1))$. Then even $2\rho b$
successes are fewer than $pq/2$. Summing over the $O(b+1)$ possible
indices and all dyadic $b$ proves (1).

For (2) use $j=0$ and the bound $R=(\log\log m)^\gamma$.
The same separation holds. Outside (4), at least a constant times
$(\log\log m)/(L+1)$ trials fit and none can succeed. Here
$p\gg R^{-1/\log_2(3/2)}$, so $p(\log\log m)/(L+1)$ tends to infinity.
This proves (2).

The classification and estimates are written proofs. No Lean verification
is claimed. The finite calculations in [traps.py](traps.py) check the
table, the exclusion paths and the two types of high-depth transitions.
The outstanding issue is to handle trajectories with frequent large
values of the real coordinate, including the effect of extra divisions.
