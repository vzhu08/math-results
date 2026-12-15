# Inversions and upward lengths in Kimberling's walk

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments. An AI collaborator supplied the weighted estimate and a separate AI session reviewed both proofs. [Prior work](../../PRIOR-WORK.md#inversions) · [Verification](order_check.py)

We study [Kimberling 13(1)](https://faculty.evansville.edu/ck6/integer/unsolved.html)
with positive targets and start 1 as in [A131388](https://oeis.org/A131388).
Never repeat a position or signed increment. Choose the shortest
available fall and only if none exists choose the shortest available
rise. Number the moves from 1, omitting the initial zero increment.

Let $x_i,d_i,y_i=x_i+d_i$ be the source, length and target of rise
$i$. Put $B_N=\sum_{i\le N}d_i$ and let $I_N$ count pairs
$i<j\le N$ with $x_i>x_j$.

* On **any** subsequence with $I_N=o(N^2)$ we have
  $\sum_{i\le N}|d_i-i|=o(N^2)$. In particular $B_N/N^2\to1/2$
  there. By the [finite bound](README.md), this would imply that
  every positive integer is visited.
* If any positive position remains missing, then
  $\limsup B_N/N^2\ge20550/28019>11/15$. In fact every sufficiently
  long multiplicative interval contains an index with $B_N/N^2>11/15$.
  This complements the earlier **liminf** bound $195/292$.

We do not know that either sufficient condition holds.

## Common estimates

Write $t_i$ for the move number of rise $i$ and $m_i=t_i-i$.
Rises continue indefinitely since a decreasing tail is impossible.
Every positive position below $x_i$ is visited or blocked by one of
$m_i$ fall magnitudes. Each positive length below $d_i$ is used or
blocked by a visited position above $x_i$. The blocking positions
are disjoint and omit $x_i$, giving $y_i\le2t_i$ and
$d_i\le m_i+2i-1$. Since $m_i(m_i+1)/2\le B_{i-1}$, induction gives
$m_i\le2i-2$, $d_i\le4i-3$. Indeed
$\sum_{j<i}(4j-3)<(2i-1)2i/2$. In particular $t_i\le3i$.

## From few inversions to ordered lengths

Take a subsequence as in the first claim. At time $i/N$ record a point
$(i/N,x_i/N,d_i/N)$ of mass $1/N$ for each $i\le N$. Also record the
positions in the following descent, at the same time and scale.
More precisely the second measure records **sources of falls**, from
$y_i$ down to but excluding $x_{i+1}$, with no points for an empty
descent. These positions and the rise sources together enumerate the
positions before the first $t_{N+1}-1$ moves.

Pass to weak limits $\mu$ of the first measure and $\sigma$ of the
combined time-position measure. We can also take limits separately
for the first fall of each descent and the remaining falls, recording
the preceding rise data and, for an interior fall, its incoming fall
magnitude. All masses and coordinates are bounded. We use real
coordinates $(t,x,d)$ and $(t,z)$ in the limits. The time marginal
of $\mu$ is Lebesgue measure. That of $\sigma$ is absolutely continuous.
Indeed $k$ descents have total length at most $6Nk$ and so contain
at most $\sqrt{12Nk}$ falls by distinctness. This gives absolute
continuity first on finite unions of intervals and then by regularity.
The same argument shows that the projection of the fall data onto
the rise data is absolutely continuous relative to $\mu$. Both the
position marginal of $\sigma$ and the length marginal of $\mu$ are
dominated by Lebesgue measure, again by distinctness.

Two support points of $\mu$ at increasing times cannot have decreasing
sources. Otherwise disjoint small neighborhoods give order $N^2$
inversions. Thus $x=X(t)$ almost everywhere for a nondecreasing $X$.
Indeed the open intervals between the lowest and highest sources at
each time are disjoint. Choose the right-continuous version on $(0,1)$.
The source marginal bound gives $X(v)-X(u)\ge v-u$ for $0<u<v<1$,
by counting all points between the two times.

Let $L(t)$ be the essential supremum of $d$ up to time $t$, with
$L(0)=0$. We have $L(t)\le4t$. For every support point $(t,x,d)$,
greediness gives the measure inequality
$$
 |J|\le \mu\{s<t,\ d'\in J\}+\sigma\{s<t,\ z\in x+J\}
 \qquad (J\subset (0,d)\text{ an interval}). \tag{1}
$$
Indeed approximate the point by actual rises. Each smaller integer
length was used earlier or had a visited endpoint. Time slices and
spatial boundaries have zero limiting mass, so interval counts pass
to the limit, even with the moving endpoint.

Put $F=X+L$. Earlier positions up to time $u$ are at most $F(u)$
almost everywhere, including the falls by absolute continuity of
the projection onto rise data. For a rise at a later time through
$v$, apply (1) above $L(u)$. Positions up to $u$ cannot contribute
since the current source is at least $X(u)$. Taking the essential
supremum gives
$$
 L(v)-L(u)\le v-u+\sigma\{u<s\le v\}.
$$
Thus $L$ is absolutely continuous.

Write $\alpha(t)$ for the time density of $\mu$ on $d=L(t)$.
The time density of $\sigma$ on $z=F(t)$ is at most $\alpha(t)$.
Indeed $d>0$ almost everywhere, and the only possible contribution
comes from the first fall of a descent starting at this height.
An interior position lies strictly below the peak almost everywhere
since positive incoming fall magnitudes are distinct, giving no atom
at zero after scaling.

We use the following localization at almost every interior $t$. In
a time interval within $O(h)$ of $t$, points strictly below their
respective graphs but within $O(h)$ of them have mass $o(h)$ as
$h\downarrow0$. To see this, take Lebesgue points of the time densities
of the restrictions to positive vertical gaps below $1/m$ for every
integer $m>0$. These densities decrease to zero almost everywhere.
Bound the upper limit after division by $h$ for each $m$, then let
$m$ increase. Also take differentiation points for the two graph
measures and for $X,L$.

Suppose at such a $t$ that $L'(t)=v>1$ and write $a=X'(t)\ge1$.
Then $(t,X(t),L(t))$ belongs to the support, by taking lengths above
$L(t-h)$ from the preceding interval and using continuity. In (1)
take $J=(L(t-h),L(t))$. Both contributing measures come from
$(t-h,t)$ and within $O(h)$ of their graphs. Thus
$vh\le2\alpha(t)h+o(h)$, in particular $\alpha(t)>0$.

Fix $K>1$ such that $v(K-1)>K+1$. For small fixed $h$, the interval
$(L(t-Kh),L(t-h))$ contains more possible lengths than the mass
of lengths there through time $t+h$. Indeed at most $(K+1)h$
can occur there. Trim a little off both ends keeping strict excess.
In the finite walks we can therefore choose a positive integer
length unused through rise $\lfloor(t+h)N\rfloor$ whose ratio to $N$
converges along a further subsequence to some $q$ in the original
interval.

For rises between $t$ and $t+h$ longer than that unused length,
the translates of their sources by this length must be distinct
previously visited positions. In the limit the rises on the graph
$d=L(s)$ alone give
$$
 \alpha(t)h+o(h)\le
 \sigma\{s\le t+h,\ z\in[X(t)+q,X(t+h)+q]\}. \tag{2}
$$
One may first count all the longer rises using a slightly enlarged
position interval, then shrink it. There are no endpoint atoms.
The interval is within $O(h)$ of $F(t)$ and has length $ah+o(h)$.
Since $F$ grows at least at unit speed, contributing times are within
$O(h)$ of $t$. Localization leaves only the graph of $F$, up to
$o(h)$. By differentiability the times with $F(s)$ in the interval
lie in an interval of length at most $ah/(a+v)+o(h)$. Its graph
mass is at most $\alpha(t)ah/(a+v)+o(h)$, contradicting (2).

We conclude $L'\le1$ almost everywhere, hence $d\le L(t)\le t$.
The length marginal has mass one on $[0,1]$ and density at most one.
It is uniform, so $d=t$ almost everywhere by equality of means.
Integrating $|d-t|$ proves the first claim since the argument applies
to every convergent extraction.

## A lower bound on long intervals

Now suppose that a fixed positive position $s$ is never visited.
Every $x_i>s$ requires an earlier fall of magnitude $x_i-s$.
These assignments are distinct, with at most $s-1$ exceptions.
Hence $t_i\ge2i-O_s(1)$ and $\sum_{i\le n}x_i\le B_n+O_s(n)$.

Call a position between consecutive falls an interior position.
Use indicators $S_i$ for rise $i$ followed by a rise, $T_i=S_{i-1}$
with $T_1=0$, and $G_i$ for the fall assigned to $x_i$ landing at an
interior position. Before rise $n$ at most $n-\sum_{i\le n}T_i$ falls
land immediately before a rise. Consequently
$\sum_{i\le n}G_i\ge\sum_{i\le n}S_i-O_s(1)$.

Fix $1\le l\le N$. All unspecified sums are from $l$ through $N$.
Write
$$
 H=\sum 1/i,\quad X=\sum x_i/i^2,\quad D=\sum d_i/i^2,\quad
 J=\sum S_i/i,\qquad D_S=\sum S_i d_i/i^2 .
$$
In the rest of the proof errors $O(1)$ may depend on $s$ but are
uniform in both endpoints. Partial summation gives $X\le D+O(1)$,
$\sum G_i/i\ge J-O(1)$ and $\sum T_i/i=J+O(1)$. The discarded
initial segment contributes a bounded boundary term by the linear
bounds on $x_i,d_i$.

Use $w(z)=\min(1/z,5/l)$. For any at most $3N$ distinct positive
integers its sum is at most $H+O(1)$ by comparison with the smallest
ones. Apply this to positions just before moves $t_l$ through $t_N$,
and separately to rise lengths. We split the position sum into
interior positions, rise targets followed by a fall, and rise sources.
Including or excluding a boundary target costs $O(1)$.

Put $e=0.31,\ c=0.29,\ b=2e-4e^2=0.2356$. An interior position $W$
before move $n$, reached by a fall of magnitude $f$, satisfies
$W\le2n-f$. The tangent $1/z\ge2q-q^2z$ with $q=2e/n$ gives
$$
 w(W)\ge b(2/n)+e^2 f(2/n)^2 .
$$
All tangents used here stay below the cap $5/l$. The total baseline
$\sum_{n=t_l}^{t_N}2/n$ is $2H+O(1)$. The rise sources take
$\sum 2/t_i$ and the targets followed by a fall at most $H-J+O(1)$.
For $G_i=1$ the assigned $W$ has $n\le t_i$ and $f=x_i-s$.
At most $O(l)$ such assignments preceded the interval, so charging
those too costs $O(1)$ since $x_i/i^2=O(1/l)$.
With $u_i=x_i/i,\ v_i=2i/t_i$, we obtain
$$
\begin{aligned}
 \sum_W w(W)
 &\ge bJ+\sum [b(1-v_i)+G_i e^2 u_i v_i^2]/i-O(1)\\
 &\ge bJ+\sum G_i\min(e^2u_i,b/2)/i-O(1).
\end{aligned}
$$
Indeed $b(1-v)+hv^2\ge\min(h,b/2)$ for $0\le v\le1,\ h\ge0$,
by decreasing in $v$ for $h\le b/2$ and monotonicity in $h$.
The excess of $v_i$ above one is $O(1/i)$, giving summable errors.
The same applies to replacing $x_i-s$ by $x_i$.

For the rise targets followed by falls use $q=c/i$. Their contribution
is at least
$$
 2c(H-J)-c^2(X+D)+c^2\sum T_i x_i/i^2-O(1),
$$
since $S_i=1$ implies $y_i=x_{i+1}$. Reindexing costs $O(1)$.

Set $p=2/3,\ P=p^2,\ g=0.1664$ and
$K_i=P+c^2T_i+g(S_i-T_i)$. For rise sources the tangent bound yields
$$
 w(x_i)+G_i\min(e^2u_i,b/2)/i
 \ge (2\sqrt{K_i}+0.1178G_i)/i-K_i x_i/i^2 .
$$
Use $q=\sqrt{K_i}/i$ except when $G_i=1$ and $e^2u_i\le b/2$,
when we use $\sqrt{K_i+e^2}/i$. The gain in that case is at least
$2(\sqrt{P+g+e^2}-\sqrt{P+g})>0.1178$. By concavity
$$
\sqrt{K_i}\ge p+S_i(\sqrt{P+g}-p)+T_i(\sqrt{P+c^2-g}-p)
$$
because the two changes have opposite signs. The two square roots
on the right exceed $0.7815$ and $0.6017$, respectively. Thus
$\sum 2\sqrt{K_i}/i\ge2pH+0.0997J-O(1)$.

Adding, using $X\le D+O(1)$ and
$\sum(T_i-S_i)x_i/i^2=D_S+O(1)$, gives
$$
 (P+2c^2)D\ge (2p+2c-1)H-0.1269J+gD_S-O(1).
$$
Finally put $k=0.01,\ h=0.2$. The tangent for $w(d_i)$ at
$q=\sqrt{k+gS_i}/(hi)$ gives
$$
 (k+gS_i)d_i/i^2\ge 2h\sqrt{k+gS_i}/i-h^2w(d_i).
$$
Since $\sqrt k=0.1$ and $\sqrt{k+g}=0.42$, summing gives
$kD+gD_S\ge0.128J-O(1)$. Consequently
$$
 (P+2c^2+k)D\ge (2p+2c-1)H+0.0011J-O(1),
 \qquad D\ge\frac{41100}{28019}H-O(1).
$$
If $B_i/i^2\le b_0$ throughout the interval for some fixed positive
$b_0$, partial summation gives $D\le2b_0 H+O(1)$. The upper endpoint
costs at most $b_0$ and the lower endpoint is nonpositive.
Taking any $b_0<20550/28019$ proves the second claim.

## Evidence and limitation

Run `python -B order_check.py` with Python 3.9 or later in this
directory. It checks the constant comparisons with exact rationals
and compares an inversion counter to direct counting through 1,000
rises. At 1,000, 10,000 and 50,000 rises the respective counts are
74,918, 7,571,661 and 177,485,361. The last ratio $I_N/N^2$ is
about 0.071. These examples give no reason to assume it tends to zero.
Both arguments are written proofs without Lean verification.
