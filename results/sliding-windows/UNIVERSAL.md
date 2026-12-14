# A universal comparison for sliding occupation counts

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe the universal comparison with factor 20 is new.
See the [dated comparison](../../PRIOR-WORK.md#uniform-window-gaps).

For every stationary finite irreducible reversible Markov chain
on $m\ge2$ states, with right gap $\gamma=1-\lambda_2$, the
projected count kernel of a length-$n$ window satisfies

$$
\boxed{\qquad \mathrm{Gap}(\widetilde P_n)
      \ \ge\ \frac{\gamma}{20mn}.\qquad}
\tag{1}
$$

Here $\widetilde P_n(k,l)$ is the conditional probability
of the next count being $l$ given that the present count is
$k$. The sequence of counts need not be Markov. Path reversal
gives reversibility of this kernel. Use gap 1 for a singleton.
The constant 20 improves 1080 in
[Xiang and Zhang, Theorem 1.2 and §8](https://arxiv.org/pdf/2609.27836v3#page=32).
Their upper examples still leave a factor tending to 20.

We use their excursion permutation and terminal reversal,
but avoid moving a window to an anchor. Instead, tilting the
stationary path by the square of a low-energy function changes
the endpoint law only a little. A martingale difference estimate
controls short windows. All estimates include periodic kernels.

## Normalization and two bounds on the window

Work on a two-sided stationary chain. Let $H_t$ be the same
function of counts in $X_t,\ldots,X_{t+n-1}$, centered and
normalized to variance 1. Put $\Delta_t=H_{t+1}-H_t$,
$D=\mathbb E\Delta_0^2/2$, $M=m/\gamma$, $x=n/M$,
$z=nMD$. We must show $z\ge1/20$. Assume $n\ge2$ as (1)
is immediate at $n=1$.

For $x\le1$ use the adjacent-block bound of
[Xiang and Zhang, Lemmas 3.1–3.2](https://arxiv.org/pdf/2609.27836v3#page=12),
$n^2D\ge(1-e^{-1})\min(1,n\gamma)/2$, which suffices.
For $x\ge1$ we will use

$$
1\le\left(\frac{(n+2/\gamma)^2}{4}+\frac2{\gamma^2}\right)D.
\tag{2}
$$

Let $h(i)=\mathbb E[H_0\mid X_0=i]$. For the past filtration
through time $i$, let $P_i^\partial$ denote the difference of
conditional expectations at times $i,i-1$. Put
$f_j=P_0^\partial H_{-j}$ in the Hilbert space of square-integrable
path functions. In particular $f_n=0$. Orthogonality, stationarity
and the Markov property give

$$
\begin{aligned}
1&=\|h\|^2+\sum_{j=1}^{n-1}\|f_j\|^2,\\
2D&=\|(I-P)h\|^2+\sum_{j=1}^n\|f_j-f_{j-1}\|^2,\\
\|f_0\|^2&=\|h\|^2-\|Ph\|^2
 \le (2/\gamma-1)\|(I-P)h\|^2 .
\end{aligned}
$$

Indeed the past projection of $\Delta_0$ through zero is
$(P-I)h(X_0)$, and the last inequality follows mode by mode.
Linearly interpolate from zero at $-k$ to $f_0$ with
$k=\max(1,\lceil2/\gamma-1\rceil)\le2/\gamma$. This costs at
most $\|(I-P)h\|^2$ in squared differences. The discrete
Dirichlet inequality on an interval of length $l=n+k$ has
first eigenvalue $4\sin^2(\pi/(2l))\ge8/l^2$ for $l\ge2$
by the sine basis and concavity on $[0,\pi/4]$. This and
$\|h\|^2\le2D/\gamma^2$ give (2).

## A weighted endpoint comparison

For state $v$ let $T_v$ be the entrance time, $H_v^*=\max_i
\mathbb E_i T_v$, and set
$w_v=(1-1/(3m\pi_v))_+$. The hitting estimate of
[Xiang and Zhang, Lemma 3.3](https://arxiv.org/pdf/2609.27836v3#page=13)
gives $H_v^*\le(\pi_v^{-1}+m-2)/\gamma$. Recall its proof.
The killed Green matrix has each entry bounded by its column
diagonal by first visits. The row sums are therefore at most
its trace. The largest killed eigenvalue is at most $1-\gamma\pi_v$
by applying the gap inequality to functions vanishing at $v$.
The rest are at most $1-\gamma$ by interlacing.
It follows that

$$
\pi w\ge2/3,\qquad
H_v^*+1\le (4-3w_v)M\quad(w_v>0),\qquad
w_v(H_v^*+1)\le4M/3.
\tag{3}
$$

We claim that $V_v=\mathrm{Var}(H_0\mid X_0=v)$ satisfies

$$
\sum_v\pi_v w_v V_v\ge 2/3-M\sqrt{2D}-2D/\gamma^2 .
\tag{4}
$$

To see this solve $(I-P)g=w-\pi w$. The oscillation of $g$
is at most $M$. Indeed put $Z=(I-P+\mathbf1\pi)^{-1}-\mathbf1\pi$.
Then $(Z_{jj}-Z_{ij})/\pi_j=\mathbb E_i T_j$ by the entrance
equations, and $\sum_j\pi_j\mathbb E_i T_j=\mathrm{tr}(Z)
\le(m-1)/\gamma$. Thus for $g=Z(w-\pi w)$, each $g_i$ differs
from the same constant by a negative weighted sum of
$w_j-\pi w$ with these weights. The oscillation bound follows
since $0\le w_j\le1$. Recenter so $|g|\le M/2$. Then

$$
\mathbb E[(w(X_0)-\pi w)H_0^2]
 =\mathbb E[g(X_0)(H_0^2-H_1^2)] .
$$

This uses stationarity and conditional independence given
$X_1$, with reversibility for the preceding state. The right
side has magnitude at most $M\sqrt{2D}$. Subtracting at most
$\|h\|^2$ proves (4).

## Deletion and complete excursions

Here are details so that the constants and cutoffs in the
comparison can be checked. Under $\mathbb P_v$, started at $v$,
split the future into independent return words based at $v$.
Each includes its initial $v$ but excludes its final return.
Let $Y^{(-i)}$ denote the function after deleting word $i$ and
reading the first $n$ letters of the remaining concatenation.
Efron–Stein in conditional-variance form gives

$$
V_v\le\sum_{i=0}^{n-1}\mathbb E_v(H_0-Y^{(-i)})^2=C_v+U_v ,
$$

where $C_v$ counts words completed by time $n$, and $U_v$
the single word strictly straddling time $n$, if any.
There is no factor two, since $Y^{(-i)}$ is measurable in
all coordinates other than $i$ and hence competes with the
conditional mean.

Let $L$ be the first return time. Move a marked complete
word to the front by cyclic permutation of all words up to
the mark. Neither count changes in this comparison, and
the product law is unchanged. Summing over the possible marks
as in [Xiang and Zhang, Lemma 7.2](https://arxiv.org/pdf/2609.27836v3#page=25)
gives

$$
C_v=\mathbb E_v\!\left[1_{\{L\le n\}}
  \left(\sum_{j=L}^n1_{\{X_j=v\}}\right)(H_L-H_0)^2\right].
$$

Reveal the entire post-return path at time zero and expose
the return word backwards from its final $v$. The reversed
return is a fresh stopped $v$-chain by reversibility. At step
$t\le L$ we know $H_{L-t}$ without knowing $L$, by counting
from the newly revealed letter into the already revealed future.

The stopped sum of adapted increments, cut off at the return,
has expected square bounded by $4(H_v^*+1)$ times their
expected sum of squares. To verify this, regard the return
letter as a final live state followed by certain killing,
starting at the first step after the initial $v$. The maximum
expected number of live letters is at most $B=H_v^*+1$.
For this substochastic matrix $Q$, start at zero and iterate
$u\mapsto a\mathbf1+(I-Q)^{-1}(u^2/(1+u))$ coordinatewise,
$a=1/(4B)$. Green row sums at most $B$ keep the increasing
iterates below $2a$. At the limit use the square identity
(5) of [STOPPED](STOPPED.md), with the partial sums as process.
The inequality still holds with the square at return restricted
to $L\le N$ and increments stopped at $L\wedge N$, by freezing
after $N$. Here $N$ may be known from the post-return path.

Apply this separately to every post-return visit at offset
$r=0,\ldots,n-1$ with cutoff $N=n-r$. Undo the reversal to get

$$
\pi_v C_v\le4(H_v^*+1)
 \,\mathbb E\!\left[\Delta_0^2\sum_{j=1}^n1_{\{X_j=v\}}\right].
$$

Indeed at phase $s=L-t$ of the return cycle the weight counts
post-return visits with $L+r\le n+s$, exactly all visits at
times $s+1,\ldots,s+n$. Multiplying the cycle sum by $\pi_v$
gives stationary expectation by partitioning according to the
last visit at or before zero. Thus

$$
\sum_v\pi_v w_v C_v\le (32/3)nMD.
\tag{5}
$$

## The unfinished word

If a word starts at $s=n-R<n$ and its next return is after
$n$, the deletion inserts $R$ letters from an independent
fresh $v$-chain. Use the reversed stationary past from
$X_0=v$ for that fresh word. Because $X_s=X_0$, the retained
prefix at times $0,\ldots,s-1$ has the same counts as at
$1,\ldots,s$. Hence, on this event, the joint comparison is
$(H_0,H_{1-R})$ in law. This is the terminal reversal in
[Xiang and Zhang, §7.4](https://arxiv.org/pdf/2609.27836v3#page=30).

Let $p_j=\max_{v,i} w_v\mathbb P_i(T_v>j)$. In the weighted
sum of terminal costs the increment $\Delta_{-j}$ occurs only
for $1\le j<R$, with $v=X_0$ absent at times $n-j,\ldots,n$
before the shift of origin. More precisely the last visit in
$[0,n]$ must be at $s=n-R<n-j$. After shifting the marked
edge to time zero we have $X_j=v$ and $v$ absent at
$n,\ldots,n+j$. Conditional on $X_0,\ldots,X_n$, its absence
at the remaining $j$ steps costs at most
$\mathbb P_{X_n}(T_v>j)$. The revealed value $X_j$ selects
at most one $v$. Minkowski's inequality over the event and
anchor, with weights $\pi_v w_v$, therefore yields

$$
\left(\sum_v\pi_v w_v U_v\right)^{1/2}
 \le \sqrt{2D}\sum_{j\ge1}\sqrt{p_j}.
$$

In fact this last sum is at most $8M$. For a fixed $v$ of
positive weight let $H=H_v^*$. For real $t\ge0$,
$S(t)=\mathbb E_i(T_v-t)_+$ satisfies
$S(t)\le H\mathbb P_i(T_v>t)$ by conditioning at $\lfloor t\rfloor$.
Since $S'(t)=-\mathbb P_i(T_v>t)$ almost everywhere,
$S(t)\le H e^{-t/H}$. By (3), $p_j\le\min(1,4M/(3j))$.
For $j\ge4M$ use also $4M\mathbb P_i(T_v>j)\le S(j-4M)$,
hence $p_j\le e^{1-j/(4M)}/3$. Taking the first bound up to
$4M$, then the second, gives a decreasing envelope. Integrating
its square root gives
$M(16/\sqrt3-4/3)<8M$. Thus

$$
\sum_v\pi_v w_v U_v\le128M^2D.
\tag{6}
$$

## Constants

For $x\ge1$, (2) implies $1\le z(x+2+3/x)/4$ since $m\ge2$.
If $z<1/20$ then first $x>75$ and on reinserting this $x>76$. But (4)–(6) imply

$$
\frac23\le
 z\left(\frac{32}3+\frac{128}x+\frac1{2x}\right)+\sqrt{2z/x}
 \ \le\ \frac1{20}\left(\frac{32}3+\frac{257}{152}\right)
           +\sqrt{\frac1{760}} <\frac23 .
$$

This proves (1). The same estimates show a lower limit of
$1/16$ for $mn\,\mathrm{Gap}(\widetilde P_n)/\gamma$ along
any sequence with $n\gamma/m\to\infty$. Neither bound gives
the exact finite-state infimum for $m\ge3$.
