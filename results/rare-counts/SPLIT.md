# A larger range of input multiplicities by recursive splitting

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Keep the setting of [the count limit theorem](READ-K.md). In particular
the indicators are arbitrary functions of independent inputs, and each
input is read by at most $k$ labels. Let $L=\log(1/\epsilon)$ where
$\epsilon$ bounds all label probabilities. Put

$$ B=kL,\qquad W=\log B,\qquad \xi=W^2\log W/L. $$

We prove the following strengthening as $\epsilon\to0$ and $\xi\to0$.
For example $\log k=o(\sqrt{L/\log L})$ suffices.
There is no restriction on the total mean $\lambda$.

- The probability of exactly one label is at most $e^{-1}+O(\xi)$.
  If $d$ is the probability of zero labels, it is also at most
  $-d\log d+O(\xi\log(1/\xi))$.
- Every subsequential limit of the count on
  $\{0,1,2,\ldots\}\cup\{\infty\}$ assigns either all mass to infinity
  or has a compound Poisson law conditional on being finite.
  In particular every tight limit is compound Poisson.

We cannot drop a reuse condition altogether for arbitrary indicators.
Partition a uniform input into $m$ equiprobable values and test the
values separately. There is always exactly one success at
$k=m=1/\epsilon$. These events are outside the increasing case.

## A polynomial cost for the projection

In (2) of [the earlier proof](READ-K.md) replace $2^k$ by $4k^2$.
Use the same marking probabilities $W_D$, assigning every nonempty
set $D$ to one of its labels. Let $v_i$ denote the vector of probabilities
assigned to $i$, and take $p=1+1/k$. In the deletion identity for one
martingale step $j$ there are at most $2^k$ entries. Hölder's inequality
in each assigned group costs at most $2^{k(1-1/p)}\le2$. Hence

$$
 |\Delta_j W_\varnothing|^2\le4k\sum_{i\in K_j}\|\Delta_j v_i\|_p^2.
$$

For a vector martingale $V$ with nonnegative entries and $1<p\le2$,

$$
 (p-1)\sum_j\mathbb E\|\Delta_j V\|_p^2
 \le \mathbb E\|V_{\rm final}\|_p^2 .
$$

Indeed at a positive vector $x$, half the second derivative of
$\|x+th\|_p^2$ at zero is at least
$(p-1)\|x\|_p^{2-p}\sum_l x_l^{p-2}h_l^2\ge(p-1)\|h\|_p^2$.
The omitted term is a nonnegative square times $2-p$, and the last
inequality is Hölder. Integrate on each step, take conditional
expectations to cancel the linear term and sum. Add a positive
constant vector and pass to the limit for zeros. This is the usual
uniform convexity estimate. The final projected $v_i$ has $\ell^1$
norm bounded by the projected success probability, proving the improvement.

## A split with a controlled mean on each side

It suffices for now to treat $\lambda\le10k\log L$.
At a node of our recursion let $\mu$ denote its current total mean.
All new events will be subsets of the old ones using the same inputs.
Stop if $\mu\le B^{-3}$. Otherwise there is a set $X$ of inputs with
the following properties for $q_i=\Pr(I_i=1\mid X)$ at this node.

1. Labels whose inputs are entirely in $X$ have total mean at least
   $\mu/(200k)$.
2. $\sum_i \mathbb E[q_i\mathbf1_{\{q_i\ge\sqrt\epsilon\}}]\le\mu/2$.

To see this, select labels independently with probability $\theta=1/(100k)$
and take the union of their input sets. Each input is included with
probability at most $k\theta$. The selected mean has expectation
$\theta\mu$ and variance at most $\epsilon\theta\mu$, so the first
condition holds with probability tending to one, uniformly at these nodes.

For an event of current mass $a>0$ let $\nu$ be the product law
conditioned on this event and $\pi$ the original product law.
The average over the random choice of $X$ satisfies

$$
 \mathbb E_X {\rm KL}(\nu_X\Vert\pi_X)
 \le k\theta\,{\rm KL}(\nu\Vert\pi)= k\theta\log(1/a),
$$

where subscripts indicate marginals. Use the entropy chain rule in
one fixed order. Each retained term is bounded by the term conditioning
on the entire preceding list, by convexity and the product reference
measure. Average over the inclusion of each coordinate.
For a fixed set $X$ the projected divergence multiplied by $a$ is
$\mathbb E[q\log(q/a)-q+a]$. Its integrand is nonnegative and is at
least $q\log(1/a)/3$ when $q\ge\sqrt\epsilon$ for large $L$, since
$a\le\epsilon$. Hence the expectation of the sum in condition 2
is at most $3k\theta\mu$. Markov's inequality proves existence.

## Two nearly independent counts

Write $\rho=B^{400}$, $\nu_0=B^{-40}$ and
$R=\lfloor L/(1600W)\rfloor$. Use one of the $R$ adjacent intervals
$[\delta,\tau]$ with endpoints $\sqrt\epsilon\,\rho^j$,
$0\le j\le R$. Thus $\tau\le\epsilon^{1/4}$. Given the chosen $X$,
the two children keep respectively the events

$$
 I_i\mathbf1_{\{q_i\ge\tau\}},\qquad I_i\mathbf1_{\{q_i<\delta\}}.
$$

Denote these children by $A,C$ and their counts by $N_A,N_C$.
They remain random on the original product. The selection uses only
the original inputs of each label. The mean of $A$ is between
$\mu/(200k)$ and $\mu/2$. The mean of $C$ is between $\mu/2$ and
$\mu-\mu/(200k)$.

Uniformly for $z,w\in[0,1]$,

$$
 |\mathbb E[z^{N_A}w^{N_C}]-\mathbb E z^{N_A}\,\mathbb E w^{N_C}|
 \le B^{-90}. \tag{7}
$$

Indeed apply the covariance part of (4) of [the earlier proof](READ-K.md)
without the discarded-label term. The two generating variables may differ,
as only the bound by one is used on the frequent side. Use the projection
constant $4k^2$ just established, $M=10k\log L\le 10 B$,
$\epsilon/\tau\le1/\rho$, $\delta/\tau=1/\rho$ and
$\delta\le e^{-L/4}$. The resulting bound is

$$
 2k\sqrt{\delta M}
 +2k\sqrt{M(\delta+k/\rho+k/\sqrt{\rho})}
 \le B^{-90}
$$

for large $L$. In particular (7) controls zero probabilities. It
controls the two probabilities of one hit in one child and none in
the other to error at most $\nu_0$, by differencing at zero and
$B^{-45}$ in the corresponding variable. The higher-degree terms
after division cost at most $B^{-45}$ in each generating function.

## Losing few successful outcomes

A small expected number of discarded labels is unnecessary for this
argument. Fix a finite list of $z\in[0,1)$, including zero. Track the
statistics $b_z=1-\mathbb E z^N$ and $s=\Pr(N=1)$. For each statistic
$P$ define the decreasing function $h(t)$ as follows.

- For $P=b_z$, use the probability of a marked success with $q_i\ge t$,
  marking each success independently with probability $1-z$.
- For $P=s$, use the probability of a unique success in the whole
  node whose label has $q_i\ge t$.

For each statistic put $J(t)=1+\log((P+\nu_0)/(h(t)+\nu_0))$. This
is nondecreasing between 1 and $1+\log(1+1/\nu_0)$. For a list of
$m$ statistics, summing increments of $\log J$ gives one common
interval with

$$
 J(\delta)\ge e^{-\omega}J(\tau),\qquad
 \omega=m\log(1+\log(1+1/\nu_0))/R.
$$

Write $a=e^{-\omega}$. Rearranging,

$$
 h(\delta)+\nu_0\le
 e^{1-a}(P+\nu_0)^{1-a}(h(\tau)+\nu_0)^a.
$$

For $P=b_z$ put $d_z=\mathbb E z^N$. The probability counted by $P$
outside $h(\delta)$ is at most the chance of no mark in $A$ and
at least one in $C$. This is at most $d_{z,A}b_{z,C}+\nu_0$ by (7).
Also $h(\tau)=b_{z,A}$. For $P=s$, the two corresponding upper
bounds on $P-h(\delta)$ and $h(\tau)$ are $d_{0,A}s_C+\nu_0$ and
$s_A d_{0,C}+\nu_0$.

Divide by $(P+\nu_0)^{1-a}$, using
$(P-h(\delta))/(P+\nu_0)^{1-a}\le(P-h(\delta))^a$.
By subadditivity of the power $a$ this gives

$$
 \begin{aligned}
 b_z^a &\le e^{1-a} b_{z,A}^a+d_{z,A}^a b_{z,C}^a+10\nu_0^a,\\
 s^a &\le e^{1-a}s_A^a d_{0,C}^a+d_{0,A}^a s_C^a+10\nu_0^a.
 \end{aligned} \tag{8}
$$

For either statistic $d_z\le d_{z,A} d_{z,C}+\nu_0$ since deleting
successes can only raise the generating function.

## Combining the leaves

There are at most $n_*=O(B^5)$ leaves. Indeed the sum of leaf
means is at most $\lambda$, each non-root leaf has mean greater than
$B^{-3}/(200k)$, and the tree is finite since the mean contracts.
Every path goes to $A$ at most $D=O(W)$ times since each such step
at least halves the mean. Let stars denote the statistics for a sum
of **independent** counts, one with the law of each leaf.

First $d_z\le d_z^*+n_*\nu_0$ by induction. This bound applies
to every subtree. In (8) we may therefore replace all child
$d_z^a$ by their independent-leaf counterparts at extra cost at
most $4(n_*\nu_0)^a$ per internal vertex, since the original
$b_z,s$ are at most one. Expand the two linear recursions. Each
error is multiplied by at most $e^{(1-a)D}$. The leaf terms, without
the exponential factors, are $a$-powers of nonnegative numbers
summing to $b_z^*$ or $s^*$ respectively. For the first statistic
order the leaves with $A$ before $C$ and count the first marked
leaf. For the second count which leaf supplies the sole success.
Hence in either case

$$
 P^a\le e^{(1-a)D}
 \big[n_*^{1-a}(P^*)^a+14 n_*(n_*\nu_0)^a\big].
$$

Here $1-a=O_m(W\log W/L)$ and eventually $a\ge3/4$. The accumulated
additive error is $O_m(B^{-10})$ and the multiplicative cost is
$1+O_m(\xi)$. Raising to $1/a$ on a bounded interval gives

$$
 |d_z-d_z^*|=O_m(\xi),\qquad s\le s^*+O_m(\xi). \tag{9}
$$

Replace the independent leaf counts by compound Poisson variables
as in the [first argument](READ-K.md). The total variation cost is
at most $B^{-3}\lambda=O(B^{-2})$. The resulting zero and one
probabilities are $e^{-t}$ and at most $te^{-t}$ for the total
jump rate $t$. Taking only the test $z=0$ proves the claimed bounds
by (9) and continuity of $-x\log x$ with modulus $O(h\log(1/h))$.

## Limits, including escape of mass

If $\lambda>10k\log L$ the standard estimate (5) in
[the first argument](READ-K.md) at $e^{-1/k}$ gives
$\Pr(N\le j)\le e^{j/k} L^{-10(1-1/e)}$ for fixed $j$. This
also gives both bounds above in this regime.

For any subsequence with positive limiting mass on finite counts,
we are eventually in the other regime. Take a countable dense list
of tests in $[0,1)$ starting with zero. By (9) for each finite list,
a diagonal choice gives compound Poisson approximations with vanishing
generating function error at every listed point. If their total
rates tend to infinity along a further subsequence then the generating
functions tend to zero for $z<1$, impossible. Pass to a further
subsequence with total rate tending to $t<\infty$ and rate at each
positive integer $j$ tending to $t_j$. Then $\sum_j t_j\le t$,
and for every listed $z$ the limit is

$$
 \exp(-t+\textstyle\sum_{j\ge1} t_j z^j).
$$

Indeed the tail above index $J$ in the positive series is bounded
by the total rate times $z^J$. This determines the finite part
of the limiting law by continuity and uniqueness of the power
series. Its mass is $\exp(-t+\sum_j t_j)$ and after normalization
it is compound Poisson. This completes the proof.

We believe the recursive growth and limit result is new.
See the [dated comparison](../../PRIOR-WORK.md#recursive-splitting-of-rare-indicators).
