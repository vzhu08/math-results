# A lower bound for excess halvings on an infinite random orbit

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#random-signs) · [Study index](../../VERIFY.md#december-15-studies) · [Rational comparison](CHARGING.md) · [Fresh entrances](ENTRANCE.md) · [Bounded real trajectories](TRAPS.md)

[Althöfer’s random-sign question](https://althofer.de/collatz-prizes.html) asks whether the chain reaches 1 almost surely from each positive odd start. The lower bound here restricts trajectories avoiding 1. It leaves that convergence question open. Related results give a [fixed-time probability bound](DEPTH.md) and [contraction for certain starting classes](ZERO.md). All three arguments are written.

At every step replace a positive odd $x$ by the odd part of $3x\pm1$,
choosing the sign independently and fairly. Stop at 1. Exactly one
choice gives one halving, the other at least two. Call the corresponding
baseline $k=1,2$ and count halvings beyond $k$ as excess. For fixed
start let $E(N)$ be cumulative excess in the first $N$ moves. Almost
surely on the event of never stopping, with natural logs,

$$
\liminf_{N\to\infty}
\frac{\log(2+E(N))}{(\log\log N)^2}\ge\frac1{2\log 2}.
$$

This means the exceptional set intersected with nonabsorption has
probability zero. No positive probability of nonabsorption is assumed.

## Blocks and a return estimate

At a block start write $x=s+2^d c$ with $s=\pm1$, $d\ge2$ and $c$
positive odd. Use independent fair baseline choices. Until their sum
first reaches $d-1$ or $d$, each choice multiplies the coefficient by
three and reduces the exponent by $k$. At that first time $T$, let
$r=d-\sum k$. The raw endpoint is $y=s+2^r 3^T c$. Divide by
$2^e$ to make it odd. Thus $e=0$ for $r=1$ and $e\ge1$ for $r=0$.
This is the total excess of the block. Begin again unless absorbed.
We have $(d-1)/2\le T\le d$. No earlier absorption is possible.

We use the mechanism of the December 12
[fast return lemma](https://github.com/1337isnot1337/solved-conjectures/blob/40a16837a082861ff01fd298eca79215671cfdaa/research/althofer-stochastic-collatz/deep-return.md).
That lemma stops the baseline sum at $d-2$ or $d-1$ for $d\ge3$.
For level $D\ge16$ and halving budget $W$, it bounds the probability
that **some** continuation reaches $\pm1\bmod 2^D$ by
$O((1+W)(D^{-1}+d^{-1/2}))$ uniformly in $c$. Its proof separates
possible first exit times by eliminating $c$ in two congruences and
uses the unimodal binomial mass bound for the exit time.

At any occurring block start, condition on its finite sign history.
The unused signs are still independent fair coins, as are the baseline
choices because at each step the two signs give different baselines.
The cited exit uses threshold $d-2$. If the residual exponent is one,
we are already at our endpoint. If it is two, take one more move and
charge its baseline separately from the terminal excess.
Hence, conditional on any block start, the probability that some
later block starts within $m\ge1$ moves after the endpoint, has depth
at least $D$, and uses at most $m$ excess from the raw endpoint
through that start is
$$
O(m/D+m/\sqrt d).
$$
Indeed the extra baseline costs at most two, the next $m$ moves cost
at most $2m$ in baselines, and the excess budget $m$ includes the
terminal excess exactly once. Take $W=2+3m$. Allow a continuation
of length zero and include the block starting at the endpoint.
For $d=2$ use the trivial bound.
The [separate budget estimate](https://github.com/1337isnot1337/solved-conjectures/blob/3c17583c42f61c4560e40ca913402882d5f591d0/research/althofer-stochastic-collatz/phase-budget.md)
controls the longest phases. We iterate the return estimate instead.

## Disjoint intervals at many scales

Number blocks by $i\ge1$, with depths $d_i$. Almost surely for all
large $i$ that occur, simultaneously at every dyadic integer
$m\le \sqrt{d_i}/i^6$, no such return occurs at level $i^6m$.
Indeed each conditional probability is $O(i^{-6})$. There are $O(i+1)$
scales since $x$ grows by at most a factor two per step and each
duration is at most the depth, so $d_i=O_x(2^i)$. Sum the probabilities
and apply Borel–Cantelli.

On such a path avoiding absorption let $R$ count starts through move
$N$, $B=2+R+E(N)$ and $P=B^{12}$. For all large $N$, consider any
completed block of depth $d\ge P^2$. Each later start through move $N$
within $u\le\sqrt d/P$ moves of its endpoint has depth at most
$P(u+1)$. Indeed round $\max(1,u,E(N))$ up to a dyadic integer
$m\le2B(u+1)$. Then $i^6m\le P(u+1)$ and $i^6m\le\sqrt d$ since
$u+1\le2\sqrt d/P$. The finitely many exceptional early depths are
eventually below $P^2$.

Fix $0<\alpha<1/2$. Consider a block of depth $d$ whose endpoint
has at least $\sqrt d/P$ subsequent steps available. When
$\log d/\log P$ exceeds a sufficiently large constant depending on
$\alpha$, use disjoint intervals $[L,P^4L]$ after its endpoint,
where $L$ ranges over powers of $P^5$ satisfying
$d^\alpha\le L$ and $P^4L\le\sqrt d/P$. Their number is at least
$c_\alpha\log d/\log P$ for a positive constant $c_\alpha$.

Use half-open blocks, assigning a shared boundary to the later block.
The block covering time $L$ ends by $L+P(L+1)$. Since
$L+P(L+1)+BL<P^2L$, some subsequent block starting before $P^2L$
has depth at least $L$. Choose it as a child. Its depth $d'$ is at
most $P(P^2L+1)\le 2P^3L$. Its endpoint and $\sqrt{d'}/P$ subsequent
steps fit strictly before $P^4L$, since
$P^2L+2P^3L+\sqrt{2P^3L}/P<P^4L$. All descendants stay in this
assigned interval, so different children have disjoint descendants.

Some block starting by $N/8$ has depth at least $N/(9B)$ by the
duration bound. Its depth is at most $\log_2(x_0+1)+N/8+2$ by the
growth bound, so it can serve as root. We need only consider $N$ with
$\log B\le(\log\log N)^3$. Set $X=\log(N/(9B))/\log P$. At generation
$j$ each depth logarithm divided by $\log P$ is at least $\alpha^j X$.
Iterate while this exceeds the fixed threshold and count the distinct
blocks in the last generation. Then
$$
\log B\ge\sum_j\log(c_\alpha\alpha^j X)
=\frac{(\log X)^2}{2\log(1/\alpha)}+O_\alpha(\log X).
$$
Here $\log X=\log\log N-O(\log\log\log N)$. Take a countable
sequence $\alpha\uparrow1/2$.

Finally each block has conditional probability at least $1/4$ of
positive excess. The baseline walk hits $d-2$ exactly with probability
at least $1/2$ by the two-term averaging recursion with initial values
$1,1/2$, and can then choose 2. Extend the indicators after absorption
with independent fair bits. For each indicator $Z$ the conditional
expectation of $e^{-\lambda Z}$ is at most
$(3+e^{-\lambda})/4$ for $\lambda>0$. For small positive $\lambda$,
multiplying this bound by $e^{\lambda/8}$ still gives less than one.
Iteration and Borel–Cantelli show that eventually at least one eighth
of completed blocks have positive excess on an infinite path, almost
surely. Thus $B=O(2+E(N))$ as required.

The lower bound grows faster than any power of $\log N$ but slower
than $N$. The actual excess could be larger. In particular the bound
does not offset the baseline drift $\log_2 3-3/2$ per move. A key
loss is that an exit spread over order $\sqrt d$ times only controls
returns for a small fraction of a length-$d$ block.

## Checking the return lemma

The terminal-block calculation was checked on all 13,776 terminal paths for $2\le d\le13$, both signs and positive odd
$c\le13$. The smallest observed probability of excess was $1/4$.
The following argument gives the general bound.

Write $h=d-2\ge1$. At exit time $j$, the unnormalized masses for
residual exponents two and one are respectively
$2^{-j}\binom j{h-j}$ and $2^{-j}\binom{j-1}{h-j}$. The latter
requires a final increment of two. The probability of an exact hit
is $2/3+(-1/2)^h/3$ by renewal, so each mass normalizes by a factor
at most four. Both distributions are unimodal by consecutive ratios,
and their largest atoms are $O(d^{-1/2})$ by the central binomial
bound since $j\ge h/2$.

Fix the residual exponent $a$. For a successful continuation of
$t$ moves using $w\le W$ halvings, clearing denominators in the
target congruence gives
$2^a3^{j+t}c\equiv A\pmod{2^{D+w}}$. The target contributes
$\pm2^w$, the initial sign contributes $-3^ts$, and each intervening
sign contributes at most $2^w3^{t-i}$ in absolute value at move $i$.
Thus $0<|A|\le2^{W+1}3^t$ since $v_2(A)=a$. For $W\le D/8$, compare
two successes at distance at most $D/4$ in exit time. Order them by
$q_i=j_i+t_i$ so $q_1\le q_2$. Then $3^{q_2-q_1}A_1-A_2$ is divisible
by $2^D$ and has size at most $2^{W+2}3^{W+D/4}<2^D$. It vanishes.
Hence $q_i-v_3(A_i)$ is common to both and lies between
$j_i-(W+1)/\log_2 3$ and $j_i+W$. Their exit times differ by at most
$2W+1$. In each interval of $\lfloor D/4\rfloor+1$ successive times
there are at most $2W+2$ successes. Summing the maximum conditional
mass on each interval of a partition costs at most the reciprocal
interval length plus twice the largest atom by unimodality.
This gives the cited bound for both exit types, including $t=0$.
For $W>D/8$ the bound is trivial.
