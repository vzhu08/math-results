# Exactly one rare increasing event with controlled false certificates

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe the weighted pivot estimate and its sharp clause-width consequence are new.
See the [dated comparison](../../PRIOR-WORK.md#one-rare-increasing-event).

Jeff Kahn's problem, recorded as [Conjecture 5.5.2 in Gladkov's
2025 dissertation](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=122),
asks whether the probability of exactly one of a family of rare
increasing events is at most $1/e+o(1)$. The underlying measure is a
finite product of Bernoulli laws. No bound on the sum of the event
probabilities is assumed.

## Bound

Fix deterministic coordinates and discard impossible labels. Assume
each remaining increasing event $A_i$ has probability $a_i\in(0,1)$.
Write $S_i$ for the event that only $i$ occurs, $s_i=\Pr(S_i)$,
$S=\sum_i s_i$, $d$ for the probability of no label, and
$L_i=\log(1/a_i)$. For input biases $p_j$ put

$$
w_j=\frac{p_j\log(1/p_j)}{1-p_j},\qquad
W_i=\max_{x:\,\text{no label at }x}
   \ \sum_{j:\,A_i(x+e_j)=1,\ x_j=0}w_j.
$$

The sum uses only flips from zero. With $E_i$ exponentially distributed
at rate $L_i$, we have

$$
\boxed{\quad
\sum_i s_i\frac{L_i}{L_i+W_i}
\ \le\ \sum_i s_i\,\mathbb E(1+E_i)^{-W_i}
\ \le\ -d\log d.
\quad} \tag{1}
$$

In particular if $W_i\le r$ and $a_i\le\varepsilon<1$ then

$$
S\le\left(1+\frac r{\log(1/\varepsilon)}\right)(-d\log d)
 \le\frac{1+r/\log(1/\varepsilon)}{e}.
$$

This gives the conjectured asymptotic for $r=o(\log(1/\varepsilon))$.
Independent events of probability $1/k$ with $k$ labels attain
$1/e$ in the limit. The same example with probability $\lambda/k$
gives equality in the limiting curve at $d=e^{-\lambda}$.

A monotone CNF of width at most $r$ has at most $r$ such flips. Any
one failed clause must contain them all, and $w_j\le1$. This includes
arbitrarily long conjunctions and also a union of at most $r$
conjunctions, by distribution. Conversely a bound of $r$ flips
at **all** false points yields a width-$r$ representation by taking
one clause on the zeros of each maximal false point. In (1) it is
enough to check points avoiding all labels. The weighted version
also permits many pivots of very small bias.

## Independent marks

Fix $T>1$ and a finite grid $1=t_0<\cdots<t_m=T$. Start with
independent bits of biases $p_j^T$. Process the intervals $[u,v]$
of the grid from high to low and the coordinates within each
interval in a fixed order. For each such cell draw an independent
Poisson count of mean

$$
h_j(u,v)=\log\frac{1-p_j^v}{1-p_j^u}
=\int_u^v \frac{\lambda_j}{\exp(\lambda_j t)-1}\,dt
\le w_j\log(v/u),\qquad \lambda_j=\log(1/p_j).
$$

The last inequality uses that $(e^x-1)/x$ is increasing on $x>0$.
A positive count sets bit $j$ to one permanently. With **all** marks
used, the vector at grid time $u$ has independent biases $p_j^u$
by telescoping. Relative to the final vector $X$ at time 1 the
conditional law at $u$ is independent thinning with retention
$p_j^{u-1}$. Write $X(u)$ for this full process.

Now form a transcript. If the initial vector has a label, stop.
Otherwise keep a baseline made from revealed cells only. Defer a
cell, without looking at its count, if adding that bit to the
baseline would activate any label. Assign the cell to one such
label by a fixed rule. In all other cases reveal the cell and
update the baseline. It continues to avoid every label.

Given any completed transcript the deferred counts are independent
with their original distributions. Each decision used only the
initial vector and counts already revealed. A mark in a deferred
cell forces its assigned label in $X$, by monotonicity. Conversely
if all deferred counts vanish then $X$ equals the final baseline.
If the sum of their means is $H$, the conditional probabilities
of no label and exactly one deferred **mark** are $b=e^{-H}$ and
$Hb=-b\log b$. On stopped transcripts set both probabilities to
zero, using $b=0$. Jensen's inequality therefore gives

$$
\Pr(\text{completed transcript with one deferred mark})
\le -d\log d. \tag{2}
$$

## Charging multiplicities only after the first mark

On $S_i$ with a completed transcript there must be a first positive
deferred cell. It is assigned to $i$. Until this cell all earlier
deferred counts were zero, so the first cell also gives the first
label of the full process. Write $V$ for its interval's high endpoint.

Condition on the transcript, this first positive cell, and $S_i$,
on cases of positive probability. Later cells assigned to other
labels have to be zero. Among cells assigned to $i$, the remaining
condition that no other label is activated is decreasing in the
later counts. The first cell already forces $i$ and its exact
positive count is immaterial. Thus the conditional probability
that all later $i$-counts vanish is at least their unconditioned
zero probability. This follows directly since the all-zero vector
satisfies any nonempty decreasing condition. A Poisson count of
mean $h>0$, given positive, is one with probability
$h/(e^h-1)\ge e^{-h}$.

Every coordinate assigned to $i$ is an upward pivot for $i$ at
the final baseline. Its bit stayed zero because any further
attempt to set it would also have been deferred. For the first
cell and all later cells assigned to $i$, the sum of the means
is therefore at most $W_i\log V$, by summing the integral bound
coordinate by coordinate from 1 to $V$. Conditional on this
case the chance of exactly one deferred mark is at least $V^{-W_i}$.
It follows from (2) that

$$
\sum_i s_i\,\mathbb E[\mathbf1_{\rm completed}\,V^{-W_i}\mid S_i]
\le -d\log d, \tag{3}
$$

with the integrand zero on stopped transcripts and zero-mass
labels omitted.

## The law of the first activation

At any grid point $u$, the full process has reached a label by
time $u$ on $S_i$ precisely if $A_i(X(u))$ holds. Use
[directed thinning](THINNING.md) with the decreasing test that all
other labels are absent in the final vector. It gives

$$
\Pr(A_i(X(u))\mid S_i)\le a_i^{u-1}=\Pr(1+E_i\ge u).
$$

Thus conditional on $S_i$ the largest grid point with a label
is stochastically at most the largest grid point at most $1+E_i$
(capped at $T$). The integrand of (3) is a decreasing function of
that grid point, taking the inverse $W_i$ power of its successor,
or zero at $T$. Replacing the point by the exponential comparison
therefore gives a lower bound. Let the mesh tend to zero and
$T\to\infty$. Bounded convergence gives the second inequality in
(1). The first follows from $(1+x)^{-W_i}\ge e^{-W_i x}$.

## Relation to exposure arguments

[Fox, Kwan and Sauermann, Lemma 3.4](https://arxiv.org/pdf/1905.12142#page=9)
use a singleton-monomial reduction for a nonnegative polynomial.
For labels that are individual conjunctions on iid small-bias
bits, counting the true labels is directly a polynomial problem.
Grouping many monomials under one label need not be polynomial
with nonnegative coefficients. Here deferred bits forcing the
same label may all succeed together. The clock estimate controls
that cost relative to the actual probability of uniqueness.

The argument gives no uniform small error for a threshold with
many pivots of moderate bias. It leaves the general conjecture open.
