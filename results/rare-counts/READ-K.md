# A law of small numbers with bounded input multiplicity

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
The [Lean supplement](finite-blocks/README.md) verifies (2)–(4) on
finite alphabets. See the [project page](README.md#verification)
for the remaining scope.

We believe the classification of the count limits under bounded input reuse is new.
See the [dated comparison](../../PRIOR-WORK.md#limits-under-bounded-reuse).

Suppose $I_1,\dots,I_n$ are indicators of functions of independent
inputs. Each input is read by at most $k$ indicators. There is no
restriction on the number of inputs of one function, on the number of
other functions sharing one of its inputs, or on monotonicity. Put
$N=\sum I_i$, $a_i=\mathbb E I_i$, $\lambda=\sum a_i$ and
$\epsilon=\max_i a_i\to0$. We work with finite product spaces.
Finite partitions approximating each event on its own input set
extend the conclusions to measurable events on finite products.

## Results

1. For **fixed** $k$ and bounded $\lambda$, every subsequential limit
   of $N$ has law $\sum_{\ell=1}^k \ell P_\ell$ with the $P_\ell$
   independent Poisson variables. Equivalently the total variation
   distance to this class tends to zero. Every such limit occurs,
   by taking independent rare trials repeated $\ell$ times.
2. Write $d=\Pr(N=0)$ and $L=\log(1/\epsilon)$. For $L$ large and
   $1\le k\le (\log L)/(100\log\log L)$, with no bound on $\lambda$,

$$
 \Pr(N=1)\le -d\log d+O(L^{-1/(60k)})
 \le e^{-1}+O(L^{-1/(60k)}). \tag{1}
$$

Use $0\log0=0$. This gives the [Kahn conjecture](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=122)
in this range. The curve is sharp in the limit for independent
trials with $a_i=\lambda/n$. For two uses we also obtain a
[full vector approximation](READ-TWO.md) by a different argument.

We give the quantitative proof since uniformity is useful. Its
main step removes a block of inputs. Labels likely to occur given
this block supply one independent count. The others can be evaluated
with these inputs fixed. We must control dependence between the two
parts even when the first part selects which remaining inputs it uses.

## Two projection estimates

For any subcollection $U$ of the independent inputs and $0\le z\le1$,

$$
 \operatorname{Var}(\mathbb E[z^N\mid U])
 \le 2^k \sum_i\mathbb E[\Pr(I_i=1\mid U)^2]. \tag{2}
$$

To see this, mark each success independently with probability $1-z$.
Write $W_B$ for the probability, given all inputs, of marking precisely
the subset $B$ of labels. Thus $W_\varnothing=z^N$, with $0^0=1$.
Reveal the inputs of $U$ successively. For the martingale difference
$\Delta_j$ at input $j$ and its set $K_j$ of users,

$$
 \Delta_j W_\varnothing =
 - \sum_{\varnothing\ne B\subseteq K_j}\Delta_j W_B.
$$

Indeed the sum including the empty set is a difference for the
probability of marking nobody outside $K_j$, a function ignoring
input $j$. Squaring costs at most $2^k$ by Cauchy–Schwarz. Sum in
$j$ and use orthogonality for each $B$ to bound the result by
$2^k\sum_{B\ne\varnothing}\mathbb E[\mathbb E(W_B\mid U)^2]$.
Assign each nonempty $B$ to one of its elements. At each $i$ the sum
assigned to it is bounded by $\Pr(I_i=1\mid U)$ after projection.
Nonnegativity gives (2).

Also a sum of functions $b_i$ of their respective inputs satisfies

$$ \operatorname{Var}\sum_i b_i\le k\sum_i\operatorname{Var} b_i. \tag{3} $$

Apply Cauchy–Schwarz at each martingale step, where at most $k$
differences are nonzero. We use the standard orthogonal decomposition
of any function into components indexed by sets of input coordinates.
These are obtained by applying identity minus averaging on those
coordinates and averaging on the rest. Projection to $U$ retains
precisely the components supported inside $U$.

## Removing one block

Partition the inputs into a group $X$ and all remaining inputs $Y$.
Suppose the current means are at most $\alpha$, their sum at most
$M$. Choose $\alpha<\delta<\tau<1$. For each $X$, define
$q_i=\Pr(I_i=1\mid X)$. Call a label frequent if $q_i\ge\tau$ and
rare if $q_i\le\delta$. Denote the index sets by $A$ and $C$.
Ignore the intermediate labels at cost at most their total expected
count $m_0$ in the generating function on $[0,1]$.

Let $N_A,N_C$ be the corresponding counts. The variance over $X$ of
$\mathbb E[z^{N_C}\mid X]$ is at most $2^k\delta M$ by (2) applied
to the indicators $I_i\mathbf1_{\{i\in C\}}$. The selection of each
label uses only its own inputs in $X$. We claim

$$
 \left|\mathbb E z^N-\mathbb E z^{N_A}\,\mathbb E z^{N_C}\right|
 \le m_0+\sqrt{2^k\delta M}
   +\sqrt{2^k M\big(\delta+k\alpha/\tau+k\sqrt{\delta/\tau}\big)}.
 \tag{4}
$$

Given $X$, let $U$ be the set of $Y$ inputs used by any label in $A$.
The frequent count depends only on these. By conditioning on $U$ and
using (2) in the $Y$ product, the conditional covariance of the two
generating functions in absolute value is at most the square root of

$$
 2^k \sum_{i\in C}\mathbb E[\Pr(I_i=1\mid X,Y_U)^2\mid X].
$$

The constant components of the sum without $2^k$ cost at most
$\sum_{i\in C} q_i^2$, with expectation at most $\delta M$.
For the other components use the following accounting. At fixed $X$,
decompose $I_i\mathbf1_{\{i\in C\}}$ over the $Y$ coordinates.
For each nonempty support choose its first coordinate in a fixed
order. Give its squared norm to **each** label $j$ using this
coordinate. Write $b_{ij}(X)$ for the total given by $i$ to $j$ and
$B_j=\sum_i b_{ij}$. Every surviving nonconstant component has its
first coordinate in $U$, so is counted at least once in
$\sum_{j\in A}B_j$. Moreover

$$
 0\le b_{ij}\le\delta,\qquad
 \sum_j\mathbb E B_j\le kM,\qquad
 \operatorname{Var} B_j\le k\delta\,\mathbb E B_j.
$$

The first two facts follow by orthogonality and bounded multiplicity.
The last uses (3) because each $b_{ij}$ depends just on the $X$
inputs of $i$. Since $\Pr(j\in A)\le a_j/\tau$ with current means,
Cauchy–Schwarz applied to the centered $B_j$ gives

$$
 \mathbb E\sum_{j\in A} B_j
 \le \frac\alpha\tau\sum_j\mathbb E B_j
       +\sqrt{\sum_j\Pr(j\in A)\sum_j\operatorname{Var} B_j}
 \le kM\big(\alpha/\tau+\sqrt{\delta/\tau}\big).
$$

This is the needed estimate for the random choice of $U$. Jensen
and the variance bound over $X$ now give (4).

## Iteration and size of the summands

For $z\ge0$ successive Hölder inequalities in the independent inputs
with exponent $k$ give the standard bound

$$
 \mathbb E z^N\le\prod_i (1+a_i(z^k-1))^{1/k}
                \le \exp(\lambda(z^k-1)/k). \tag{5}
$$

For $\lambda>k\log L$, take $z=e^{-1/k}$. The probability of one
success is $O(L^{-(1-1/e)})$, sufficient for (1). Otherwise set
$M=2(\log L)^2$ and

$$
 r=\lceil L^{1/(12k)}\rceil,\qquad R=\lfloor L^{1/3}\rfloor,
 \qquad \rho=L^{32}.
$$

Divide the labels into $r$ colors by successively assigning the
next to a color of least current total mean. The final mean per
color is at most $\lambda/r+\epsilon$. Group the inputs by the
exact set of colors that use them. Ignore unused inputs. There are
at most $(r+1)^k\le L^{1/10}$ groups for large $L$, since
$k=o(\log L)$. Process these groups in any fixed order.

At a step let $X$ be the current group. Starting with
$\alpha=\epsilon$, choose
$\delta=\alpha\rho^j,\ \tau=\alpha\rho^{j+1}$
for some $1\le j\le R$. The intermediate intervals are disjoint,
so there is a choice with $m_0\le M/R$. At the next step use the
deterministic cap $\alpha\rho^{R+1}$ in place of $\alpha$. Even
after all steps the cap remains at most $e^{-L/2}$, since
$L^{1/10}(R+1)\log\rho=o(L)$. Thus (4) costs $O(M/R)$ at this step.

Extract the **unconditional** law of $N_A$ as an independent
summand. For the remaining family fix a single value of $X$ and
continue with the rare labels alone, setting all others to zero.
Here are the details allowing this choice.

- Each color's conditional rare mean $\sum_{i\in C,\ i\text{ of that color}}q_i$
  has variance at most $k\delta M$ by (3). Its expectation is at most
  the old mean of that color minus its mean contribution to $N_A$.
- The conditional rare generating function has variance at most
  $2^k\delta M$ at each point of a grid of mesh at most $L^{-3}$
  on $[0,1]$ with at most $2+L^3$ points.
- By Chebyshev's inequality and a union bound choose a value at
  which all these quantities are within $L^{-3}$ of their means.
  This is possible since $\delta\le e^{-L/2}$. The total rare mean
  increases by at most $rL^{-3}$ per step, so the cap $M$ used
  throughout holds by induction. Generating functions with means
  at most $M$ are $M$-Lipschitz on this interval. Fixing $X$ thus
  costs at most $(1+2M)L^{-3}$ in uniform error.

The reduced family still reads each remaining input at most $k$
times. At the end no nonzero indicator can remain since all inputs
are fixed and the final cap is below one. As the generating
functions have modulus at most one, errors add. We have approximated
$\mathbb E z^N$ uniformly on $[0,1]$ to $O(L^{-1/6})$ by the generating
function of a sum of independent nonnegative integer counts $V_b$.

The sum of the means of the extracted counts is at most
$\lambda+L^{1/10}rL^{-3}$ by the same color bookkeeping. At any step
a label not using $X$ cannot be frequent since its conditional
probability is at most $\alpha$. Thus the extracted count uses
at most $k$ colors, and

$$
 \max_b\mathbb E V_b\le k(\lambda/r+\epsilon+L^{1/10}L^{-3}).
$$

Replace each $V_b$ by the sum of a Poisson number of independent
positive marks, with Poisson mean $\Pr(V_b>0)$ and mark law
$\mathcal L(V_b\mid V_b>0)$. Ignore zero means. The total variation
cost is at most $\sum_b\Pr(V_b>0)^2$ by the elementary Bernoulli
versus Poisson bound. This is $O((\log L)^5/r)$.
Consequently a compound Poisson variable $Z$ with total jump
intensity at most $\lambda+o(1)$ satisfies

$$
 \sup_{0\le z\le1}|\mathbb E z^N-\mathbb E z^Z|
 =O(L^{-1/(30k)}), \tag{6}
$$

since $5\log\log L\le(\log L)/(20k)$ in the stated range.

## Reading the conclusions

Write $\eta=L^{-1/(30k)}$. The zero masses differ by $O(\eta)$.
Subtract the values of the generating functions at zero from their
values at $\sqrt\eta$ and divide by $\sqrt\eta$. Terms of degree
two and above cost at most $\sqrt\eta$ for each distribution. Thus
the masses at one differ by $O(\sqrt\eta)$. For a compound Poisson
law with total rate $t$ and unit jump rate $t_1$ the mass at one is
$t_1e^{-t}\le te^{-t}$. The function $-x\log x$ on $[0,1]$ has
modulus $O(h\log(1/h))$ for small increments $h$. This proves (1).

For fixed $k$ and bounded $\lambda$, take any converging subsequence
of the counts. The comparison laws in (6) have bounded means since
the replacements preserved the extracted means. Extract a further
subsequence on which each jump intensity converges. The sum of the
rates of jumps above $m$ is at most the mean divided by $m$, so
the limit is compound Poisson and has the same generating function
on $[0,1]$ as the limiting count. By (5) its log generating function
for real $z>1$ is at most $O(z^k)$, by truncation and passage to
the limit. A positive rate at any jump larger than $k$ would violate
this bound as $z\to\infty$. This proves the first assertion, since
tightness follows from bounded means and convergence of probability
laws on the nonnegative integers implies total variation convergence.

The proof also gives the fixed-$k$ conclusion with any fixed finite
set of marks on the labels. Count each type separately. Use a
product of generating variables in (2), marking a success of type
$j$ with probability $1-z_j$. Use a grid of size polynomial in $L$
in the fixed number of variables. All other estimates use total
counts. The resulting multivariate compound Poisson jumps have
total size at most $k$ by the same argument.
