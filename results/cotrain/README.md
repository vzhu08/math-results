# Co-training halfspaces from a low-rank pair law

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

**Proposed solution to the relaxation in §3.2.** Two observations can
share an unobserved group as well as a label. We use their joint
probabilities to simulate a learner without identifying any groups.
[Blum and Mansour (2017)](https://proceedings.mlr.press/v65/blum17a.html)
earlier weakened independence under different assumptions.
We believe the positive semidefinite alternative with the
[optimal passive label order](LABELS.md) is new, with moderate confidence.
See [the scope comparison](../../PRIOR-WORK.md#co-training-from-low-rank-pairs).

## Claim

[Blum and Balcan, COLT 2007, sections 3 and 3.2](https://home.ttic.edu/~avrim/Papers/openproblems.pdf)
ask, in the final alternative, for a nontrivial weakening of independence
given the label for efficient co-training of linear separators.

Each observation is a pair $(X,Z)$ of points with a common binary label
$Y=f(X)=f(Z)\in\{-1,1\}$, for a single unknown affine halfspace. Use the
usual finite-input model of $d$ rational coordinates with at most $b$ bits
per point. Observations are independent draws from one law. Fix an integer $k\ge 4$. Assume
**either** of the following, without telling the learner which.

1. $X,Z$ are independent given $Y$, even with different marginals.
2. The matrix $P_{xz}=\Pr(X=x,Z=z)$ is symmetric positive semidefinite
   of rank at most $k$.

There is a polynomial time algorithm returning one affine halfspace with
error at most $\epsilon$ on both coordinates simultaneously, meaning the
probability of either mistake is at most $\epsilon$, with probability at
least $1-\delta$. For $0<\epsilon,\delta\le1/4$ it uses

$$
 O\big((k\log(1/\epsilon)+\log(1/\delta))/\epsilon\big)
$$

random labeled pairs. Unlabeled data and time are polynomial in
$d,b,1/\epsilon,1/\delta$ for fixed $k$. No margin, balance, list of
components or lower bound on nonzero eigenvalues is required. This meets
the polynomial label budget of §3, even for a constant-size cover.
[Localized packing](LABELS.md) improves the bound to the optimal order
$O((k+\log(1/\delta))/\epsilon)$ in the worst case for dimension at least
$k$. Here the labels are ordinary independent random examples.

For instance, draw a latent state among four, then draw both points
independently from its distribution. The four distributions can have
disjoint supports, two on each side of a hyperplane. The matrix is the
sum of four positive rank-one forms. Given only the label, cross-block
pairs have zero probability despite positive product mass. Thus no
positive multiple of the conditional product law is dominated. The
hidden component can be perfectly shared between views.

## Statistical query primitive

Use the polynomial time statistical query (SQ) learner for halfspaces
of [Blum, Frieze, Kannan and Vempala](https://www.math.cmu.edu/~af1p/Texfiles/learn.pdf).
Unlabeled access is free in this reduction. At accuracy $\eta$ and
confidence $1-\delta/8$ take a known inverse-polynomial lower bound
$0<\tau\le 1$ on the tolerated additive error of its bounded queries.
A query in $[-1,1]$ is $a(x)+q(x)Y$, with $|a|,|q|\le1$, by taking
the half-sum and half-difference. The first mean is directly estimable.
The learner need only predict. We make the output proper separately.
[A derivation with explicit tolerances](SQ.md) verifies this primitive
even for replies chosen adaptively using the history so far.

All simulations below are capped at the learner's polynomial time and
query bounds, also on incorrect guesses. Ignore failed runs and malformed
predictors. At evaluation use the same time cap and a default sign.
Use fresh pairs for estimates. By Hoeffding and a union bound, every
empirical estimate can meet its stated tolerance with joint failure
probability at most $\delta/8$ since the total count and the ranges and
reciprocal tolerances below are polynomial. This includes adaptive
queries by conditioning on earlier draws. Use rational grids and sufficient
precision throughout, splitting
the estimation error between sampling and rounding. Queries may be
clipped to range. Use independent learner coins and unlabeled draws for
each simulation.
For the analysis, follow one path that chooses the nearest true guesses
at each fork. Couple it to a learner with an always valid adaptive oracle.
Correct invalid replies online in this comparison process only, using
the true mean whenever the next reply is outside tolerance. If a cap
terminates the simulation early, continue the comparison with true
means. The comparison uses no future randomness. When the estimates
are accurate the designated replies below need no correction, except
in the dummy simulation where the first invalid reply itself supplies
a witness. Thus the SQ failure allowances apply unconditionally.

## Simulating labels with the pair form

In case 2 use $B(u,v)=E[u(X)v(Z)]$. Quotient by its nullspace.
The resulting Euclidean space has dimension at most $k$. Bounded
queries have norm at most one. The label functional is
$L(q)=E[q(X)Y]=B(q,f)$ and $\|f\|_B=1$. Thus a small residual in
this observable norm directly bounds error in the label statistic.

Set $r=\tau/16$ and $M=\lceil(4/r)^{2k}\rceil$. Keep a list of
pivot queries $u_i$, initially empty. For each $q$, try all vectors
$c$ with entries in $[-M,M]$ on a grid of spacing at most $r/(2k)$
including the endpoints. Estimate

$$
 B(v,v),\qquad v=q-\sum c_i u_i
$$

within $r^2/4$ from products on fresh pairs, bounded by $(1+kM)^2$.
If some estimate is at most $3r^2$, use that vector. Then
$\|v\|_B\le 2r$. Approximate $L(q)$ by the same combination of
guessed $L(u_i)$, each guessed within $r/(kM)$. The error is at most
$3r$. Otherwise insert $q$ as a pivot and branch over a grid in
$[-1,1]$ of mesh at most $r/(kM)$ for its label statistic. Use this
guess directly. Cap the number of pivots at $k$. Estimate $E[a]$
within $\tau/4$.

Here and throughout, grids have the smallest integer number of equal
subintervals attaining the stated spacing. Every insertion has distance
greater than $r$ from the preceding span. Indeed, inductively the
volume of $j$ previous pivots is at least $r^j$ by Gram–Schmidt.
The projection of $q$ has norm at most one. Each coefficient in this
basis has absolute value at most $r^{-j}$ by replacing that column
in the volume formula and using Hadamard's inequality. If the distance
were at most $r$, gridding the projection adds at most $r/2$ in norm,
and the estimated square would be at most $(9/4+1/4)r^2$. This also
covers the empty list. Thus the cap never kills the designated path.
Branching occurs only $k$ times on each path, so the list is polynomial.
It includes, except for the budgeted failure, a predictor of first-view
error at most $\eta$.

## Including arbitrary independent views

Run this second list construction regardless of the promise. Simulate
the learner on $Z$, trying mean labels $m$ on a grid in $[-1,1]$ of
mesh $\tau/8$. Answer with $E[a(Z)+m q(Z)]$ within $\tau/8$.
Keep all outputs as second-view predictors. Also save each $q$ queried.

On the path with $|m-EY|\le\tau/8$, either all answers are valid,
or at the first invalid query $g$ we have
$|\operatorname{Cov}(g(Z),Y)|>\tau/2$. In the former case one
output suffices, subject to the SQ failure budget. In the latter case
both classes occur. Write $E[g(Z)\mid Y]=a_0+b_0Y$. The covariance is
$b_0\operatorname{Var}Y$, hence $|b_0|>\tau/2$. In case 1,

$$
 E[q(X)g(Z)]=a_0 E[q(X)]+b_0 E[q(X)Y].
$$

For each saved $g$, try $a',b'$ on grids in $[-1,1]$ of mesh
$\tau^2/128$, keeping $|b'|\ge\tau/4$. Simulate the first-view learner
with label statistic estimated from $q(X)(g(Z)-a')/b'$. At the nearest
guesses the bias is at most $2(\tau^2/128)/(\tau/4)=\tau/16$.
Use sampling error $\tau/4$ for this statistic and for the unlabeled
part. Keep all outputs as first-view predictors. Condition on the completed
second-view transcript to designate the first bad query, if present,
and the closest two guesses. Use fresh learner randomness and samples
for that first-view simulation. Thus in either case
we have a good predictor on some designated coordinate. Three SQ
failure budgets suffice, one per simulation type.

## Proper output and removal of the dimension from the label count

Put $s=\epsilon/256$. Pick a polynomial $n$ such that with probability
at least $1-\delta/8$ every affine separator consistent on $n$ fresh
pairs with their true labels errs on either coordinate with probability
at most $s$. Use the usual realizable VC bound with dimension $d+1$
on each marginal at error $s/2$ and failure $\delta/16$. Set
$\eta=\delta/(8n)$ above. Give each pair in this independent sample
one pseudo-label using the candidate on its designated coordinate.
Fit a single separator to both points per pair by linear programming,
skipping infeasible fits. Strict separation is possible on finite
realizable samples by shifting the intercept slightly to resolve
boundary ties and scaling to unit functional margin. A designated
good candidate makes no errors here except with probability $n\eta$.
Thus the resulting list contains a proper separator of joint error at
most $s$.

Write $D(h)=\Pr(h(X)\ne h(Z))$ and $d(h,g)$ for the probability
of a disagreement on either coordinate. On a fresh sample estimate
all these quantities within $s$, with failure at most $\delta/8$.
Keep candidates of estimated $D$ at most $2s$, including the good one.
Greedily retain a candidate unless it is at estimated distance at most
$32s$ from an earlier representative. Some representative has joint
error at most $34s$. Distinct representatives have distance $>31s$.

In case 1 each surviving $h$ is within first-view error $D(h)$ of
a Boolean map of $Y$. Indeed in each class with positive-prediction probabilities $p,t$
on the two views the disagreement $p(1-t)+(1-p)t$ is at least
$\min(p,1-p)$. Two survivors with the same map have first-view distance
at most $6s$, and joint distance at most $12s$ by adding both agreement
errors. There are at most four representatives.

In case 2 write $R(u,u)=E[u(X)^2]-B(u,u)=E[(u(X)-u(Z))^2]/2$.
This is a nonnegative quadratic form with $R(h,h)=2D(h)$.
By equal marginals, $E[(h(X)-g(X))^2]\ge 2d(h,g)$. Consequently

$$
 B(h-g,h-g)\ge 2d(h,g)-4(D(h)+D(g))>38s
$$

for distinct representatives. Volume packing of the unit ball gives
at most $(1+2/\sqrt{38s})^k$ representatives.

Finally use fresh random labeled pairs. Minimize empirical joint error
over the representatives. Chernoff bounds at threshold $\epsilon/2$
separate the good one of error at most $34s<\epsilon/4$ from all of
error above $\epsilon$ within the displayed label budget and failure
$\delta/8$. Use the stated upper bound on list size and abort on
overflow or an empty list. The eight failure allowances sum to $\delta$.

## Proof status and reproducibility

Codex agents found the problem, developed the proofs and tests and drafted
the Lean lemmas under Vincent Zhu's research direction. Separate AI reviews
supported the main argument, the sharp label bound and the query primitive.
These are written proofs without human peer review.

Run `python -B check.py` with Python 3.12 and assertions enabled.
Expected output is 256 query bounds, 65536 predictor pairs, 16 sign maps,
256 transfers. The checks use integer arithmetic on small distributions.
They test the inequalities and the product identity. They do not implement
the entire learner.

Run `lake build` here with the supplied toolchain and package file.
[PairLaw.query and PairLaw.packing](AstraLive/Solution.lean) check
the arithmetic for the total query error and the separation estimate.
In the first lemma take Q and L to be the residual's squared norm
and label statistic. Positivity follows by subtracting a multiple of
the unit target. In the second, e and b are the marginal and pair
squared distances. The probability arguments, simulation and complexity
bounds remain outside these formal statements. The sandboxed Comparator
accepted both declarations with Lean 4.36.0, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and axioms
`propext`, `Classical.choice`, `Quot.sound`.
