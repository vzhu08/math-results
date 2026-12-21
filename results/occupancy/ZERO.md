# A zero-free polydisc for unions of random sets

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
The [Lean proof](finite-disk/README.md) verifies finite nonvanishing and
the ratio bound (1), including the boundary. See the
[project page](README.md#verification) for the remaining scope.

Let $R_1,\ldots,R_n$ be independent random subsets of a finite label
set, of size at most $B\ge1$. Their laws may all differ. Let $D_i$
be the indicator that label $i$ occurs in no row. For every subset
$J$ of the labels define

$$
 Z_J(w)=\mathbb E\prod_{i\in J}(1+w_i D_i).
$$

If $|w_i|\le1/(100B)$ for all $i$, then **every $Z_J$ is nonzero**.
Moreover for $i\notin J$ the ratio

$$
 r_i(J)=\frac{\mathbb E[D_i\prod_{j\in J}(1+w_jD_j)]}{Z_J(w)}
 \quad\text{satisfies}\quad
 |r_i(J)|\le \prod_{t=1}^n(1-\Pr(i\in R_t)/2). \tag{1}
$$

## Proof

For a probability vector $(p_e)$ and complex numbers $c_e$ with
$|c_e-1|\le1/16$, write $z=\sum p_e c_e$ and, on a subset $H$,
$t=\sum_{e\in H}p_e c_e$, $u=\sum_{e\in H}p_e$. Then $|z|\ge15/16$
and $|t-uz|\le u/8$. In particular
$|(z-t)/z|\le 1-u/2$. This elementary contraction applies to
arbitrary subsets of the row outcomes.

Induct on $|J|$ simultaneously for every number of rows and all their
laws. At the empty set $Z=1$ and (1) follows by independence.
For the next size, nonvanishing follows first from
$Z_J/Z_{J\setminus\{j\}}=1+w_j r_j(J\setminus\{j\})$.
For any row value $e$, in the model omitting that row,

$$
 c_e=\frac{Z_{J\setminus e}}{Z_J}
 =\prod_{j\in J\cap e}(1+w_j r_j(J_j))^{-1}
$$

for smaller sets $J_j$ obtained by successive deletions. Thus

$$
 |c_e-1|\le (1-1/(100B))^{-B}-1\le1/99<1/16.
$$

The first bound follows by expanding the geometric series and
the second by Bernoulli's inequality.

In the full model, require $i$ absent in one row after another.
For the next row take $p_e$ its original probabilities and use
the preceding $c_e$ formed with all previous rows individually
conditioned to avoid $i$. Given row value $e$, all labels in
$J\cap e$ disappear from the product of vacancy factors. The
ratio of the weighted expectations after and before imposing this
next absence, including its ordinary probability, is therefore
$(z-t)/z$ for $H=\{e:i\in e\}$. The other rows remain independent
under the ordinary conditioning. If an imposed absence is impossible
the numerator in (1) is zero. Otherwise all conditioning steps
are defined by the nonvanishing already proved for this size of $J$.
Multiplying the contractions proves (1).

## Consequences

For $S=|\bigcup_t R_t|$,
$\mathbb E e^{zS}=e^{z|J|} Z_J(e^{-z}-1)$ when $J$ contains all
labels. Hence its logarithm is analytic on $|z|<1/(200B)$,
with the branch zero at zero. The same conclusion holds for
a countable alphabet and also for a Poisson number of iid rows.
First restrict to finite label sets. For Poisson mean $m$ use
$N$ independent slots, each empty except for an independent row
with probability $m/N$, and pass to the limit as $N\to\infty$.
There is local uniform convergence by exponential moment bounds
for $B$ times the number of sampled rows. Truncating the alphabet
uses the same domination. Hurwitz's theorem applies since the
value at zero is one.

In particular the disk size is independent of the number of labels,
the sample size and the distribution of a row. A separate estimate
of the size of the log generating function is needed for a
[variance-based normal approximation](RATE.md).

The order in $B$ for the disk cannot improve. One row which is
empty or contains all $B$ labels with equal probability gives
$(1+(1+w)^B)/2$ on the diagonal, with a root at $e^{i\pi/B}-1$.
We believe the uniform polydisc estimate is new. See the
[dated comparison](../../PRIOR-WORK.md#vacancy-polynomials).
