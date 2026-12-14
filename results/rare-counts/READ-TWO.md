# Rare indicators with at most two uses of each input

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Let $I_1,\ldots,I_n$ be indicators on a finite product of independent
inputs. Each input may enter at most two of the functions. No
monotonicity is required. Write
$a_i=\mathbb E I_i$, $\epsilon=\max a_i$, $\lambda=\sum_i a_i$,
$c_{ij}=\operatorname{Cov}(I_i,I_j)$ for $i\ne j$, and $N=\sum_i I_i$.
The inputs can be grouped into private inputs at each vertex and
independent blocks on unordered pairs. We give the proof for finite
input spaces. Approximation by finite partitions gives the same bounds
for measurable functions of finitely many independent random elements.

## A Poisson approximation of the vector

For each unordered pair take a Poisson variable of mean
$c_{ij}^+=\max(c_{ij},0)$. For each singleton take one of mean
$b_i^+$ where $b_i=a_i-\sum_{j\ne i}c_{ij}$. Use all these variables
independently. Let $Y_i$ be the sum of the variables whose index
contains $i$. Uniformly for $\lambda\le M$,

$$
 d_{\rm TV}(\mathcal L((I_i)_i),\mathcal L((Y_i)_i))
 = O_M(\epsilon^{1/1000}). \tag{1}
$$

The exponent is chosen for convenience. In particular $N$ is within
this error of $P+2Q$ with $P,Q$ independent Poisson. For the
exactly-one problem, if $d=\Pr(N=0)$, this gives

$$
 \Pr(N=1)\le -d\log d + O_M(\epsilon^{1/1000})
 \le e^{-1}+O_M(\epsilon^{1/1000}). \tag{2}
$$

Indeed, with total rates $B,C$ of singles and pairs, the comparison
law has masses $e^{-B-C}$ and $B e^{-B-C}$ at zero and one.
The rates stay bounded. Without a bound on $\lambda$, both inequalities
hold with error $o(1)$ as $\epsilon\to0$. For $\lambda\to\infty$ use
$\operatorname{Var} N\le 2\lambda$ below. Every sequence has a
subsequence in one of the two regimes. Independent rare singletons
realize the limiting curve. Independent rare duplicate pairs show
why the second Poisson variable is needed.

This gives [Kahn's conjectured bound](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=122)
under a restriction on reuse. Each label may have arbitrarily many
inputs and neighbors. For example one can test arbitrary sets of
incident edges at every vertex of a random graph with independent
edges.

## Orthogonal expansion

Let $f_{i,T}$ be the orthogonal component of $I_i$ on the set of
incident pair blocks with other endpoints in $T$, after integrating
out private inputs. Equivalently apply identity minus averaging
on each of those blocks and averaging on all others. These commuting
projections give $f_{i,\varnothing}=a_i$ and

$$
 \sum_T \|f_{i,T}\|_2^2\le a_i,\qquad
 c_{ij}=\mathbb E[f_{i,\{j\}}f_{j,\{i\}}].
$$

In particular
$\sum_{i<j}|c_{ij}|\le\lambda/2$ by $2xy\le x^2+y^2$, and
$\sum_{j\ne i}|c_{ij}|\le\sqrt{a_i\lambda}$ by Cauchy–Schwarz.
These prove the variance bound and bound the total rates.

For distinct indices $v_1,\ldots,v_r$, expand
$\mathbb E\prod_{a=1}^r I_{v_a}$. A block used just once integrates
to zero. Hence each surviving term corresponds to a simple graph
$G$ on the $r$ positions. Position $a$ uses exactly the set $T_a$
of labels at its neighbors. Taking absolute values, the term is at
most $\prod_a\|f_{v_a,T_a}\|_2$ by successive Cauchy–Schwarz in the
edge inputs. If $G$ is a matching plus isolates, the term is exactly
the product of the pair covariances and the isolated means.

## Summing all other graphs

Assume $\epsilon\le1$ and $M\ge1$. Write $h$ for the number of
vertices of degree at least two. If $h>0$, there is a set $J$ of
at least $h/8$ such vertices each with at least two neighbors outside
$J$. Indeed choose a random half by independent fair coins and
keep a chosen high-degree vertex when two designated neighbors were
both unchosen.

An isolate sums out at cost $\lambda$. For a nonisolated vertex $a$
of degree $d_a$, the squared norm of its array
$\|f_{v_a,T_a}\|_2$ over its own label and its neighbors' labels is
at most $d_a!\lambda$. Give the array value zero for any local
repetitions. This counts each unordered neighbor set $d_a!$ times.
With its own label fixed the same squared norm is at most
$d_a!\epsilon$.

First fix all labels in $J$. Relax global distinctness, retaining the
local zeros. Sum over the other nonisolated labels by Cauchy–Schwarz
in each label. Each such variable occurs in at least two arrays,
its own and one neighbor's. With more than two occurrences use
$\sum_x\prod_{\ell=1}^m t_\ell(x)\le\prod_\ell\|t_\ell\|_2$ for
$m\ge2$ and nonnegative entries. Each step replaces arrays containing
the variable by their partial Euclidean norms. Bound the arrays
at $J$ by $\sqrt{d_a!\epsilon}$ using the fixed own labels.
Each remaining label variable at $J$ still occurs at least twice
in the other arrays. Sum over them in the same way. The absolute
sum for $G$ is therefore at most

$$
 M^r\,r^{rh/2}\,\epsilon^{h/16}. \tag{3}
$$

The extra occurrence of a label of high degree is important. Paying
only for one high-degree vertex would give a weaker estimate when
$r$ grows.

## Generating functions in coefficient norm

Use the sum of absolute coefficient values in ordinary variables
$z_i$ as norm. Write $w_i=z_i-1$, whose norm is two. Compare
$\mathbb E\prod_i(1+w_i I_i)$ with the signed series

$$
 Z=\exp\left(\sum_i a_i w_i + \sum_{i<j} c_{ij}w_iw_j\right).
$$

The terms with no repeated label in the $w$ expansion of $Z$ are
exactly the matchings above. Terms with repetitions have total norm
$O_M(\sqrt\epsilon)$. To see this replace all weights by
$2a_i,4|c_{ij}|$ and regard the exponential series as independent
Poisson counts, times the exponential of the sum of these weights.
That sum is at most $4M$. The expected number of pairs of occurrences
sharing a label is at most
$\frac12\sum_i(2a_i+4\sum_{j\ne i}|c_{ij}|)^2=O_M(\sqrt\epsilon)$.

Here are details of truncation. Set $L=\log(1/\epsilon)$ and take
$R=\lfloor L/(64\log L)\rfloor$ for $L$ sufficiently large.
For fixed $r\le R$ and $h\ge1$ there are at most
$2^r 2^{rh}(r+1)^r$ graphs, by choosing the high-degree vertices,
their incident edges and a possible neighbor for every other vertex.
Multiply (3) by this number and $2^r/r!$ for ordered positions.
Using $(r+1)^r/r!\le e^{r+1}$, the bound is

$$
 e(4eM)^r \exp\{h(r\log2+(r/2)\log r-L/16)\}.
$$

Its sum for $1\le h\le r\le R$ is $O_M(e^{-L/32})$.

For any $u\ge0$, successive Cauchy–Schwarz in the independent
inputs gives
$\mathbb E(1+u)^N\le\prod_i(\mathbb E(1+u)^{2I_i})^{1/2}
\le\exp(\lambda(u+u^2/2))$.
The absolute matching series with $|w_i|=u$ has the same upper
bound. The contributions of $w$-degree greater than $R$ to either
coefficient norm are bounded, for $u=\sqrt R>2$, by

$$
 (2/u)^R\exp(M(u+u^2/2))
 =\exp(-(1/128+o(1))L).
$$

Together these estimates give norm error $O_M(\epsilon^{1/1000})$.

## Nonnegative rates

Rewriting $Z$ in ordinary variables, its constant is
$Z(0)=\exp(-\lambda+\sum_{i<j}c_{ij})\ge e^{-3M/2}$ and its
linear coefficients are $Z(0)b_i$. Nonnegativity of the true
probabilities gives $\sum_i b_i^-=O_M(\epsilon^{1/1000})$.

For completeness negative covariances have small total mass even
without monotonicity. Discard zero means and set
$q_{ij}=\mathbb E[I_i\mid X_{ij}]$ for the shared block. Relative
entropy of the joint law of the independent inputs given $I_i=1$
against their product law is $\log(1/a_i)$. It dominates the sum of
the corresponding marginal relative entropies by the chain rule.
With $h(t)=t\log t-t+1$, this yields
$\sum_{j\ne i}\mathbb E h(q_{ij}/a_i)\le\log(1/a_i)$.
Since $h(t)\ge (1-t)_+^2/2$, we have

$$
 \sum_{i,j\ne i} \mathbb E (a_i-q_{ij})_+^2
 \le 2\sum_i a_i^2\log(1/a_i)\le 2\lambda\epsilon L
$$

for small $\epsilon$. Apply Cauchy–Schwarz to the negative
contributions in $c_{ij}=\mathbb E[(q_{ij}-a_i)(q_{ji}-a_j)]$.
The squared positive parts sum to at most $\lambda$ by orthogonality.
Thus $\sum_{i<j}c_{ij}^-=O_M(\sqrt{\epsilon L})$.

Finally $Z=\exp(\sum b_i(z_i-1)+\sum_{i<j}c_{ij}(z_i z_j-1))$.
Replacing the rates by their positive parts changes the exponent
by $O_M(\epsilon^{1/1000})$ in coefficient norm. Exponentiation
is Lipschitz on a bounded ball in this submultiplicative norm by
the power series. This proves (1).

We believe this vector approximation is new. See the
[dated comparison](../../PRIOR-WORK.md#poisson-approximation-of-the-vector).
