# Optimal normal approximation for the number of distinct labels

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe the uniform inverse-standard-deviation rate for bounded groups is new.
See the [dated comparison](../../PRIOR-WORK.md#group-occupancy-rates).

Each observation is a random subset of a countable alphabet with
at most $B\ge1$ elements. Take $n$ independent observations from
a single law, or an independent Poisson number of observations of
any finite mean, again iid. Write $S$ for the number of distinct
labels observed and $\sigma^2=\operatorname{Var} S>0$. The law
and the bound $B$ can depend on the sample size. With an absolute
constant $C$,

$$
 \boxed{\sup_x\left|\Pr\{(S-\mathbb ES)/\sigma\le x\}-\Phi(x)\right|
 \le C B^2/\sigma.} \tag{1}
$$

For fixed $B$ this order is best possible. Chebyshev puts at least
$3/4$ of the mass within two standard deviations, so for $\sigma\ge1$
some atom has mass at least $c/\sigma$ and a continuous distribution
function misses at least half the jump. The optimal dependence on
$B$ is a separate question.

In particular the result gives a rate for vertex counts when the
rows are iid edges. See [Janson's Problem 6.9](https://arxiv.org/pdf/1702.06396#page=18),
[Eriksson](https://arxiv.org/abs/2501.09511v2) and the general central
limit theorem reported by [Evidence Press on 11 December 2026](https://www.evidencepress.org/releases/when-discoveries-come-in-groups/).
The last source identifies a rate as further work. Our argument
is based on a uniform zero-free disk and a bound for real exponential
moments on the scale of the **actual variance**.

## Real exponential moments

We prove for $|t|\le c/B$ with $c$ an absolute positive constant,

$$
 \log\mathbb E\exp(t(S-\mathbb ES))\le C(1+\sigma^2/B). \tag{2}
$$

It suffices to work on a finite alphabet by restricting the rows
and passing to the limit using $S\le B$ times the number of rows.

**Poisson sample.** The numbers of occurrences of the different
row types are independent Poisson variables. Each is used by at
most $B$ presence indicators. For any sum $F$ of presence indicators,
or any sum of absence indicators, Hölder in the row-type counts
gives, writing $X_i$ for its summands,

$$
 \mathbb E e^{t F}\le\prod_i(\mathbb E e^{Bt X_i})^{1/B}.
$$

Each summand of a given kind has nonnegative covariance with
every other, by Harris. The centered Bernoulli log moment at
$|Bt|\le1$ is at most $C (Bt)^2\operatorname{Var} X_i$ by Taylor's
inequality. This proves (2) for $S$.

**Fixed sample.** Write $p_i=\Pr(i\in R)$ for one row, $q_i=1-p_i$
and $c_{ij}=\operatorname{Cov}(\mathbf1_{\{i\in R\}},
\mathbf1_{\{j\in R\}})$. We may assume $n\ge16$ since otherwise
$S\le15B$. Call labels with $np_i\le1$ rare, all others frequent.
Let

$$
 A=\sum_{\rm rare}(np_i)^2,\qquad D=\sum_{\rm frequent}q_i^n.
$$

We first verify

$$
 A\le C\sigma^2,\qquad D\le C\sigma^2+2B,\qquad
 n\operatorname{Var} |R\cap\{\text{rare labels}\}|\le CB(\sigma^2+B). \tag{3}
$$

By expanding all joint vacancy probabilities,

$$
 \sigma^2=\sum_{a=1}^n\binom na
 \sum_{i,j} q_i^{n-a}q_j^{n-a} c_{ij}^a .
$$

Each inner sum is nonnegative by the Schur product theorem
(or the Gram representation by tensor powers). Here $0^0=1$.
Even orders are entrywise nonnegative. For a rare label its
second-order diagonal contribution is
$\binom n2 p_i^2 q_i^{2n-2}\ge c (np_i)^2$. For a frequent label
with $p_i\le1/2$ the sum of the even diagonals is

$$
 q_i^n\left(\frac{1+(1-2p_i)^n}{2}-q_i^n\right)
 \ge (1/2-e^{-1})q_i^n.
$$

At most $2B$ labels have $p_i>1/2$. This proves the first two
claims. The first-order term is $n$ times the variance of
$\sum_{i\in R}q_i^{n-1}$. The mean squared difference between this
row score and the rare count in a row, multiplied by $n$, is at most

$$
 B\left(\sum_{\rm rare}np_i(np_i)^2+
         \sum_{\rm frequent}np_i q_i^{2n-2}\right).
$$

Each frequent term is at most $C q_i^n$ since
$np_i q_i^{n-2}\le np_i e^{-(n-2)p_i}\le C$. The variance inequality
$\operatorname{Var}(X+Y)\le2\operatorname{Var} X+2\mathbb E Y^2$
now gives the last bound in (3).

Now write $S$ as the sum $T$ of the rare counts in all rows,
minus the number $V$ of repeat occurrences of rare labels, plus
the deterministic number of frequent labels minus the number $U$
of those missed. The centered log moment of $T$ for $|t|\le1/B$
is $O(1+\sigma^2/B)$ by independence, the row bound and (3).

To control repetitions, color the rows independently red or blue
with probability one half each. Let $J$ count red occurrences
of rare labels also present in blue. Given the sample, a label
of multiplicity $m\ge2$ contributes in expectation
$m(1-2^{1-m})/2\ge(m-1)/4$. Thus for $t\ge0$,
$\mathbb E e^{tV}\le\mathbb E e^{4tJ}$ by Jensen.
Given the colors and the blue rows, the red contributions are
independent and bounded by $B$. For $t\le1/B$ this gives

$$
 \mathbb E[e^{4tJ}\mid\text{colors and blue rows}]
 \le \exp\left(Ct\, n\sum_{\substack{i\ {\rm rare}\\i\ {\rm seen\ in\ blue}}}p_i\right).
$$

Bound the weighted sum times $n$ by summing
$\sum_{i\in R,\ {\rm rare}} np_i$ over the blue rows.
These independent scores are again bounded by $B$, and their
total mean is at most $A$. Hence $\log\mathbb E e^{tV}\le Ct A$.
Also $\mathbb E V\le A/2$ by counting repeated pairs. This proves
the centered bound for either sign.

For $U$, compare to a Poisson sample of mean $m=n-2\sqrt n$.
Its size is at most $n$ with probability at least $3/4$ by
Chebyshev. The exponential moment for positive $t$ of the fixed
sample's missed count is therefore at most $4/3$ times that for
the Poisson sample, by monotonicity in the number of observations.
For the latter, the Hölder estimate above gives log moment at most
$Ct\sum_{\rm frequent} e^{-mp_i}$ when $0\le t\le 1/B$.
For $p_i\le n^{-1/2}$ we have $e^{-mp_i}\le e^4 q_i^n$ by
$\log(1-p_i)\ge-p_i-2p_i^2$. The other labels contribute at most
$B\sqrt n\, e^{-\sqrt n+2}=O(B)$. Since $\mathbb E U=D$ this again
proves the centered estimate of both signs. Combining the three
parts by Hölder with exponent three proves (2).

## From the disk to the distribution function

By the [zero-free estimate](ZERO.md),
$F(z)=\log\mathbb E e^{z(S-\mathbb ES)}$ has an analytic branch
with $F(0)=0$ on $|z|<1/(200B)$. The triangle inequality and (2)
bound $\operatorname{Re} F$ by $C(1+\sigma^2/B)$ there, decreasing
the radius by an absolute factor if necessary. By the
Borel–Carathéodory inequality and Cauchy's estimates on smaller
concentric circles,

$$
 F(z)=\sigma^2 z^2/2+O((1+\sigma^2/B)B^3|z|^3),
 \qquad |z|\le c_1/B.
$$

Assume $\sigma\ge B^2$, since otherwise (1) is trivial. For
$|u|\le T=c_2\sigma/B^2$ the remainder at $z=iu/\sigma$ is at
most $C B^2 |u|^3/\sigma\le u^2/4$ with $c_2$ sufficiently small.
Thus the difference between the standardized characteristic
function and $e^{-u^2/2}$ is at most
$C B^2 |u|^3 e^{-u^2/4}/\sigma$. Esseen's smoothing inequality,
integrating this bound divided by $|u|$ on $[-T,T]$ and adding
$O(1/T)$, gives (1).

For clarity, the smoothing step uses only bounded density of
the normal law. Convolve the two distribution functions with
the density proportional to $(\sin x/x)^4$, rescaled to have
Fourier support $[-T,T]$. Fourier inversion bounds the convolved
distance by the stated integral times an absolute constant.
If the original distance is $\Delta$, evaluate the convolved
difference near a point of nearly maximal discrepancy, shifted
by $C_0/T$ in the direction of its sign. On the central interval
of kernel mass at least $3/4$ and radius $C_0/T$, monotonicity
and the bounded normal density give signed discrepancy at least
$\Delta-O(1/T)$ up to the chosen approximation error. The remaining
mass costs at most $\Delta/4$. Letting the approximation error
vanish proves the needed smoothing bound.
