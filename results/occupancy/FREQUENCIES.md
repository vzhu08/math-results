# Counts at specified frequencies in group samples

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Take iid random subsets of a countable alphabet, each of size at most
a fixed $B$. Let $N_i$ be the number of sampled rows containing label
$i$. Use $n$ rows or an independent Poisson number of rows of mean $n$.
The single-row law can change with $n$. Fix a nonzero real function $f$
on the nonnegative integers with finite support. Put

$$
 X=\sum_i(f(N_i)-f(0)),\qquad \sigma^2=\operatorname{Var} X.
$$

Only labels actually seen contribute. For $\sigma>0$,

$$
 \sup_x|\Pr((X-\mathbb EX)/\sigma\le x)-\Phi(x)|
 \le C_{B,f}/\sigma. \tag{1}
$$

Thus **any fixed linear combination** of the number of distinct labels
and the counts of labels seen once, twice, and so on up to any fixed
frequency has this bound. In particular (1) includes singleton counts.
For simple edges it applies to the number of vertices of any fixed
positive degree in the sampled multigraph, counting repeated edges.
For a single frequency the order in $\sigma$ is optimal by the jump
argument in [the distinct-label proof](RATE.md). The constant here
may depend on the whole function. We do not assert uniformity over
directions of a multivariate projection.

Write $r=\max\{j:f(j)\ne0\}$, $a=f(1)-f(0)$ and let $s$ be the first
integer $j\ge2$ with $f(j)\ne f(0)+aj$. Such $s$ exists since $f$ is
nonzero and finitely supported. Write $\lambda_i=np_i$ with
$p_i=\Pr(i\in R)$ for one row $R$, and put

$$
 w(x)=
 \begin{cases}x^s&0\le x\le1,\\
 e^{-x}x^r&x>1,\end{cases}
 \qquad W=\sum_i w(\lambda_i).
$$

The key is that $W$ measures the fluctuation after removing the linear
part on rare labels. For instance, singleton counts have $s=2$, even
when their expected number is much bigger than the variance. Constants
below may depend on $B,f$. We work with finite alphabets and positive
$p_i$. The final bound passes to the limit by truncation and domination
by a constant times the sample size, or directly by the same moment
and analytic estimates.

## A lower bound on Poisson variance beyond first order

Let $P_x$ have the Poisson law of mean $x$. Define

$$
 h_m(x)=\mathbb E\Delta^m f(P_x),\qquad
 \Delta f(j)=f(j+1)-f(j),\qquad
 \lambda_{ij}=n\Pr(i,j\in R).
$$

In the Poisson model $\operatorname{Var} X=\sum_{m\ge1} V_m$, where

$$
 V_m=\frac1{m!}\sum_{i,j}\lambda_{ij}^m h_m(\lambda_i)h_m(\lambda_j)
 =\frac{n^m}{m!}\mathbb E
 \left(\sum_{i\in R_1\cap\cdots\cap R_m}h_m(\lambda_i)\right)^2 .
 \tag{2}
$$

Indeed the joint probability generating function is

$$
 \exp(\lambda_i(u-1)+\lambda_j(v-1)+\lambda_{ij}(u-1)(v-1)).
$$

Expand the last exponential factor, discard the independent term and
apply the coefficient functional $g\mapsto\sum_{j=0}^r f(j)[u^j]g$
in each variable. This includes the diagonal $i=j$.

We claim

$$
 \sum_{m\ge2}V_m\ge c_{B,f} W. \tag{3}
$$

Suppose the ratio tends to zero along some sequence with $W>0$.
Choose $i$ with probability $w(\lambda_i)/W$ and then take independent
rows conditioned to contain $i$. For every fixed $m\ge2$,

$$
 \mathbb E\left[\frac{\lambda_i^m}{m!\,w(\lambda_i)}
 \left(\sum_{j\in R_1\cap\cdots\cap R_m}h_m(\lambda_j)\right)^2\right]
 \le B V_m/W\longrightarrow0.
 \tag{4}
$$

This follows by undoing the conditioning and counting at most $B$
choices in the intersection.

First, the chosen $\lambda_i$ escapes every compact interval in
$(0,\infty)$. To see this, put the intensities of the first row in
a tuple of length $B$, distinguished entry first, padding with $\infty$.
Set $h_m(\infty)=0$. On the compact space of tuples with first entry
in the interval and all others in $[0,\infty]$, each point has some
$m\ge2$ for which **every** subset sum of $h_m$ including the first
entry is nonzero. Indeed, for fixed finite $x$,

$$
 h_m(x)=(-1)^{m-r} e^{-x}\left(f(r)m^r/r!+O_x(m^{r-1})\right)
 \quad(m\to\infty)
$$

by the finite difference formula, exactly with zero error for $r=0$.
Take $m$ large enough to give all finite entries the same strict sign.
By continuity and a finite subcover, finitely many orders suffice
with a common positive lower bound for the absolute sums at the
selected order. The intersection always gives one such subset of the
first row. Apply (4) for those finitely many orders, using a common
sequence of conditioned rows.

Second, no mass can concentrate at zero. Take $m=s$, so $h_s(0)\ne0$.
Choose $\eta>0$ small and $L$ large so that on $[0,\eta]$ the values
have the same sign and magnitude at least $|h_s(0)|/2$, and above $L$
their magnitude is below $|h_s(0)|/(4B)$. For $0<\delta<\min(1,\eta)$
the probability that $\lambda_i\le\delta$ and some first-row entry
lies in $[\eta,L]$ is at most

$$
 \frac1W\sum_{j:\eta\le\lambda_j\le L}
 \sum_{i:\lambda_i\le\delta}\frac{w(\lambda_i)}{\lambda_i}\lambda_{ij}
 \le C_{\eta,L,B,f}\delta^{s-1}.
$$

Use $\sum_i\lambda_{ij}\le B\lambda_j$ and the positive infimum
of $w$ on the interval. Outside this event a small distinguished
entry forces the absolute sum in (4) at $s$ to be at least
$|h_s(0)|/4$. Since $\lambda_i^s/w(\lambda_i)=1$ there, the two
steps show $\lambda_i\to\infty$ in weighted probability.

Finally (2) and Cauchy–Schwarz bound the sum of orders at least
two on any subfamily by $B$ times the corresponding sum of diagonal
terms. Each diagonal sum is $O(w(x))$ at intensity $x$. For $x>1$
use $\mathbb E f(P_x)^2$. For $x\le1$ subtract $f(0)+aP_x$,
which does not affect orders at least two, and use the squared
error supported on $P_x\ge s$ (equivalently subtract the best
affine approximation, since the diagonal first order is $x h_1(x)^2$
and $\operatorname{Cov}(f(P_x),P_x)=x h_1(x)$).

Consequently we may discard all $x\le1$ at squared cost $o(W)$
in the direct sum of the spaces in (2). On $x>1$ replace $f$
by $f(r)\mathbf1_{\{r\}}$ at further squared cost $o(W)$ since
lower frequencies have second moment $o(w(x))$ at infinity.
The triangle inequality now says the count of exact $r$ on this
remaining family has sum of orders at least two equal to $o(W)$.

But for this count, put $b_i=e^{-\lambda_i}\lambda_i^r/r!$.
Its first order is at most
$B\sum_i\lambda_i b_i^2(r/\lambda_i-1)^2=o(W)$ on this family,
and its diagonal variance is asymptotic to $W/r!$. For distinct
labels the probability of both counts equalling $r$ is at least

$$
 b_i b_j e^{\lambda_{ij}}
 (1-\lambda_{ij}/\lambda_i)^r(1-\lambda_{ij}/\lambda_j)^r
$$

by requiring no shared row, with $0^0=1$. Thus the sum of negative
covariance magnitudes is at most

$$
 2r\sum_{i,j}\lambda_{ij} b_i b_j/\lambda_i
 \le 2rB\left(\sum_i b_i^2/\lambda_i\sum_j\lambda_j b_j^2\right)^{1/2}
 =o(W).
$$

The inequality uses Cauchy–Schwarz with weights $\lambda_{ij}$.
This contradicts the small total variance, proving (3).

## The fixed-sample correction

For $n\ge16$ and all $p_i\le1/4$,

$$
 \sigma^2_{\rm fixed}=\sum_{m\ge2}V_m+
 n\operatorname{Var}\left(\sum_{i\in R}h_1(\lambda_i)\right)+O(1).
 \tag{5}
$$

Here the bounded **additive** error is uniform over the row law.
To prove this put $x=\lambda_i(u-1)$, $y=\lambda_j(v-1)$,
$z=\lambda_{ij}(u-1)(v-1)$ and $G(t)=(1+t/n)^n$.
On $|u|=|v|=1/2$ we have

$$
 G(x+y+z)-G(x)G(y)-(e^{x+y+z}-e^{x+y})
 =-\frac{xy}{n}e^{x+y}+
 O\left(\frac{\lambda_i\lambda_j}{n^2}+\frac{\lambda_{ij}}n\right).
 \tag{6}
$$

For detail, along the segments $t=x+y+\theta z$ or
$t=\alpha x+\beta y$, $0\le\theta,\alpha,\beta\le1$,
$|1+t/n|\le1-c|t|/n$. Indeed it is a row generating function
with marginal probabilities $p_i,p_j$ and shared probability
$\theta\lambda_{ij}/n$, or disjoint outcomes of probabilities
$\alpha p_i,\beta p_j$. The chance of any hit is at least half
the sum of the marginals, and a hit has modulus at most $1/2$.
Also $|t|/n$ is at most twice that sum.

Uniformly there, for derivatives of orders zero through two,

$$
 G(t)=e^t(1-t^2/(2n))+O(n^{-2}).
$$

For $|t|\le n^{1/10}$ expand $n\log(1+t/n)$ through its quadratic
term. The remaining error after exponentiation is bounded by
$C e^{-c|t|}(|t|^3+|t|^4)/n^2$ for large $n$. For the derivatives
multiply $G$ by $1/(1+t/n)$ or $(1-1/n)/(1+t/n)^2$ and expand
these factors. For larger $|t|$ the exponential decay of the powers
$n,n-1,n-2$ suffices. Adjust constants for bounded $n$.
At $z=0$ the residual in (6) vanishes if either variable is zero
and its mixed derivative is $O(n^{-2})$ by this expansion. Integrate
in both variables. The derivative of $G(t)-e^t$ along the remaining
segment, with respect to $t$, is $O(1/n)$. This proves (6).

Taking the same coefficient functionals as in (2) costs a bounded
factor by Cauchy's formula. Sum using $\sum_i\lambda_i\le Bn$ and
$\sum_{ij}\lambda_{ij}\le B^2n$. The correction subtracts precisely
$(\sum_i\lambda_i h_1(\lambda_i))^2/n$ from $V_1$, proving (5).

## Exponential moments

Put $T=a\sum_{i:\lambda_i\le1}N_i$. In both sampling schemes

$$
 W+\operatorname{Var}T\le C(1+\sigma^2). \tag{7}
$$

Indeed (2), (3), (5) control $W$ and the variance of the sum over
all rows of their $h_1$ scores. In the Poisson case that variance
is $V_1$. To replace these scores by the rare linear part costs
at most

$$
 B\sum_i\lambda_i\left(h_1(\lambda_i)-
 a\mathbf1_{\{\lambda_i\le1\}}\right)^2\le C W
$$

in variance, by the row size bound. Here $h_1(x)=a+O(x^{s-1})$
at zero and is an exponential times a polynomial at infinity.
In fixed sampling discard the at most $4B$ labels with $p_i>1/4$
before applying (5). Their score is bounded, so the variance of
the remaining sum is at most $2\sigma^2+O(1)$. They cost $O(1)$
in $W$ and do not occur in $T$ for $n\ge16$. Smaller $n$ is trivial.

The centered log moment of $T$ at bounded real arguments is
$O(\operatorname{Var}T)$ by the bounded row scores, using the
compound Poisson formula in that case. Up to a deterministic
constant, $X-T$ is bounded in absolute value by a constant times

$$
 Y=\sum_{\lambda_i\le1}N_i\mathbf1_{\{N_i\ge s\}}
 +\sum_{\lambda_i>1}\mathbf1_{\{N_i\le r\}}.
$$

Each sum has log moment at a fixed positive argument at most
$C(1+W)$. For fixed sampling with $n\ge16$ dominate the increasing
first sum using a Poisson sample of mean $n+2\sqrt n$, the decreasing
second using mean $n-2\sqrt n$, at a bounded multiplicative cost on
the moments by Chebyshev and monotonicity. For Poisson sampling
use the given mean. Apply Hölder in the independent Poisson row-type
counts as in [the distinct-label argument](RATE.md), with exponent
$B$ for each label. On a rare label the log moment at the enlarged
argument is $O(\lambda_i^s)$ by the Poisson series. For
$1<\lambda_i\le\sqrt n$ the lower tail through $r$ is at most
$C e^{-\lambda_i}\lambda_i^r$ since the mean decreases by at most
two. For $\lambda_i>\sqrt n$ with $n\ge16$ the total cost is
$O(B\sqrt n\,e^{-\sqrt n/4})$ up to constants depending on $r$.
Bounded $n$ follows by the sample size bound, with at most $Bn$
frequent labels. By Jensen this also controls the mean of $Y$.
Combining with (7) by Cauchy–Schwarz shows

$$
 \log\mathbb E e^{t(X-\mathbb EX)}\le C(1+\sigma^2),\qquad |t|\le1.
 \tag{8}
$$

## The analytic disk

Here is the extension of the [label induction](ZERO.md) needed
for general scores. Allow independent rows of different laws.
Use factors $1+\delta g_j(N_j)$ where $|g_j|\le1$ are complex
and vanish above $r$. Write $Z_J$ for the expected product over $J$.
Simultaneously for all such functions, all $Z_J\ne0$ and the
absolute weighted expectation of any external $g_i$, divided by
$|Z_J|$, is at most

$$
 H=\sum_{m=0}^r \frac{2^m e^{m/2}}{m!}
 \sup_{x\ge0} x^m e^{-x/2}
$$

for $0<\delta\le1/(200BH)$. At $J$ empty this holds. For the
induction first obtain nonvanishing by adding one label. Fixing a
row at $e$ shifts each $g_j(k)$ to $g_j(k+1)$ for $j\in e\cap J$
in the model omitting that row. Compare with its unshifted product
expectation by deleting and reinserting each changed factor. Each
replacement is a ratio $(1+\delta u)/(1+\delta v)$ with
$|u|,|v|\le H$ by induction on the smaller set. Thus the resulting
ratio $c_e$ differs from one by at most
$(1+2\delta H/(1-\delta H))^B-1<1/16$.

For an external $i$, prescribe a pattern of hits and misses one
row at a time as in the vacancy proof. With hit probability $p_t$
in row $t$, a required miss costs at most $1-p_t/2$ in modulus,
a hit at most $2p_t$ by the same bound on $c_e$. The ordinary
conditional laws are still independent. For a pattern with $m$
hits the product of miss bounds is at most $e^{-(x-m)/2}$ where
$x=\sum_t p_t$. Sum the hit products over patterns to get at most
$(2x)^m/m!$. Summing through $r$ gives $H$ and closes the induction.

Take $\delta g_j(k)=e^{zf(k)}-1$ on a sufficiently small disk about
zero. The deterministic subtraction of $f(0)$ only multiplies by
a nonvanishing exponential. Poissonization and truncation pass by
Hurwitz as in the vacancy proof. Combining this disk with (8) and
the [smoothing argument](RATE.md) gives (1).

## Scope and comparison

[Barbour and Gnedin](https://arxiv.org/abs/0809.4387) and
[Barbour](https://arxiv.org/abs/0902.0879) treat small counts in
ordinary infinite urn schemes. See also the [uniform multinomial
bound](https://arxiv.org/abs/1202.0909). Our rows can include multiple
labels with arbitrary dependence inside a row. No regular variation
or lower bound on the variance as a fraction of the mean is assumed.
The lower bound (3) is by compactness and supplies no practical
numerical constant. A uniform estimate over changing scores and a
local limit theorem would require further work.

We believe this frequency-count extension is new. See the
[dated comparison](../../PRIOR-WORK.md#frequencies-in-groups).
