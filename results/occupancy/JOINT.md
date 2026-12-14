# Joint normal approximation for group occupancy counts

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Use the [group model and notation](FREQUENCIES.md). Fix $B$ and
$r\ge1$. Form the vector $Y$ consisting of **minus** the number
of distinct labels and the counts of labels occurring exactly
$1,\ldots,r$ times. A sign change of the first coordinate makes
no difference. Let $\Sigma=\operatorname{Cov}Y$ be positive
definite and $\tau=\sqrt{\lambda_{\min}(\Sigma)}$. For $Z$ standard
normal in dimension $d=r+1$, uniformly over convex Borel sets,

$$
 \boxed{\sup_A|\Pr(\Sigma^{-1/2}(Y-\mathbb EY)\in A)-\Pr(Z\in A)|
 \le C_{B,r}/\tau.}
 \tag{1}
$$

The same bound holds on any subspace after orthogonal projection,
using the smallest standard deviation **on that subspace** when
positive. Indeed the proof first gives uniform scalar estimates in
every unit direction. The row law can vary arbitrarily. Both fixed
and Poisson sample sizes are allowed. No joint lattice assumption
is needed. Even when $\Sigma$ is singular the projection statement
applies on its range.

Here are the changes to the [fixed-score proof](FREQUENCIES.md).
Write $X=f\cdot Y$, identifying a real unit vector $f$ with a
function on $0,\ldots,r$, extended by zero. All estimates will
be uniform on the unit sphere. Set $D=r+2$, $d_j=\Delta^j f(0)$,
$a=d_1$, $W=\sum_i w(\lambda_i)$ with the new weight

$$
 w(x)=
 \begin{cases}
 \sum_{j=2}^D x^j d_j^2 & 0<x\le1,\\
 e^{-x}\sum_{j=0}^r x^j f(j)^2 & x>1.
 \end{cases}
$$

The linear map $f\mapsto(d_2,\ldots,d_D)$ is invertible. Its
kernel would be affine on $0,\ldots,D$ and zero at both last
points. In particular $w(x)\ge c x^D$ on $(0,1]$.

## Uniform control beyond first order

We retain (2)–(5) of the fixed-score proof with this weight and
uniform constants. Formula (2) is exact and (5) is already uniform
by boundedness of the coefficient functionals. For each label,
the diagonal sum beyond first order is at most $Cw(x)$.
For $x>1$ use the Poisson second moment. For $x\le1$ subtract
$f(0)+aP_x$. At values $k\le D$ the residual is
$\sum_{j=2}^k\binom kj d_j$ by finite differences, and the squared
tail above $D$ costs $O(x^{D+1})$. Thus as before, by the row
size bound in (2), any subfamily costs at most $C$ times its
weight in squared norm beyond first order.

Suppose (3) fails. Choose a sequence with $\sum_{m\ge2}V_m=o(W)$.
Use again the weighted choice of a distinguished label and rows
conditioned to contain it, so (4) holds. Intensities in any compact
subinterval of $(0,\infty)$ still have vanishing weighted mass.
Include the score in the compact space of tuples in that argument.
At each point use the actual largest nonzero index of its score to
choose the order $m$. The finite subcover then works for varying
scores too.

### Near zero

At intensity $x=\lambda_i\le1$ choose $2\le m\le D$ with
$x^{m/2}|d_m|\ge\sqrt{w(x)/(D-1)}$. For every fixed $A>1$ and
$0\le y\le Ax$,

$$
 x^{m/2}|h_m(y)-d_m|\le C_A\sqrt{x w(x)}.
$$

Indeed $h_m(y)=\sum_{\ell\ge0}y^\ell d_{m+\ell}/\ell!$.
For $m+\ell\le D$ use $|d_{m+\ell}|\le
\sqrt{w(x)}x^{-(m+\ell)/2}$ and beyond that use
$|d_j|\le2^j$ and the lower bound on $w$. For sufficiently small
$x$ depending on $A$, all entries of intensity at most $Ax$ have
the same strict sign at this order and their sum over the intersection
including $i$, multiplied by $x^{m/2}/\sqrt{w(x)}$, has modulus
bounded below by an absolute positive constant depending only on $r$.

The remaining entries have small mean squared contribution on
this scale. For each $2\le m\le D$ the conditioned expectation
of the square of their scaled sum is at most

$$
 \frac B W\sum_j h_m(\lambda_j)^2
 \sum_{i:\lambda_i<\lambda_j/A}\lambda_{ij}^m
 \le \frac{B^2}{W A^{m-1}}\sum_j\lambda_j^m h_m(\lambda_j)^2
 \le C/A.
$$

Here we undid the conditioning and used the diagonal estimate.
Combining with (4) for these finitely many orders bounds the limiting
upper mass of this small interval by $C/A$. Since the intermediate
compact intervals have vanishing mass, letting $A$ increase proves
escape to infinity in weighted probability.

### At infinity

Discard labels below a common cutoff tending to infinity sufficiently
slowly. Their total weight is $o(W)$, so the remaining sum beyond first
order is still $o(W)$ by the triangle inequality in (2).
Diagonals on the remaining family have variance at least $c w(x)$,
since $\Pr(P_x\le r)=o(1)$ and the second moment is comparable to
$w(x)$. The total first order is at most
$B\sum_i\lambda_i h_1(\lambda_i)^2=o(W)$ by the exponential decay,
uniformly in $f$.

We show the covariance for distinct remaining labels is at least

$$
 -o(1)\,\frac{z}{\sqrt{xy}}\sqrt{w(x)w(y)},
 \qquad x=\lambda_i,\quad y=\lambda_j,\quad z=\lambda_{ij},
 \tag{2}
$$

uniformly as $\min(x,y)\to\infty$. For $z\le\min(x,y)/2$ integrate
the derivative of the joint expectation in the shared intensity from
zero to $z$. The derivative at $t$ is the joint expectation with each
$f$ replaced by $\Delta f$, by the generating function. It is bounded
by $C(1+x+y)^{2r} e^{-x-y+t}$ by the three independent Poisson counts.
Since $w(x)\ge e^{-x}$ and $t\le(x+y)/4$, this gives (2).

Otherwise write $\rho=z/\sqrt{xy}$ and $L=x+y-2z$.
The product of means is negligible on the scale in (2) by
exponential decay and $1/\rho\le2\sqrt{\max(x,y)/\min(x,y)}$.
In the joint expectation a term for $a,b$ hits exclusive to
the two labels and $c$ shared hits is

$$
 e^{-x-y+z} f(a+c)f(b+c)
 \frac{(x-z)^a(y-z)^b z^c}{a!b!c!}.
$$

The terms $a=b=0$ are nonnegative. Each remaining nonzero term
divided by $\sqrt{w(x)w(y)}$ has modulus at most

$$
 C e^{-L/2}(1+L)^{2r}\rho^c/\sqrt{\min(x,y)}.
$$

Use the two individual summands of $w$ at $a+c,b+c$.
Since $1/\rho\le2(1+L)$ this proves (2). Summing (2) costs $o(W)$
by Cauchy–Schwarz and $\sum_j\lambda_{ij}\le B\lambda_i$.
This contradicts small total variance on the remaining family and
proves the uniform lower bound beyond first order.

## Centering the separate tails

The argument for (7) in the fixed-score proof still works:
$x|h_1(x)-a|^2\le Cw(x)$ at $x\le1$ by the same Taylor expansion
using $d_2,\ldots,d_D$, and $x h_1(x)^2\le Cw(x)$ for $x>1$.
We need an exponential moment estimate that retains squared
coefficients. For rare labels use the following monotone scores
and corresponding weights, with $2\le j\le D$,

$$
 \mathbf1_{\{N\ge j\}}\quad (j<D),\qquad (N-D+1)_+\quad(j=D),
 \qquad v_j(x)=x^j.
$$

For frequent labels use $\mathbf1_{\{N\le j\}}$ for $0\le j\le r$
with $v_j(x)=e^{-x}x^j$. If $H$ sums one of these scores over its
label class and $V=\sum v_j(\lambda_i)$ over that class, then

$$
 \log\mathbb E e^{t(H-\mathbb EH)}\le C(1+t^2 V),\qquad |t|\le C_0,
 \tag{3}
$$

for each fixed $C_0$, with a constant also depending on $C_0$.

For a Poisson sample of mean $n$ this follows by Hölder in the
row-type counts and Taylor's inequality. The second moment of an
individual score times its exponential at $B C_0$ is $O(v_j(x))$
by the Poisson series. For fixed sampling, take $n\ge16$ and
compare either sign by monotonicity with the appropriate Poisson
mean $n\pm2\sqrt n$ as in the fixed-score proof. The same Poisson
estimate holds with $V$ replaced by $C(1+V)$, since for frequent
$x>\sqrt n$ the total tail cost stays bounded.

The mean in either Poisson comparison differs from the mean at $n$
by $O(\sqrt V+1)$. Indeed the derivative of a single Poisson mean
score with respect to its intensity is the expectation of its
forward difference. For rare labels this costs in total
$C\sum x^j/\sqrt n=O(\sqrt V)$ after varying the intensity, since
$V\le Bn$. For frequent $x\le\sqrt n$ the analogous cost is
$C\sum x v_j(x)/\sqrt n=O(\sqrt V)$ by Cauchy–Schwarz and
$\sum x^2 v_j(x)\le C Bn$. The remaining labels cost $O(1)$.
Thus centering the fixed sample at the Poisson mean at $n$ gives
(3) by $|t|\sqrt V\le1+t^2V$. Applying Jensen at both signs of
$1/\sqrt{1+V}$ (take $C_0\ge1$) shows the fixed mean also differs
by $O(\sqrt V+1)$, proving (3).

On rare labels expand $f(N)-f(0)-aN$ in the displayed scores.
The coefficient at $j$ is $\Delta f(j-1)-a$, including $D$ since
the increments are constant from there on. By finite differences
it is a combination of $d_2,\ldots,d_j$. On frequent labels expand
$f(N)$ in lower tails with coefficients $f(j)-f(j+1)$. In both
expansions the sum of squared coefficients times their weights
is at most $Cw(x)$ on each label. Combining (3) at the respective
scaled arguments by Hölder, together with the rare linear part,
proves (8) of the fixed-score proof **uniformly**. Its analytic
disk was already uniform for scores bounded by one.

## From directions to convex sets

Write $U=\Sigma^{-1/2}(Y-\mathbb EY)$ and assume $\tau\ge1$.
For real unit $v$, the log characteristic function of $v\cdot U$
has coefficient of order $m\ge3$ bounded by $C^m\tau^{2-m}$.
Indeed use the analytic disk, (8) and Borel–Carathéodory followed
by Cauchy's estimate as in [the scalar argument](RATE.md) in the
unit direction of $\Sigma^{-1/2}v$. Multiply by
$\|\Sigma^{-1/2}v\|^m$ and use that the unscaled scalar variance
is $\|\Sigma^{-1/2}v\|^{-2}$.

These coefficients are homogeneous polynomials in $v$. Real
polarization bounds the associated multilinear forms on unit
vectors by the same estimate times $m^m/m!\le e^m$ (expand the
signed sums of $m$ arguments). Splitting into real and imaginary
parts costs at most another $2^m$. Consequently on the complex
ball $\|z\|\le c\tau$ the characteristic function equals

$$
 \exp(-z\cdot z/2+R(z)),\qquad |R(z)|\le C\|z\|^3/\tau
 \le \|z\|^2/8
$$

by analytic continuation from zero, using the bilinear dot product.
The functions are entire before taking logarithms by the sample
size bound. For real $\|t\|\le c\tau/2$, the difference from the
Gaussian characteristic function and each derivative through
order $d+1$ are bounded by

$$
 C_d(1+\|t\|)^3 e^{-c'\|t\|^2}/\tau.
$$

Use Cauchy's inequalities on a fixed small complex polydisc around
$t$ and $|e^R-1|\le|R|e^{|R|}$.

Convolve both laws with a probability density $T^d K(Tx)$,
$T=c\tau/2$, where $K$ is Schwartz with smooth Fourier transform
supported in the unit ball (square the modulus of an inverse
transform of a smooth bump in the half ball and normalize).
The convolved densities differ by at most
$C(1+\|x\|)^{-d-1}/\tau$ by Fourier inversion and integration by
parts $d+1$ times in a largest coordinate. Thus their total
variation distance is $O(1/\tau)$.

For detail on removing the smoothing, take a cube $Q$ of radius
$C_1/T$ in maximum norm with kernel mass $p\ge3/4$. For an upper
discrepancy on $A$, test the smoothed laws on $A+Q$.
At each shift in $Q$ the translated test contains $A$ and lies in
$A+2Q$. For a lower discrepancy use the erosion by $Q$ instead,
between the erosion by $2Q$ and $A$ after these shifts. Gaussian
mass changes by at most $C_d/T$ under these operations: add or
erode one coordinate segment at a time and condition on the other
coordinates, using interval sections and bounded one-dimensional
density. One can use closed convex sets for the upper bound and
open convex sets for the lower bound, since Gaussian boundaries
are null, including lower-dimensional convex sets. The erosion by
a closed cube of an open convex set is open. Outside the central
cube each signed discrepancy is bounded below by minus the original
convex distance $\Delta$. Thus $(2p-1)\Delta\le C/\tau$, proving
(1). For subspaces the same proof uses only the lifted unit
directions and the covariance restricted to the subspace.

We believe this joint result is new. See the
[dated comparison](../../PRIOR-WORK.md#joint-occupancy-approximation).
