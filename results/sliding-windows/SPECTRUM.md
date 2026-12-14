# Low eigenvalues at a fixed transition matrix

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the argument and supporting checks.
See the [main note](README.md) for the assumptions and scope.
We believe the [limiting count spectrum](../../PRIOR-WORK.md#fixed-window-spectrum)
is new for general fixed reversible chains.

Let $P$ be a fixed irreducible reversible matrix of transition
probabilities on $m\ge2$ letters, with stationary law $\pi$ and
period $p\in\{1,2\}$. Write $\widetilde P_n$ for the stationary
one-step projected kernel of length-$n$ occupation counts.
It is reversible by path reversal. We always use the right gap.
No Markov property of the observed process is assumed.

## Result

Take the eigenvalues $\lambda_1,\ldots,\lambda_r$ of $P$ strictly
between $-1$ and $1$, with multiplicity and in decreasing order,
where $r=m-p$. Assume $r>0$. For each fixed index in increasing
order, counting multiplicities, the eigenvalues of
$n(I-\widetilde P_n)$ converge to the corresponding members of

$$
\left\{\sum_{j=1}^r k_j\frac{1-\lambda_j}{1+\lambda_j}:
                    k\in\mathbb Z_{\ge0}^r\right\}.
\tag{1}
$$

In particular

$$
n\,\mathrm{Gap}(\widetilde P_n)
 \longrightarrow \frac{1-\lambda_1}{1+\lambda_1}.
$$

Here $\lambda_1$ denotes the top *nonconstant* eigenvalue.
For the excluded deterministic alternating chain the even-window
support is a singleton and the odd-window projection alternates.
The fixed-kernel order and the linear tests giving the upper
bound appear in [Xiang and Zhang, §8](https://arxiv.org/pdf/2609.27836v3#page=33).
We show that nonlinear tests cannot produce additional low
eigenvalues, including for sparse kernels. See
[EXPANSIONS](EXPANSIONS.md) for rates and the first two-state
correction. All limits here keep $P$ fixed.

## Coordinates and local probabilities

Take real orthonormal eigenfunctions $g_j$ in $L^2(\pi)$ for
these eigenvalues and write $g=(g_1,\ldots,g_r)$. Their
conditional means in each periodic class are zero. Set
$h=n^{-1/2}$ and

$$
x=h\sum_{t=0}^{n-1}g(X_t),\quad
\Sigma=\operatorname{diag}((1+\lambda_j)/(1-\lambda_j)).
$$

Use classes indexed modulo $p$, and write $\pi_s$ for the
stationary law conditioned on class $s$. Given the starting
class $s$, the totals per class are deterministic. The count
vector is then equivalent to $x$ on a translate of $h\mathcal L$,
where $\mathcal L$ has basis $g(i)-g(i_s)$ for all nonreference
letters $i$ of class $s$, over the classes, choosing one
reference $i_s$ per class. These vectors form a basis since
a linear combination of the $g_j$ constant on each class
vanishes. Write $b$ for the absolute determinant of this basis.

Call the count distributions conditional on the distinct class
totals layers. There is just one layer unless $p=2$ and $n$
is odd. Then there are two, of weight $1/2$, interchanged at
each step. Let $w=s+n\bmod p$. For letters $i$ in $s$ and
$j$ in $w$, the joint mass given the starting class satisfies

$$
\mathbb P_s(x,\ X_0=i,\ X_n=j)
 =b h^r\left[\varphi_\Sigma(x)\pi_s(i)\pi_w(j)+O(h)\right]
\tag{2}
$$

uniformly on bounded boxes on the appropriate lattice.
Here $\varphi_\Sigma$ is centered normal density. In fact the
bracket has an expansion to any fixed order $M$ with further
terms $h^l\varphi_\Sigma(x)p_l(x)$, $1\le l\le M$, for
polynomials of parity $l$, and absolute remainder $O_M(h^{M+1})$
uniform on the entire lattice. Coefficients may depend on the
residue of $n$ modulo $p$.

Here are details to justify this local assertion. Invert the
characteristic function
$\pi_s(i)(D(t)P)^n_{ij}$, where $D_{aa}(t)=\exp(i\,t\cdot g(a))$
with the imaginary unit in the exponential, on a reciprocal
fundamental cell. The affine offset cancels in inversion at
lattice points. If $D(t)P$ has a unit-modulus eigenvalue,
equality in the triangle inequality at a maximum component
propagates by irreducibility. All successors of any given letter
have equal eigenvector value. Since the graph is undirected,
two-step walks connect every class, so the eigenvector and then
the phases are constant within each class. Thus $t$ is zero
modulo the reciprocal lattice. Away from zero, matrix powers
decay uniformly exponentially by compactness and the resolvent
formula.

Near zero the power equals an analytic amplitude times
$\exp(n\psi(t))$ plus an exponentially decaying remainder.
Indeed the eigenvalue issuing from 1 is simple, with logarithm
$\psi(0)=0$. The other peripheral eigenvalue in period two
is its negative by diagonal sign conjugation. Combine their
analytic spectral projections for the specified parity. The
remaining spectral block stays in a strictly smaller disk.
At zero the amplitude including the initial probability is
$\pi_s(i)\pi_w(j)$. Summing and differentiating the stationary
characteristic function gives $\psi'(0)=0$ and
$\psi''(0)=-\Sigma$ from
$\mathbb E[g_a(X_0)g_b(X_l)]=1_{\{a=b\}}\lambda_a^l$.

After scaling $t=h u$, expand the amplitude and exponential
around the factor $\exp(-u^T\Sigma u/2)$. For a fixed $M$
one may truncate at $|u|\le h^{-1/10}$, as the part outside
has Gaussian or exponential decay. Taylor's formula there
bounds the integrated error by $O_M(h^{M+1})$ times a finite
Gaussian moment. Indeed the exponent correction begins at
$O(h|u|^3)$ and the discarded Taylor terms carry $h^{M+1}$ times
a fixed polynomial bound after retaining the exponent through degree $M+2$.
The coefficient of $h^l$ after factoring the Gaussian has
parity $l$ in $u$ and degree at most $3l$. Fourier inversion
gives the asserted expansion and parity. This proof also works
with a fixed weight on the two endpoints.

The same spectral decomposition at imaginary arguments gives
$\mathbb E\exp(v\cdot x)\le C\exp(C|v|^2)$ for real
$|v|\le c/h$. In particular tails are bounded by
$C'\exp(-c'R^2)$ beyond radius $R$, up to the deterministic
maximum $O(1/h)$, adjusting constants. Thus all fixed polynomial
moments converge, also conditionally on the starting class.

## The limiting operator on polynomial tests

Write $A_n=n(I-\widetilde P_n)$. In one step the coordinate
increment is $h\,\delta$, $\delta=g(j)-g(i)$. At leading order
in (2) the two letters are independent in their specified
classes, so the conditional mean of $\delta$ has zero constant
term. For a polynomial $f$ common to all layers, Taylor expansion
of $f(x+h\delta)$ gives

$$
A_n f = \mathcal A_s f + O_{L^2}(h),
$$

with the starting classes averaged if they yield the same layer.
For a distinct layer of class $s$ the leading operator is
$$
\mathcal A_s f
 =(B_s\Sigma^{-1}x)\cdot\nabla f
 -\tfrac12(C_s+C_w):\nabla^2 f,
\quad C_s=\mathbb E_{\pi_s}gg^T .
$$

Here $B_s=\lim_n\mathbb E_s[(g(X_0)-g(X_n))
(\sum_{t<n}g(X_t))^T]$ at the given parity.
To see the first-derivative coefficient, weight (2) by
$g(i)-g(j)$. Its amplitude vanishes at zero, leaving at
order $h$ only its first derivative. This derivative equals
the imaginary unit times $B_s$ by differentiating before
rescaling. The inverse Fourier transform of that linear term
is $B_s\Sigma^{-1}x\,\varphi_\Sigma(x)$, and division by
the marginal density gives the expression above. The limit
exists also by the geometric correlations of the eigenfunctions.

The expansions of conditional probabilities used here are
valid to arbitrary fixed order in $L^2$, even after multiplying
by a fixed polynomial or a fixed power of $h^{-1}$ if
sufficient orders are retained. First restrict to
$|x|\le C\sqrt{\log(1/h)}$. The Gaussian is bounded below
by a fixed power of $h$ there, so (2) taken to sufficiently
high order permits division, with errors bounded by the
next power times a fixed polynomial in $1+|x|$. Outside,
use bounded conditional probabilities and the exponential
tail with $C$ chosen sufficiently large. When classes have the
same totals, first sum joint masses with the prior weights
$1/p$, then divide. This gives the averaged leading operator.

Averaging over $s$ gives $\sum_s C_s/p=I$ and
$\sum_s B_s/p=I$ by the stationary covariance formula,
since the two geometric sums differ by $1-\lambda_j^n$
on coordinate $j$. Thus the average is

$$
\mathcal A f=(\Sigma^{-1}x)\cdot\nabla f-\Delta f .
\tag{3}
$$

In the two-layer case use instead of $f$ the corrected
$f_s^{(n)}=f+h^2(\mathcal A f-\mathcal A_s f)/2$.
The added functions have opposite signs across layers, so
$A_n f^{(n)}=\mathcal A f+O_{L^2}(h)$. For one layer make
no correction. By the Gaussian Hermite basis, (3) has the
polynomial eigenbasis with eigenvalues (1). These corrected
tests with converging inner products give the ordered upper
bounds by the min–max principle.

## No missing modes

Suppose $\|F_n\|_2\le1$ and $\langle F_n,A_nF_n\rangle\le C$.
Take a fixed parity subsequence. By [the closing estimate](CLOSING.md),
the squared norms outside radius $R$ in $x$ coordinates are
$O_P((1+C)/R^2)$.

On any fixed box (2) bounds every compatible oriented edge mass
below by a positive constant times $h^r$. Thus the sum of squared
differences along these edges times $h^{r-2}$ is bounded.
Within a layer this controls all lattice basis steps. For one
layer use $i,j$ in the same class. In the two-layer case each
within-class difference is a sum of two cross-class moves
through a fixed letter of the opposite class. The two moves
can be ordered to start from either layer. Intermediate points
remain in a slightly enlarged box, and each edge is used a
bounded number of times. Equation (2) also ensures all these
central lattice points actually occur.

Extend functions as constants on lattice cells in each layer.
They are precompact in local $L^2$ by the bounded difference
estimate. Explicitly, affine interpolation on the standard
subdivision of the lattice cells into simplices has bounded
local $H^1$ norm and differs from the constant extension in
local $L^2$ by $O(h)$. This follows by rescaling each cell
and writing its vertex differences as sums of basis steps.
Apply Rellich compactness on larger boxes and diagonalize.
The two layers have the same limit because a single fixed
cross edge aligns their lattices by translation of order $h$
with $O(h)$ local $L^2$ discrepancy. By (2) and the tail
estimate all limiting inner products of such sequences agree
with the Gaussian inner products of their limits.

Apply this argument to any fixed initial segment of orthonormal
eigenvectors, using the upper bounds. Along a subsequence
with eigenvalue limit $\xi$, the limit $F$ of one such
eigenvector satisfies

$$
\langle F,\mathcal A f\rangle_{\rm Gauss}
 =\xi\langle F,f\rangle_{\rm Gauss}
$$

for every polynomial $f$, by testing against $f^{(n)}$ and
using self-adjointness. Tails of polynomial tests are harmless
by the exponential moment estimate. Hermite completeness
therefore puts each limit in its claimed eigenspace. The limits
are still orthonormal, so there cannot be extra multiplicity
below any fixed level. This proves the matching ordered lower
bounds, hence (1).
