# Spectral expansions and a correction that changes sign

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the argument and supporting checks.
See the [main note](README.md) for the assumptions and scope.
We believe the [spectral expansions and the signed correction](../../PRIOR-WORK.md#window-eigenvalue-expansions)
are new.

In [the fixed-kernel setting](SPECTRUM.md), take a fixed
parity subsequence for period two. Every fixed ordered
eigenvalue of $n(I-\widetilde P_n)$ has an asymptotic expansion
to every finite order in $h=n^{-1/2}$. In any limiting
eigenspace spanned by Hermite polynomials all of the same
parity, only powers of $1/n$ occur. In particular,

$$
n\,\mathrm{Gap}(\widetilde P_n)
 = \frac{1-\lambda_1}{1+\lambda_1}+O_P(n^{-1}).
$$

The first nonzero eigenspace in (1) of SPECTRUM consists only
of linear functions, regardless of multiplicity.

## Reduction on polynomials

Here and below series are asymptotic, with no convergence
assertion. In the notation of SPECTRUM, take polynomials of
$x$ with a component for each layer. Let $\Pi$ average the
layers and identify the average with the same function on
each layer. Set $J=2(I-\Pi)$, which is zero with one layer.
The endpoint expansion and Taylor's formula there give, on
every fixed polynomial,

$$
A_n=n(I-\widetilde P_n)
 \ \sim\ h^{-2}J+\sum_{l\ge0} h^l A_l .
$$

Truncating at $l=M$ has error $O_{L^2}(h^{M+1})$.
There is no order $h^{-1}$ term because the unperturbed jump
has mean zero in each layer. Each $A_l$ maps polynomials to
polynomials, $\Pi A_0\Pi=\mathcal A\Pi$ with $\mathcal A$
as in (3) of SPECTRUM, and reflection $R:f(x)\mapsto f(-x)$
satisfies $R A_l R=(-1)^l A_l$. Indeed a Taylor term of
derivative order $j$ uses the jump probability expansion at
order $l+2-j$, whose parity is $l+2-j$.

Fix an eigenvalue $\theta$ of $\mathcal A$, with finite
polynomial eigenspace $E$, and use a Gaussian orthonormal
basis there. Construct formal maps $V=\sum_{l\ge0}h^lV_l$
from $E$ to the polynomial space and square matrices
$B=\sum_{l\ge0}h^lB_l$ on $E$, so that

$$
A V=V B,\qquad V_0=\text{inclusion},\quad B_0=\theta I,
\qquad \mathrm{proj}_E\Pi V_l=0\quad(l>0)
$$

with $A$ the displayed operator series. For clarity, set the
fast parts $(I-\Pi)V_0,(I-\Pi)V_1$ to zero. At order zero,
the slow equation is already true and the fast equation fixes
$(I-\Pi)V_2$. At each order $l>0$ the new terms are

$$
J V_{l+2}+(A_0-\theta)V_l-V_0 B_l .
$$

The fast part of $V_l$ is known. Project the slow equation
onto $E$ to determine $B_l$, then invert $\mathcal A-\theta$
on its orthogonal polynomial complement to obtain $\Pi V_l$.
This only uses finitely many Hermite modes at each step.
Finally solve for $(I-\Pi)V_{l+2}$ by dividing by two.
Uniqueness and reflection give $R_E B_l R_E=(-1)^lB_l$
where $R_E$ is reflection on $E$.

## From the formal matrices to the actual spectrum

Inner products of fixed polynomials have expansions to all
orders by differentiating the finite matrix characteristic
functions in SPECTRUM. The formal Gram matrix $G$ of $V$
has constant term $I$. Self-adjointness gives $B^T G=G B$
coefficientwise by truncating the two sides at any desired
order, retaining two extra orders of $V$. Thus
$G^{1/2}B G^{-1/2}$ is symmetric as a formal series. It has
the same reflection symmetry, since changing $h$ to $-h$
in the moment expansions is conjugate to reflection. If $R_E$
is scalar all these matrix series on $E$ use only even powers.

For completeness a real symmetric formal matrix has real
formal eigenvalues and an orthogonal formal eigenbasis. Remove
its initial scalar coefficients and divide by the first
remaining power. If there is no remaining term, stop. Diagonalize
the new leading nonscalar symmetric coefficient orthogonally.
Between its distinct eigenspaces successively remove the
off-block terms of degree $j\ge1$ by conjugation with
$\exp(h^j K_j)$ for skew $K_j$. The required entries solve
a commutator equation by division by the nonzero differences
of leading eigenvalues. This affects no earlier coefficient.
Recurse on strictly smaller blocks. In the even case apply
the argument directly in the variable $h^2$.

Composing $V G^{-1/2}$ with this orthogonal basis and truncating
gives asymptotically orthonormal vectors with the stated
eigenvalue series as quasimodes. For precision $h^M$, retain
vectors through order $M+2$, so the residuals are
$O_{L^2}(h^{M+1})$. By SPECTRUM a fixed small interval around
$\theta$ contains exactly $\dim E$ eigenvalues for large $n$.
Projecting the vectors onto this interval changes them by
$O_{L^2}(h^{M+1})$ by the spectral theorem. They then span
the interval and their Gram matrix is $I+O(h^{M+1})$.
Orthonormalizing and applying the finite symmetric matrix
perturbation bound gives the claimed ordered expansions.
Ordering is consistent for $h>0$ by the first nonzero
coefficient of each difference.

## Explicit two-state term

Let $t\in(-1,1)$ be the nonconstant eigenvalue and $p$ here
the stationary mass of the second state. Set
$\mu=(1-2p)/\sqrt{p(1-p)}$ and $a=(1+t)/(1-t)$.
The expansion starts with

$$
n\,\mathrm{Gap}(\widetilde P_n)=
\frac1a+\frac1n\frac{2t}{(1+t)^2}
  \left(1-\frac{\mu^2 t}{(1+t)^2}\right)+O_P(n^{-2}).
\tag{1}
$$

Thus the limit is approached from above at $t=p=1/2$ and
from below at $t=1/2,p=1/10$. Linear tests alone would miss
the second contribution.

Use the standardized second-state indicator $g$, so
$g^2=1+\mu g$, and $x=h\sum_{j<n}g(X_j)$. Write $g_j=g(X_j)$.
The conditional drift expansion gives

$$
(A_n-1/a)x=h\,r(x)+O_{L^2}(h^2)
$$

with $r$ even of degree at most two. To check the degree,
the endpoint weight $g_0-g_n$ has zero constant amplitude
and starts with the linear term $i t'$ in Fourier variable
$t'$. At second order only its own quadratic term and the
product of its linear term with the cubic exponent correction
can occur. In physical coordinates the latter differentiates
the first marginal correction, a Gaussian times a cubic,
with a minus sign. Its quartic term cancels upon division
by the marginal, since the leading score is $x/a$. The first
marginal amplitude derivative is zero by exact centering.
The limit $r$ is orthogonal to constants by stationarity.

To identify $r$, the following identities use just geometric
sums and reversibility. For ordered indices $i\le j\le k$,
$\mathbb E g_i g_j g_k=\mu t^{k-i}$ by conditioning on the
middle letter. Hence

$$
\begin{aligned}
\mathbb E x^2&=a-\frac{2t}{(1-t)^2}h^2+O(h^2|t|^n),\\
\mathbb E x^3/h&\to\mu\left(1+6\sum_{l\ge1} l t^l\right)
 =\mu(3a^2-1)/2,\\
\langle x,A_n x\rangle&=1-t^n,\\
\langle A_n x,x^2\rangle/h
&=\mathbb E[(g_0-g_n)^2\sum_{j<n} g_j]\to\mu a .
\end{aligned}
$$

The last equality before the limit uses the symmetric edge
law. Thus $\mathbb E_{\rm Gauss}r(x)x^2=\mu(1-a^2)/(2a)$
and $r(x)=\mu(1-a^2)(x^2-a)/(4a^3)$.
The first corrected vector is $x-h a r(x)$, since the second
Hermite eigenvalue is $2/a$. Its Rayleigh quotient determines
the first correction. Its residual about $1/a$ is $O(h^2)$
and the limiting eigenvalue is isolated and simple, so the
Rayleigh error is $O(h^4)$ by spectral decomposition.
Relative to the linear quotient the change at order $h^2$
is $-\mathbb E_{\rm Gauss}r^2=-\mu^2(1-a^2)^2/(8a^4)$ by
expanding the form of $A_n-1/a$. Combining with the first
and third identities yields (1).
