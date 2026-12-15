# Part II. Inversion and the logarithmic expansion

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#restricted-tableau-runs) · [Study index](../../VERIFY.md#december-15-studies)

Use [Part I](README.md). All real-part and norm estimates use the
Hermitian inner product. An explicit transpose in a kernel or pairing
is bilinear, without conjugation. Write $o=(0,0)$. We show
how a rank-one logarithmic term in an integral gives arbitrarily high
logarithmic powers of the excursion series.

## 4. A bounded correction to the inverse

Use Haar probability measure on the two-dimensional torus
$\theta_1+\theta_2+\theta_3=0$ and let $d\mu$ be this measure divided
by 6. In a small ball about zero let $\Phi_\theta,E_\theta$ be the
columns of Part I, suppressing $\delta$, and set $\Psi_\theta=-J\Phi_\theta$.
A smooth radial cutoff $\chi$ is one for $|\theta|\le\epsilon/2$, zero for
$|\theta|\ge\epsilon$, and between zero and one elsewhere.
All estimates in this section are uniform for real $\delta\ge0$
sufficiently small. Put
$$
\begin{aligned}
K &= M I+\int \chi\,\Phi_\theta\Psi_\theta^T/\lambda\,d\mu,\\
A &= M L+\int \chi\,\Phi_\theta\Psi_\theta^T\,d\mu,\\
B &= \int \chi\, E_\theta\Psi_\theta^T/\lambda\,d\mu,\qquad T=A+B.
\end{aligned}\tag{5}
$$
Here $M>0$ will be large and fixed. For $\delta>0$ these are bounded
operators on $\ell^2$ and $LK=T$. At zero we use $K$ on rapidly
decreasing inputs only. We prove that for sufficiently small fixed
$\epsilon$ and then sufficiently large $M$, $T$ is uniformly invertible
through $\delta=0$ and $T^{-1}$ preserves rapid decrease there.

Compare with the elementary column
$$
U_\theta(i,j)=\sum_{\rm perms}\mathrm{sgn}\, x^{i+1}z^{-j-1}.
$$
We have $\int U_\theta\overline U_\theta^T d\mu=I$ over the full torus,
by Fourier orthogonality. The exponent triple $(i+1,0,-j-1)$ is
strictly ordered, so an exponent orbit identifies both gaps and
all six permutations are distinct even up to common translation.
Also $-J U_\theta=\overline U_\theta$.

On the cutoff ball the maps $f\mapsto\Phi_\theta^T f,\Psi_\theta^T f$
into $L^2(d\mu)$ are bounded. Their differences from the maps for
$U_\theta,\overline U_\theta$ have norms $O(\epsilon)$. For the first
row of the table this follows by Plancherel, since each amplitude
differs from the shifted one by $O(|\theta|)$. For the second row the
amplitude is $O(|\theta|)$, the $i$ dependence is bounded by $r_0^i$
for some $r_0<1$, and the $j$ dependence is a pure Fourier mode.
Use one-dimensional Plancherel in $j$, triangle inequality over $i$,
then Cauchy–Schwarz with $r_0^i$. The third row interchanges the roles.
The transposed synthesis maps are bounded by duality. This proves the
boundedness assertions for $\delta>0$, and justifies applying $L$
under the integral by density, or by testing against finitely supported
vectors and using the exponentially decreasing rows of $L$.

Write $W=\sum_b(1-\cos\theta_b)$. For every $f$,
$$
\int W | \overline U_\theta^T f|^2\,d\mu
\le 3\sum_b\|\nabla_b f\|_2^2 .
$$
Indeed bound the squared sum by six times the sum of squares and use
permutation invariance of $W$ and Plancherel for the zero extension.
Off the inner ball $W\ge c_1\epsilon^2$. Thus the real part of the
integral term in $A$, tested on $f$, is at least
$$
(1-O(\epsilon))\|f\|_2^2
-O(\epsilon^{-2})\sum_b\|\nabla_b f\|_2^2.
$$
Moreover $\|B\|=O(\epsilon^2)$. Alternation and analyticity give
$\|E_\theta\|_2=O(|\theta|^3)$ since an alternating analytic function
is divisible by the Vandermonde product. One may extend the inputs
off the product-one surface by dividing all three by the local cube
root of their product. Divide by $|\lambda|\ge c_2|\theta|^2$ and
use Cauchy–Schwarz on the ball with the analysis bound for $\Psi$.
The same estimate holds into any fixed polynomially weighted $\ell^2$
space, by (4), with constants depending on the weight. Now use (2)
and its uniform counterpart near $t_*$. Choose $\epsilon$ small to
absorb both norm errors, then $M$ large to absorb the difference term.
Both $A,T$ have real part at least $I/2$, so their inverses on $\ell^2$
exist with norm at most 2. This uses the identical real-part bound for
the adjoints, giving dense as well as closed range.

For an integer $m\ge0$ let $\mathcal H_m$ have norm
$\|(1+i+j)^m f\|_2$. Write $\mathcal S=\bigcap_m\mathcal H_m$.
For fixed cutoff the entries of $A$ decay faster than any power of
$1+|X-Y|$, uniformly also for any fixed number of $\delta$ derivatives.
Here are details. The $L$ term has exponential decay. In the integral
write each row of $\Phi$ as a Fourier mode from the exponent triple
$(i,0,-j)$ or a permutation thereof. In an evanescent row first
replace the decaying coordinate by zero in that triple. Derivatives
of its amplitude of any fixed order remain exponentially decreasing in
the removed coordinate. For $\Psi(Y)$ the exponents are the negatives
of such permutations for $Y$, since the gaps are interchanged. The
frequency of their product controls the distance between the reduced
points. Indeed project triples orthogonally onto the sum-zero plane,
where distance is equivalent to the norm of torus frequencies.
Of all permutations the sorted pairing minimizes distance by the
rearrangement inequality. For sorted triples the gaps are linear
functions of the projection. The removed coordinates cost only their
exponential factors. Now integrate by parts arbitrarily often on the
fixed smooth support, proving the assertion.

Consequently $A$ is smooth on each $\mathcal H_m$ and $A^{-1}$ is
uniformly bounded there. For the latter claim put $w_R(X)=\min(1+i+j,R)$.
The commutator $[A,w_R^m]$ maps $\mathcal H_{m-1}$ to $\ell^2$
uniformly in $R$ for $m\ge1$. Indeed
$|w_R(X)^m-w_R(Y)^m|\le c_m(1+|X-Y|)^m(1+Y_1+Y_2)^{m-1}$,
so the kernel after weighting is summable in rows and columns.
Apply the unweighted inverse bound to $w_R^m A^{-1}f$, induct and
let $R$ increase. Finally $T^{-1}=A^{-1}(I-B T^{-1})$ gives uniform
bounds for $T^{-1}$ on all $\mathcal H_m$, since $B$ maps $\ell^2$
to each of these spaces. In particular $T(0)$ is a bijection of
$\mathcal S$.

## 5. One logarithm before inversion

Define real sequences $P,e$ by evaluating the waves at
$(u_1,u_2,u_3)=(1+s,1,(1+s)^{-1})$, $t=t_*$, and taking $[s^3]$
of $\Phi,E$ respectively. Then $P$ has at most cubic growth, $e$
decreases exponentially, and $e=L_*P$ since $\lambda(0,0)=0$
and $\Phi$ vanishes to third order. With
$\Delta(\theta)=\frac12\prod_{l<m}(\mathrm i\theta_l-\mathrm i\theta_m)$
the leading terms at $\delta=0$ are
$$
\Phi_\theta=\Delta P+O(|\theta|^4),\qquad
E_\theta=\Delta e+O(|\theta|^4).
$$
This normalization follows by restricting the Vandermonde product
to the indicated curve. Taylor estimates are componentwise with
polynomial growth in the index for $\Phi$, and in every $\mathcal H_m$
for $E$.

In the sense specified below, $K,T$ have expansions to all orders in
nonnegative integral powers of $\delta$ and at most one power of
$\log\delta$. No logarithm occurs below order 3. The coefficients of
$\delta^3\log\delta$ are, with the **same** constant $\kappa>0$,
$$
K_{3,1}=\kappa P(JP)^T,\qquad T_{3,1}=\kappa e(JP)^T.\tag{6}
$$
For $T$ this holds on each input in $\mathcal S$, with errors measured
in any $\mathcal H_m$. For $K$ we test on $\mathcal S$ on both sides.
Indeed every fixed number of derivatives of the paired amplitudes
exists and is bounded, because the inputs have all polynomial
moments. For $T$ use also (4) and smoothness of $A$.

Here is the local integration argument. Write
$\lambda=\delta+Q_2(\theta)+R$, where $Q_2$ is a positive definite
real quadratic form and $R=O(|\theta|^3+\delta|\theta|^2)$.
The linear term vanishes by the sum of the angles. In polar coordinates
$\theta=r\omega$ use the finite geometric expansion about
$\delta+r^2 Q_2(\omega)$, then Taylor expand smooth numerators.
These operations give an expansion through any order $N$ with error
$o(\delta^N)$. To see this, a remainder with $k$ factors of
$R/(\delta+Q_2)$ and a final $1/\lambda$ has its $j$th parameter
derivative bounded by $C(r+\sqrt\delta)^{k-2-2j}$, including smooth
amplitudes, for $j\le N$. This follows by the product rule, assigning
weight two to $\delta$ and one to $r$. Choose $k>2N+2$ so the
integrated remainder is $C^N$ up to zero. For each retained denominator
power $h$, a Taylor remainder in the numerator vanishing to weighted
order greater than $2h+2N$ works in the same way. One may use ordinary
Taylor polynomials of sufficiently high degree. Away from a small
round disk the integrals are smooth.

Odd homogeneous angular terms integrate to zero. The remaining radial
integrals, after $u=r^2$, are multiples of
$\delta^d\int_0^{b}u^a(\delta+Q_2(\omega)u)^{-h}\,du$.
Elementary integration gives at most one logarithm. In the term
with $k$ copies of $R$ the numerator has weighted order at least
$6+3k$, by alternation of both factors, and $h=k+1$. Hence
$d+a+1-h\ge3+k/2$ for every surviving monomial, a lower bound for
its singular order. The first logarithm comes solely from the leading
product $-\Delta^2$ at $k=0$. In fact the $\delta^3\log\delta$
coefficient of $\int_0^{\sqrt b}r^7/(\delta+c r^2)\,dr$ is $1/(2c^4)$.
Since $-\Delta^2$ is nonnegative and not identically zero on the unit
circle, this proves (6).

## 6. Successive logarithms

For $\delta>0$ set $R_\delta=L(t)^{-1}=K T^{-1}$. At zero put
$R_0=K(0) T(0)^{-1}$ on $\mathcal S$. This maps to $\ell^2$
and $L_* R_0=I$ there. Indeed $\Psi_\theta^T f=O(|\theta|^3)$ on
rapidly decreasing inputs, so the quotient by $\lambda$ is in
$L^2(d\mu)$, and the synthesis bound applies. The same argument gives
a uniform bound $K:\mathcal H_5\to\ell^2$. Indeed
$|\Psi_\theta(i,j)|\le c|\theta|^3(1+i+j)^3$ by three differentiations
and alternation, and $\sum_{i,j}(1+i+j)^{-4}<\infty$. Apply
Cauchy–Schwarz. To check $L_*K(0)=T(0)$ on rapid inputs, interchange
each exponentially summable row of $L_*$ with the integral. The wave
columns are uniformly bounded pointwise and the integrated multiplier
$\chi\Psi_\theta^T f/\lambda$ is integrable.

Invert the series for $T$ recursively on $\mathcal S$, with constant
inverse $T(0)^{-1}$. Through order $N$ the resulting vector on any
fixed input has residual $o(\delta^N)$ in every $\mathcal H_m$ upon
multiplication by $T$. This follows by using the expansions one
extra order wherever necessary to absorb logarithms. The uniform
inverse bounds thus justify the formal expansion of $T^{-1}$.
Multiplication by $K$ gives the corresponding expansion of
$R_\delta$ in every pairing of rapidly decreasing vectors.

At order $n$ there are at most $\lfloor n/3\rfloor$ logarithms.
Let $D_m$ denote the coefficient of $\delta^{3m}\log^m\delta$ in
$R_\delta$, so $D_0=R_0$. From $R_\delta T=K$, or the formal inverse,
$$
D_1=\kappa u v^T,\qquad
u=P-R_0e,\quad v^T=(JP)^T T(0)^{-1},
\qquad
D_m=-\kappa D_{m-1}e v^T\quad(m\ge2).\tag{7}
$$
The functional $v^T$ is nonzero provided $P\ne0$, by bijectivity on
$\mathcal S$. Since $R_\delta^T=J R_\delta J$, this symmetry holds
coefficientwise. Once $u\ne0$, symmetry of $J D_1$ makes $v$ a
nonzero multiple of $Ju$. Thus if
$$
u(o)\ne0,\qquad (Ju)^T e\ne0,\tag{8}
$$
every $D_m(o,o)$ for $m\ge1$ is nonzero. Notice $u\ne0$ implies
$P\ne0$ since $e=L_*P$.

Finally, a polynomial recurrence, even from a later index, gives a
linear differential equation for (1) by writing index powers as
Euler derivatives, shifting by monomials, and differentiating away
a polynomial remainder. Distinct shifts give distinct powers of
$t^3$, so the operator is nonzero. Analytically changing variable to
$\delta$ and clearing a common power gives an equation
$\sum_{k\ge0}\delta^k p_k(\delta\,d/d\delta)F=0$ with $p_0\ne0$
and uniformly bounded polynomial degrees. One can compare the series
formally even without differentiated error bounds. Substitute
$\delta=\eta x$ for $1<x<2$ and let $\eta\downarrow0$. The remainders
are uniform there. Apply Euler derivatives distributionally in $x$
by moving them onto the analytic coefficients times smooth compactly
supported test functions. Every fixed number of $x$ derivatives of
the rescaled coefficients is uniformly bounded, so even after this
operation the integrated remainder is $o(\eta^N)$.
Uniqueness of expansions in powers and logarithms of $\eta$ now
gives the formal coefficient identities, since a polynomial in
$\log\eta+\log x$ vanishing in this sense vanishes identically.

At order $n$ the log polynomial is acted on by $p_0(n+d/dz)$ where
$z=\log\delta$. For all large $n$, $p_0(n)\ne0$ and this action
preserves the degree of a nonzero polynomial. The right side comes
from lower orders and cannot increase their maximum degree. Hence the
log degrees must be bounded. This contradicts (7) once (8) holds.

For the two nonvanishing tests see [Part III](CORNER.md).
