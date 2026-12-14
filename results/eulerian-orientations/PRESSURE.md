# A bound on the fraction of mixed vertices in a loop model

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

**Version 2 · Written argument.** Part of [the proposed proof](CONJECTURE-A.md)
for [Eulerian orientations](README.md).

All graphs in this note are pseudographs of fixed even degree
$d=2r\ge4$. Each loop has two distinct ports. A sequence is locally
tree-like if, for each fixed radius, the proportion of vertices whose
neighborhood of that radius is a tree tends to one. We give a
self-contained version of the pressure estimate used below.
The method of rotating local weights, locating zeros on a circle
and taking limits from finite neighborhoods follows the Lee–Yang
and graph-limit approach of [Bencs, Borbényi and Csikvári,
§3](https://arxiv.org/pdf/2205.06565). We apply it to a perturbation
which tests a particular inequality between two empirical averages.

## Ports and weights

Write a symmetric tensor on $d$ binary ports as a polynomial
$P(x,y)=\sum_{i=0}^d\binom di p_i x^{d-i}y^i$. A specific assignment
with $i$ red ports and $d-i$ blue ports receives weight $p_i$.
For a symmetric two-by-two matrix $B$, write $Z_G(P,B)$ for the
sum over all port colorings of the product of vertex weights and
the factors $B_{ij}$ on edges with endpoint colors $i,j$. A linear
substitution $P(v)\mapsto P(Av)$ on each vertex replaces each
edge matrix in the original contraction by $ABA^t$. This follows
by summing the new index at each end.

Our base tensor and an insertion are

$$
T=(x^2+y^2)^r,\qquad U=2x^2y^2(x^2+y^2)^{r-2}.
$$

The base weights vanish for odd red degree. At a vertex with $2J$
red ports the weight of $U$ divided by that of $T$ equals
$M_v=2J(r-J)/(r(r-1))$. This is the probability that two distinct
pairs, chosen without replacement among $J$ red and $r-J$ blue
pairs, have different colors. Put $X_v=1-2J/r$. Write $X,M$ for
the respective averages over vertices. In particular $X$ is the
average of the signs $+1$ for blue and $-1$ for red over all ports.

**Proposition.** On any locally tree-like sequence of order $n$
tending to infinity, take probability proportional to the weights
of $Z_G(T,B)$ with

$$
B=\begin{pmatrix}1&\delta\\\delta&1\end{pmatrix},
\qquad 0\le\delta=o(1).
$$

For every $\epsilon>0$ the probability that
$X^2+2M>1+\epsilon$ decays exponentially in $n$. In particular

$$
\mathbb E[X^2+2M]\le1+o(1). \tag{1}
$$

## A circle argument

We first prove the necessary auxiliary estimate. Let $P$ have
nonnegative weights with $p_0=1$ and all roots of $P(1,z)$ on the
unit circle. For $0\le b<1$ put

$$
K=\begin{pmatrix}1&b\\ b&1\end{pmatrix}.
$$

Then on the same kind of graph sequence,

$$
\limsup \frac1n\log Z_G(P,K)
\le \log\max_{v\in\mathbb R^2\setminus\{0\}}
\frac{P(v)}{(v^t K^{-1}v)^{d/2}}. \tag{2}
$$

Only real, positive definite $K$ occurs here. Also (2) applies with
arbitrary $p_0>0$ and with a positive scalar multiple of $K$, by
pulling out the corresponding factors.

**Absence of zeros.** Give every red port an additional factor $z$,
so the edge matrix becomes

$$
K_z=\begin{pmatrix}1&bz\\ bz&z^2\end{pmatrix}.
$$

We show $Z_G(P,K_z)$ has no zero in $|z|<1$. First the symmetric
multiaffine polarization of $P(1,z)$ is nonzero when all its arguments
lie in the open disk. Here is the standard one-variable-at-a-time
polarization argument. When $l$ variables are still equal to $z$,
free one to take the value $w$. The polynomial $p(z)$ changes to
$p(z)+(w-z)p'(z)/l$ by symmetry and affinity. If $p$ has no roots in
the disk, $p'(z)/(l p(z))$ is an average of $1/(z-\alpha)$ over roots
$\alpha$ outside the open disk, padded by zeros up to $l$ terms.
All these entries lie in the closed disk given by $|z u-1|\ge |u|$,
as $|z|<1$. So does their average. For $w$ inside and $w\ne z$,
$1/(z-w)$ lies outside that closed disk, proving nonvanishing.

The edge polynomial $1+b(u+v)+uv$ is also nonzero on the open
bidisk, since $|1+bu|>|b+u|$ there. Multiply these edge polynomials
and polarized vertex polynomials on disjoint variables. Identify the
two copies of each port by the following contraction. If
$A+B u+C v+Duv$ has no zeros in the open bidisk, then $A+D z$
has none in the open disk. In fact $|C+Du|\le|A+Bu|$ on the unit
circle by continuity. Integrating the square gives
$|C|^2+|D|^2\le |A|^2+|B|^2$. The swapped inequality gives
$|D|\le|A|$, and $A\ne0$. This applies with the other variables
fixed anywhere inside their disks. The contraction retains exactly
those monomials in which the two color choices agree. After every
contraction set all output variables to $z$. This proves the claim.

**Local computation.** The analytic function
$\psi_n(z)=n^{-1}\log Z_G(P,K_z)$, equal to zero at zero, has
coefficients of order $k\ge1$ bounded in absolute value by $d/k$.
Indeed the degree is at most $dn$, all roots have modulus at least
one, and the constant coefficient is one.

Here are details of the computation of the limiting coefficients.
Keep independent variables for the ports. For a port $i$ apply
$z_i\partial_{z_i}$ to the formal logarithm, then set all variables
equal to $z$. This gives the formal red marginal at $i$. The
coefficient of order $k$ depends only on the neighborhood within
distance $k$ of that port. To see this, join two ports when they
share an edge or vertex. A logarithm monomial must have connected
support in this adjacency. Setting all variables outside a disconnected
support to zero forces the other ports blue and factors the partition
function over the components, so its logarithm has no mixed term
on that support. This reasoning permits multiplicities. The
coefficient contains $i$ and has at most $k$ distinct ports.
Consequently the average of these coefficients over the graph
converges to the value in a regular tree. For fixed $k$ there are
only finitely many possible neighborhoods.

Compute that value on a finite tree with distant ports forced blue.
Let $w$ be the ratio of the two incoming weights at a port, after its
edge factor. With $d-1$ equal incoming ratios at a vertex, the ratio
it sends before the next edge is
$f(w)=\partial_2P(1,w)/\partial_1P(1,w)$. The factor $1/d$ in each
partial derivative cancels. Thus the tree recursion and root marginal
give

$$
w=z\frac{b+z f(w)}{1+b z f(w)},\qquad
\lim_n z\psi'_n(z)=d\frac{w f(w)}{1+w f(w)}. \tag{3}
$$

For clarity, the recursion initially determines a unique formal
series with $w(0)=0$. Iteration from a blue boundary stabilizes
every coefficient because the dependence on the previous message
comes with positive powers of $z$. The root port has weights
proportional to $1,w f(w)$, and there are $dn$ ports.

These formulas hold analytically in the disk. By polarization,
$\partial_1 P(1,w)$ does not vanish there and $|f(w)|\le1$,
using the last variable of the polarization. The right side of
the recursion maps the disk into the disk of radius $|z|$.
On any circle of radius between $|z|$ and one, Rouché's theorem
gives exactly one fixed point counting multiplicities. It is
simple and varies analytically. The coefficient bound for
$\psi_n$ justifies convergence on smaller disks and gives (3)
by the identity theorem.

**Integration.** For real $0<z<1$, $w\in[0,1)$ by iteration or
continuity. Put $v=(1,w)^t$. The limiting pressure is

$$
\psi(z)=\log P(v)-\tfrac d2\log(v^t K_z^{-1}v).
$$

Indeed, the recursion says that $K_z^{-1}v$ is proportional to
$(1,f(w))^t$, hence to $\nabla P(v)$. Euler's identity for
homogeneous polynomials then makes the expression stationary in $v$.
Differentiating at fixed $v$ with respect to $\log z$ gives the
right side of (3), since $zK'_z=DK_z+K_zD$ for $D=\mathrm{diag}(0,1)$.
The integration constant is zero, as $w=bz+O(z^2)$ and
$v^t K_z^{-1}v\to1$. Finally nonnegative coefficients give
$Z_G(P,K)\le z^{-dn} Z_G(P,K_z)$ for real $0<z<1$. Letting $z$
increase to one and bounding the displayed quotient by its maximum
over directions proves (2), by continuity on the unit circle.

## Applying the pressure estimate

Let $j\in(0,1)$ and $h\in\mathbb R$. Perturb the tensor to
$T+jU$ and multiply at each vertex by $\exp(h X_v)$. This multiplies
the original weights by $\exp(h X_v)(1+j M_v)$. The $jM_v$ term
is linear so that the transformed local polynomial retains the
required location of its roots. The factor with $h$ is the
substitution $D_h=\mathrm{diag}(\exp(h/d),\exp(-h/d))$. We may take
$h\ge0$ by exchanging the two colors.

Transfer $D_h$ to both ends of each edge, then change the orthonormal
basis everywhere by

$$
H=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$

The vertex polynomial is now

$$
P(x,y)=(x^2+y^2)^{r-2}
\left((x^2+y^2)^2+\tfrac j2(x^2-y^2)^2\right).
$$

It has nonnegative coefficients. The quartic in $(1,z)$ is a
positive multiple of $1+c z^2+z^4$ with $0<c<2$, so all roots
have unit modulus. The edge matrix is

$$
H D_h B D_h H=
K_*+\mathrm{diag}(\delta,-\delta),\qquad
K_*=\begin{pmatrix}
\cosh(2h/d)&\sinh(2h/d)\\
\sinh(2h/d)&\cosh(2h/d)
\end{pmatrix}.
$$

Entrywise this is nonnegative and at most $(1+\delta)K_*$.
The extra logarithmic cost per vertex tends to zero. Apply (2)
to $K_*$ and set $v=H D_h u$ in the maximum. The denominator
becomes $\|u\|^d$ and $P(v)=(T+jU)(D_h u)$. The unperturbed
partition function is at least one by the all-blue term. Since
$0\le M_v\le1$, replacing $1+jM_v$ by $\exp(jM_v)$ costs at
most $\exp(nj^2/2)$. Hence

$$
\limsup \frac1n\log\mathbb E\exp(n(h X+j M))
\le \log\max_{\|u\|=1}(T+jU)(D_h u)+j^2/2 .
$$

For $h=j a$ with $|a|\le1$, first-order expansion gives, uniformly
on the unit circle, the bound

$$
j\max_{-1\le x\le1}\big\{a x+(1-x^2)/2\big\}+O_d(j^2)
=j(1+a^2)/2+O_d(j^2).
$$

Here $x=u_1^2-u_2^2$. The same estimate holds for negative $a$ by
the color symmetry. Finally
$M+aX-(1+a^2)/2=M-(1-X^2)/2-(X-a)^2/2$.
On the exceptional event in the proposition this is greater than
$\epsilon/4$ for at least one $a$ in a fixed sufficiently fine
finite grid in $[-1,1]$. Exponential Markov with sufficiently small
fixed $j>0$ and the union bound prove the claim.
