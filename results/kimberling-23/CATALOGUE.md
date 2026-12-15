# Which Beatty sequences contain a linear recurrence?

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#special-numbers) · [Study index](../../VERIFY.md#december-15-studies)

A written alternative to the [formal classification](README.md). The [binary version](BINARY.md) also describes the size of the set.

For real $r$, when does $(\lfloor nr\rfloor)_{n\ge1}$ have an infinite
subsequence satisfying a homogeneous linear recurrence with constant
coefficients? Indices must strictly increase. We allow even complex coefficients.
An eventual recurrence suffices since we can discard a prefix.

## A catalogue in algebraic bases

**Answer.** Take the interval $[-1,1]$ and both signs of the following numbers,
over all the finite specifications below and all paths in their digit trees.

$$
                 \frac{P(a)}{\sum_{j\ge0} d_j a^j}.
$$

Here $0<a<1$ is algebraic. Every denominator in this prescription is nonzero.
The trees are built before choosing $r$. Their tests involve only bounded
integer digits and finite integer linear algebra. No search for indices or
test of an infinite recurrence is required. This is an infinite expansion
criterion, with no assertion of finite-time decision for arbitrary real input.
The [binary version](BINARY.md) tests the digits of a given number directly.

**Finite specifications.** Take coprime integer polynomials $P,Q$ with
$Q(0)=1$, $1\le P(0)$ and $\deg P<\deg Q=h$. Require a positive real
zero $a<1$ of $Q$ of minimum modulus. Among all poles of $P/Q$ of this
modulus, let $m$ be the maximum order. For each such pole $b$ of order $m$
form the pair
$$
       \lambda_b=a/b,\qquad c_b=\lim_{z\to b}(1-z/b)^m P(z)/Q(z).
$$
Write $L=\sum_b c_b[\lambda_b]$, using $[v][w]=[vw]$. Require two positive
integers $B,k$ with
$$
           \big\|([1]-L/B)^k\big\|_1<1.
$$
Collect equal bases before summing absolute values of coefficients. This is
a finite real algebraic test with $B,k$ included in the specification.

**Digits.** Write $p_i,q_i$ for coefficients, extended by zeros. Use
$|d_i|\le\max_j |p_j|+\sum_j|q_j|$, with $1\le d_0\le p_0$.
Keep a prefix of length $s$ when for all integer vectors $w$ of length $s$
orthogonal to this digit string,
$$
 \left|\sum_{i<s} w_i\left(2p_i+\sum_{j=0}^i q_j\right)\right|
  \le\sum_{j<s}\left|\sum_{i=j}^{s-1} w_i q_{i-j}\right|. \tag{1}
$$
Indices start at zero. This is finite to check. Split by signs of the
inner sums and the left side. A strict violation can be scaled to margin
one and found by rational linear feasibility, then cleared of denominators.
One may instead use the smaller interval test proved next.

## Why the catalogue works

**The interval behind a prefix.** Let $T=(q_{i-j})_{0\le i,j<s}$ be lower
triangular. The scalars $t$ for which
$$
                  t d-p \in T[0,1]^s                         \tag{2}
$$
form a closed interval, possibly empty, inside
$[p_0/d_0,(p_0+1)/d_0]$. Condition (1) says exactly that it is nonempty.
Indeed, project the cube image plus $p$ onto $d^\perp$ and test membership
of zero. The center is the projection of $p+T\mathbf1/2$ and the half-width
in direction $w\perp d$ is $\|T^t w\|_1/2$. Separation of a point from a
compact convex set gives the assertion, with rational directions sufficient
by density. Computationally one can just intersect the $s$ inequalities
$0\le (T^{-1}(td-p))_i\le1$.

The intervals nest on a path, so a common $t\ge1$ exists. The triangular
systems are compatible since $q_0=1$. With $D(z)=\sum d_i z^i$ this gives
$$
             tD=P+QE,\qquad E(z)=\sum e_i z^i,\qquad 0\le e_i\le1.
                                                               \tag{3}
$$
Both series converge at $a$. Thus $tD(a)=P(a)\ne0$, proving the formula
and uniqueness. Conversely (3) implies every prefix test.

**Growth.** Evaluate $[v]$ at $v^n$ and denote the resulting value of
$L$ by $L_n$, real by conjugate pairing. The finite power test implies
$\sup_n |1-L_n/B|<1$ by the triangle inequality.
Conversely, if $L_n$ is bounded away from zero on the positive side
for all sufficiently large $n$, choose $B$ so $|1-L_n/B|\le\rho<1$
there. The squared coefficient 2-norm of the collected power equals the
Cesàro mean of $|1-L_n/B|^{2k}$ by geometric summation for distinct unit
bases. Hence its 1-norm is at most $(k+1)^{(1+\#\{b\})/2}\rho^k$, by
counting exponent vectors. This is below one for large $k$.

Let $u_n=[z^n]P/Q$. Partial fractions give
$$
        a^n u_n/\binom{n+m-1}{m-1}=L_n+o(1).
$$
Thus the test guarantees $u_n$ eventually lies between two positive
constant multiples of $a^{-n}\binom{n+m-1}{m-1}$. In particular there
is a fixed stride $l$ with $u_{n+l}>2u_n$ eventually.

**Sufficiency.** For a path, set $N_n=[z^n]D/Q$. These and the $u_n$
are integers since $Q(0)=1$. Equation (3) says $tN_n=u_n+e_n$.
Along a sufficiently late progression of stride $l$, the $N_n$ are
positive and strictly increasing. For irrational $t$ the endpoint $e_n=1$
is impossible, so $\lfloor tN_n\rfloor=u_n$ there. The sampled $u_n$
satisfy a homogeneous recurrence by taking the $l$th power of a companion
matrix and using Cayley–Hamilton. Rational slopes work independently by
taking indices divisible by the denominator. This distinction matters.
For $P=1$, $Q=1-3z$, $D=(1-2z)/(1-z)$ one gets $t=2$ and every
error equals one. This path's prescribed $u_n$ miss the floors.
For negative irrational
slopes use $\lfloor-nt\rfloor=-1-\lfloor nt\rfloor$ and closure under adding
constants. For $0<t\le1$ every positive integer occurs by steps of at most
one, and the zero sequence handles zero.

**Necessity.** By symmetry take $t>1$ and an actual witness
$u_n=\lfloor tN_n\rfloor$. It is positive and strictly increasing.
Its generating function is rational over the integers in the following
precise sense. The integral span of the shifts embeds by the first $d$
coordinates in $\mathbb Z^d$ for any recurrence order $d$, since those
coordinates determine every subsequent one. It is therefore free of
finite rank. The shift acts by an integer matrix, giving an integral monic
recurrence. Cancel common factors in the generating function by Gauss's
lemma, normalizing the denominator to constant one. After discarding a
prefix the fraction is proper (shifting a proper series preserves
properness and all its nonzero poles).

If no pole has modulus below one, all reciprocal poles are nonzero
algebraic integers with every conjugate of modulus at most one. They are
roots of unity, since the monic integer polynomials on the powers of all
conjugates have uniformly bounded coefficients. On a progression killing
these roots, $u_n$ is a nonconstant polynomial with rational coefficients
by partial fractions and interpolation. For irrational $t$,
[Weyl's polynomial theorem, Thm. 10.23](https://www.math.uni-leipzig.de/~eisner/book-EFHN.pdf)
makes $u_n/t$ dense modulo one on this progression. Yet
$0\le N_n-u_n/t<1/t$, excluding $(0,1-1/t)$. For rational $t=p/q>1$
we may always choose the exponential witness $N_n=q2^n,\ u_n=p2^n$.

Now let $a<1$ be the minimum pole modulus, provisionally without assuming
it is itself a pole. Use the same $m,L$ and asymptotic formula.
Among any $s$ consecutive $L_n$, with $s$ the number of terms, at least
one has absolute value bounded below by a fixed positive constant.
Indeed their vector is a fixed invertible Vandermonde matrix applied to
$(c_b\lambda_b^n)_b$ starting at the first index of the block. The latter
vector has constant nonzero norm. Apply this to the block ending at $n$.
By positivity, the asymptotic formula and monotonicity of $u_n$, the
normalized $u_n$ stay bounded away from zero since the normalizers at
bounded offsets have bounded ratios. Therefore $L_n$ is eventually
uniformly positive. Its Cesàro mean is positive, forcing the term
$\lambda_b=1$. This proves both the real pole requirement and the finite
power test. In particular no assumption of a unique dominant root is needed.

Finally let $D=Q\sum N_nz^n$ and $e_n=tN_n-u_n$. Then (3) gives the
digit bound since $t>1$, and $1\le N_0\le u_0$. This supplies a path
whose displayed value is $t$, proving exhaustion.
