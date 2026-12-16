# A spectral criterion for the original uniform resolvent test

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

Companion to [Rank-one noise separates the two stochastic Weiss tests](README.md).
AI systems developed and reviewed the written argument under Vincent Zhu's
research direction. We believe the common spectral-band criterion for the
2012 condition and the sufficient overlap test are new.
See the [dated comparison](../../PRIOR-WORK.md#spectral-bands-in-the-stochastic-weiss-test).
[Weiss.band_weights](AstraLive/Bands.lean) checks the scalar estimates.
The operator arguments remain written proofs.
[Verification instructions](README.md#proof-status-and-reproducibility).

## A common quadratic form

Suppose $H$ is a separable infinite-dimensional Hilbert space and $E$
is Hilbert. Work over either field throughout. For the real case a complex
target can be viewed as real. For a nonempty family $\mathcal T:H\to E$
of bounded operators define

$$
U(\mathcal T)^2=\sup\sum_{i=1}^n\|T_i h_i\|^2 ,
$$

over finite orthonormal systems and arbitrary $T_i\in\mathcal T$. By
[Haak and van Neerven (2012), Definition 2.1 and Theorem 2.10](https://files.ele-math.com/articles/oam-06-50.pdf#page=7),
uniform $\gamma$-radonification implies this is finite. The reverse follows
by the Gaussian second-moment identity and completeness.

**Lemma.** When finite, $U(\mathcal T)^2$ is the minimum trace of a
positive trace-class operator $Q$ on $H$ such that $T^*T\le Q$ for every
$T\in\mathcal T$. The argument is a Hilbert-space form of [Pietsch domination](https://web.math.princeton.edu/~naor/homepage%20files/localban.pdf#page=50).
We give the details to make clear why testing orthonormal systems suffices.

Write $L=U(\mathcal T)^2$. Every such $Q$ gives $L\le\operatorname{tr}Q$
by completing the system to a basis. For the other direction first replace
the orthonormal vectors by arbitrary $x_i$ such that
$\sum_i x_i\otimes x_i\le I$, with $x\otimes x$ the positive rank-at-most-one
operator having quadratic form $|\langle h,x\rangle|^2$. The synthesis operator
$X$ with columns $x_i$ is contractive, so $I-X^*X\ge0$.
Choose $y_i$ orthogonal to the span of the $x_i$ with Gram matrix
$I-X^*X$, using its square root and the infinite-dimensional complement.
Both $(x_i+y_i)_i$ and $(x_i-y_i)_i$ are orthonormal. Averaging their bounds
gives $\sum_i\|T_i x_i\|^2\le L$ by the parallelogram identity.

Let $\mathcal K$ consist of positive operators with trace at most $L$.
It is compact in the weak operator topology. Indeed it is bounded in operator
norm by $L$ and closed by the finite orthonormal sum characterization of the
trace. For any finite list of pairs $(T_i,z_i)$ consider the vectors

$$
(\langle Qz_i,z_i\rangle-\|T_i z_i\|^2)_i,\qquad Q\in\mathcal K .
$$

If this compact convex set missed the closed positive orthant, strict
separation would give weights $p_i\ge0$ with
$\sum_i p_i\|T_i z_i\|^2>\sup_{Q\in\mathcal K}\sum_i p_i\langle Qz_i,z_i\rangle$.
The supremum equals $L\|C\|$ for $C=\sum_i p_i z_i\otimes z_i$, by the
trace bound and a rank-one choice at a top eigenvector. This contradicts the
preceding estimate with $x_i=\sqrt{p_i/\|C\|}\,z_i$ if $C\ne0$.
If $C=0$ the strict inequality is already impossible.
Thus every finite collection of the closed constraints is feasible. Compactness
gives a common $Q$, proving the lemma.

## Dyadic spectral bands

Let $D$ be an injective nonnegative self-adjoint operator on a separable
Hilbert space $E$, possibly unbounded, and let $B:H\to E$ be bounded.
Write $P_j=\mathbf1_{[2^j,2^{j+1})}(D)$ and
$L_j=D^{-1/2}P_jB$ for $j\in\mathbb Z$. Each of these operators is bounded
even before we know that $D^{-1/2}B$ exists on $H$.
For any $0<\theta<\pi/2$ let $\mathcal R$ consist of
$\sqrt\lambda(\lambda+D)^{-1}B$ for $\lambda\ne0$ with
$|\arg\lambda|<\theta$. In the real case use the complexified resolvent
on real inputs.

**Theorem.** Condition (c) of Conjecture 5.3 holds if and only if the
operators $L_j^*L_j$ admit a common positive trace-class majorant. In fact

$$
\frac29 U(\{L_j\})^2\ \le\ U(\mathcal R)^2\
\le\frac92 U(\{L_j\})^2 .
$$

On the $j$th band the spectral weight of the squared resolvent relative
to that of $L_j$ is $|\lambda|a/|\lambda+a|^2$, with spectral value $a$.
At $\lambda=2^j$ it is at least $2/9$ by minimizing $x/(1+x)^2$ on $[1,2]$.
This proves the first bound by taking a matching scale separately for each
input vector.

For the other bound put $r=|\lambda|$ and $2^m\le r<2^{m+1}$. The weight is
at most $ra/(r^2+a^2)\le\min(1/2,a/r,r/a)$.
On the bands $j<m$, $j=m$, $j>m$, respectively, use
$2^{j+1-m}$, $1/2$, $2^{m+1-j}$. These bounds sum to $9/2$.
Since $D$ has zero kernel, the band projections sum strongly to the
identity. The squared norm on each $h$ is therefore bounded by
$(9/2)\sup_j\|L_j h\|^2$. Sum on a finite orthonormal system and take
independent suprema to prove the second bound. The lemma gives the criterion.

## A sufficient condition for the converse

Write $F_j$ for the orthogonal projection in $H$ onto the closure of the
range of $B^*P_j$. Suppose the input spaces satisfy
$\sum_j\|F_j h\|^2\le K\|h\|^2$ for all $h\in H$ and some finite $K$.
If (c) holds, let $Q$ be the minimum-trace majorant for the bands.
Then $L_j=L_jF_j$, and

$$
\sum_j\|L_j\|_{\rm HS}^2\le
\sum_j\operatorname{tr}(F_j Q F_j)\le K\operatorname{tr}Q
\le (9K/2)\,U(\mathcal R)^2.
$$

For the middle bound expand $Q$ in an eigenbasis and apply the assumed
inequality to each eigenvector. Orthogonality of the output bands and the
spectral domain criterion now give $B(H)\subseteq\operatorname{dom}D^{-1/2}$
and $\|D^{-1/2}B\|_{\rm HS}^2=\sum_j\|L_j\|_{\rm HS}^2$.
Thus (c) implies (b), and the remaining implications are the known ones
in [the original problem](https://files.ele-math.com/articles/oam-06-50.pdf#page=23).
The hypothesis permits nonorthogonal input spaces. For example, the lines
spanned by $(e_j+e_{j+1})/\sqrt2$ for consecutive bands have $K\le2$.
In the [counterexample](README.md) every occupied band uses the same line.
All the $L_j^*L_j$ for those bands equal the same rank-one projection, so
one trace suffices to dominate them but their traces have infinite sum.
