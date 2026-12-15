# Large terms of a binary recurrence with nonreal roots

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe the uniqueness statement across all initial slopes is new.
See the [dated comparison](../../PRIOR-WORK.md#small-terms-with-nonreal-roots).

Consider the conjecture after Theorem 2.3 of
[Hajdu and Tijdeman, 2025](https://link.springer.com/article/10.1007/s11139-025-01269-2)
([arXiv v1](https://arxiv.org/pdf/2408.04986v1#page=3)).
Let $A,B$ be nonzero integers with $A^2<4B$. Choose the roots
$\alpha,\beta$ of $x^2-Ax+B$ in the upper and lower half planes
respectively. Assume $z=\alpha/\beta$ has infinite order. Put
$R=\sqrt B$ and consider

$$
u_0=P,\qquad u_1=Q,\qquad u_{n+2}=A u_{n+1}-B u_n.
$$

Use nonzero integer starts, reducing $q=Q/P$ to lowest terms
with $P>0$. Write $h=h(q)=\max(P,|Q|)$ for its multiplicative
height. Reduction can only decrease absolute terms.

## Theorems

Call $(q,n)$ exceptional when $|u_n|\le R^{2n/3}$. All the
constants below are absolute and effectively computable.

1. Every exception has $n\ll\log(2Rh)$. This removes the
   iterated logarithmic factor from the source threshold.
2. For each $A,B$ **at most one pair** $(q,n)$ is exceptional
   with $n\ge C\log(2h(q))$. This counts *all* rational starting
   slopes simultaneously.
3. Over $B\le X$, there are only $O((1+\log X)^2)$ distinct
   triples $(n,A^2/B,qA/B)$ arising from these exceptions,
   after increasing $C$. In particular, for each fixed slope
   only this many coefficient pairs can fail the uniform bound.

The third assertion is proved in [ARCS](ARCS.md). The conjecture
would exclude strict failures beyond a threshold depending only
on the initial pair. We count equality too. This argument allows
one exception. See [WINDING](WINDING.md) for a uniform bound near
rational directions and [the abc reduction](ABC.md)
for a deduction using an external result. Zero terms alone are already covered
by Theorem 2.1 of the source.

## Cutting off the index

Write $\alpha=R e^{i\theta}$, $0<\theta<\pi$, and $k=n-1$.
We have $R\ge\sqrt2$ and $2R\sin\theta=\sqrt{4B-A^2}\ge1$.
Take $n\ge3$. Directly from the recurrence,

$$
\frac{(\alpha-\beta)u_n}{PB\beta^k}
 = 1-q/\alpha-z^k(1-q/\beta).
$$

Since $|1-q/\beta|\ge\sin\theta$, an exception gives

$$
|z^k-\gamma_q|\le2R^{-n/3},\qquad
\gamma_q=\frac{1-q/\alpha}{1-q/\beta}.
\tag{1}
$$

Use $\mathrm h$ for logarithmic Weil height, $\mathrm h^*=\max(1,\mathrm h)$.
Both numbers lie in the same imaginary quadratic field.
We have $\mathrm h^*(z)\ll\log R$,
$L=\mathrm h^*(\gamma_q)\ll\log(2Rh)$ by the elementary
height inequalities and $\mathrm h(\alpha)=\mathrm h(\beta)=\log R$.
Also $\mathrm h(z)\ge(\log 2)/2$. Indeed the conjugates are
on the unit circle, with trace $A^2/B-2$. Integral trace would
force a root of unity. Thus the primitive minimal polynomial
has leading coefficient at least two. Equality $z^k=\gamma_q$
now gives $k\ll L$.

Otherwise take principal logarithms and choose an integer $j$
with $|j|\ll n$ so that

$$
\Lambda=k\log z-2j\log(-1)-\log\gamma_q
$$

has imaginary part in $[-\pi,\pi]$. Then $0<|\Lambda|\le\pi R^{-n/3}$.
Apply [Bugeaud, Theorem 1.1 (1.3)](https://arxiv.org/pdf/2209.00275v1#page=2)
in this order, with last coefficient $-1$. Its $B'$ is
$O(3+n/L)$, hence

$$
n\log R\ll(\log R)L\log(3+n/L).
$$

Consequently $n\ll L$. In particular by choosing $C$ large,
the range $n\ge C\log(2h)$ forces $R$ arbitrarily large,
$h\le R^{1/5}$ and $n\ll\log R$ with an absolute implied constant.

## Comparing two starts

Suppose $(q,k+1)$ and $(r,l+1)$ are two exceptions in this
range. For real $|v|\le R^{1/5}$ put

$$
D(v)=1-Av/B+v^2/B,\qquad
f(v)=\int_0^v\frac{dt}{D(t)} .
$$

Differentiating the phase from $v=0$ gives
$\gamma_v=\exp(i\lambda f(v))$ with
$\lambda=2\sin\theta/R\in[R^{-2},2/R]$.
We have $D=1+O(R^{-4/5})$ on this range and
$f(v)=v+O(v^2/R)$. By (1),
$\gamma_q^l$ and $\gamma_r^k$ are within
$O((\log R)R^{-\min(k+1,l+1)/3})$ of each other.
Their displayed arguments are $o(1)$, so

$$
|l f(q)-k f(r)|\le R^{-10}
$$

for large enough $C$. Thus $|lq-kr|\ll(\log R) R^{-3/5}$.
The denominator of $lq-kr$ is at most $R^{2/5}$, forcing
$lq=kr$. In particular $q$ and $r$ have the same sign.

If $q\ne r$, then $|q-r|\ge R^{-2/5}$, $|lq|\ge R^{-1/5}$
and the following integral is $o(1)$ in absolute value.

$$
\frac{B}{q-r}\left(\frac{f(q)}q-\frac{f(r)}r\right)
 =\int_0^1\frac{s(A-(q+r)s)}{D(qs)D(rs)}\,ds.
$$

If $A$ and $q+r$ have opposite signs, or $|A|\ge|q+r|$,
the integrand has constant sign and its integral has magnitude
bounded below by a positive constant, already on $[0,1/2]$.
Hence $A$ has the sign of $q$ and $|A|\le2R^{1/5}$.

But then $z^k=(-1)^k \exp(-2ik\arcsin(A/(2R)))$ is close
to $(-1)^k$, whereas $\gamma_q$ is close to 1. Thus $k$ is
even. The two small arguments have opposite signs and the first
has magnitude at least $k/R$, contradicting (1). We conclude
$q=r$ and $k=l$.

## Scope and checks

The uniqueness argument also works for $h\le R^\delta$ with
any fixed $\delta<1/4$ and $n$ above a large constant depending
on $\delta$. The strict inequality comes from comparing
$R^{2\delta-1}\log R$ with $R^{-2\delta}$. For the counting
theorem we use only $\delta=1/5$. The finite identities in
`check_growth.py` test both the sign in (1) and the norm equation.
The analytic estimates are written proofs.
