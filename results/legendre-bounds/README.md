# A phase proof of uniform Gauss–Legendre inequalities

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Written.** The original upper bounds in Conjectures 3 and 7 were disproved earlier. High-precision tests accompany the written argument.

[Results index](../../README.md) · [Finite checks](check.py) · [Lean proof of the finite sum](moment/README.md) · [Lean proof of the integral transfer](deficit/README.md)

This is a mathematical proof for review. It concerns Conjectures 1 and 6 and two corrected inequalities in [Óscar López Pouso and Javier Segura, *Uniform relations between the Gauss–Legendre nodes and weights* (2025)](https://link.springer.com/article/10.1186/s13660-025-03283-w). The two original upper bounds in Conjectures 3 and 7 were already disproved by [Cinna Davis in AI-assisted work](https://itsdavis.com/solved-conjectures/results/lopez-pouso-segura-quadrature/proof/). We use that work for context. No assertion of historical priority is intended.

## Results

Take the $n$-point Gauss–Legendre rule on $[-1,1]$ with nodes $x_1<\cdots<x_n$ and weights $w_i$. Write

$$
\kappa=n+\tfrac12,\quad h=\pi/\kappa,\quad
\bar z_i=-1+\sum_{j\le i}w_j,\quad
z_i=(\bar z_{i-1}+\bar z_i)/2,\quad
\bar x_i=(x_i+x_{i+1})/2,\quad
\alpha_i=2\sum_{j>i}x_jw_j.
$$

Use $1\le i\le n$ for the nodes and $1\le i<n$ for the intermediate nodes. Ratios of two zeros at the center are omitted.

**Theorem.** The following bounds hold in every degree.

$$
0<1-x_i^2-(w_i/h)^2<\frac1{4\kappa^2}.
\tag{1}
$$

$$
\frac{\sin h}{h}<\frac{\bar x_i}{\bar z_i}<1 .
\tag{2}
$$

$$
1<\frac{x_i}{z_i}<\frac{\tan(h/2)}{h/2},
\qquad
1<\frac{\alpha_i}{1-\bar z_i^2}<\frac{\tan(h/2)}{h/2}.
\tag{3}
$$

In particular (1) proves the uniform circle inequality of Conjecture 1. Since $\sin h/h>1-h^2/6$, (2) strengthens Conjecture 6. Formula (3) replaces the upper bounds of Conjectures 3 and 7, preserving the asymptotically best leading constants. Interlacing in Conjecture 4 follows as well. The sharp asymptotic constants after scaling the differences by $\kappa^2$ are respectively $1/4,\pi^2/6,\pi^2/12,\pi^2/12$. The last two are not upper bounds in finite degree. We also obtain a uniform fourth-order correction on compact subintervals for the first two node ratios.

**Prior work checked on December 12, 2026.** [Förster and Petras](https://www.jstor.org/stable/2008803) give the strict positivity in (1) and a bound with twice the conjectured constant. See the proof of [Brass and Petras, Theorem 6.3.4](https://citeseerx.ist.psu.edu/document?doi=9095fd88da665c131719054c012848a3af0a706f&repid=rep1&type=pdf#page=186) and their Theorem 6.4.2 for classical interlacing. Compare the interior asymptotics of [Gil, Segura and Temme, §2.2](https://arxiv.org/html/2509.16716v2#S2.SS2). The [Davis catalogue](https://itsdavis.com/solved-conjectures/catalogue/) covers Conjectures 2, 3, 5, 7 and 8. Its Bessel bounds concern the limiting sequences. Our searches of indexed papers, public proofs and AI-assisted work did not locate the two full finite-degree bounds in (1) and (2). The [related Morel scheme paper](https://www.tandfonline.com/doi/full/10.1080/23324309.2025.2492685) was not available in full during these checks.

## 1. A positive integral for the phase speed

Use $P_n$ normalized by $P_n(1)=1$, $\mathsf Q_n$ for the real Ferrers function on $(-1,1)$, and $Q_n$ for the ordinary Legendre function of the second kind on $(1,\infty)$. Define $v=1-x^2$ and

$$
C_n(x)=\mathsf Q_n(x)^2+\frac{\pi^2}{4}P_n(x)^2 .
$$

The [Nicholson-type identity, DLMF 18.17.7](https://dlmf.nist.gov/18.17.E7), with $t=1+2s^2/v$ substituted in its integral, gives

$$
C_n(x)=2\int_0^\infty \frac{Q_n(1+2s^2)}{\sqrt{v+s^2}}\,ds.
\tag{4}
$$

See also [Cohl and Durand, equation (6.5)](https://arxiv.org/pdf/2508.08085#page=28). Neumann's formula and integration by parts in Rodrigues' formula give, for $u>1$,

$$
Q_n(u)=\frac12\int_{-1}^1\frac{P_n(t)}{u-t}\,dt
=\frac1{2^{n+1}}\int_{-1}^1\frac{(1-t^2)^n}{(u-t)^{n+1}}\,dt>0 .
$$

We use the ordinary normalization, which is $n!$ times [Olver's normalization in DLMF 14.12.13](https://dlmf.nist.gov/14.12.E13). Integrating first in $s$ gives

$$
\int_0^\infty Q_n(1+2s^2)\,ds
=\frac{\pi}{4\sqrt2}\int_{-1}^1 \frac{P_n(t)}{\sqrt{1-t}}\,dt
=\frac{\pi}{4\kappa}.
$$

The interchange is absolutely integrable. For the last integral use Rodrigues' formula followed by $n$ integrations by parts and a beta integral, giving $2\sqrt2/(2n+1)$. At the upper endpoint the boundary products vanish as $O((1-t)^{1/2})$.

Give $S>0$ probability density $(4\kappa/\pi)Q_n(1+2s^2)$. Put

$$
A(v)=\frac{2\kappa}{\pi}\sqrt v\,C_n(x)
=\mathbb E\sqrt{\frac v{v+S^2}},\qquad
B(v)=v(1-A(v)^2).
$$

For independent copies $S_1,S_2$ and an independent arcsine variable $U$ on $(0,1)$ put $R=US_1^2+(1-U)S_2^2$. The elementary beta integral for $1/\sqrt{ab}$ gives

$$
B(v)=\mathbb E\frac{vR}{v+R},\quad
B'(v)=\mathbb E\frac{R^2}{(v+R)^2},\quad
B''(v)=-2\mathbb E\frac{R^2}{(v+R)^3}.
\tag{5}
$$

Thus $B$ is positive, increasing and concave, with $0<B'(v)<B(v)/v<1$. Differentiation under the integral is justified on compact subsets of $v>0$ by boundedness of the differentiated kernels. The same beta-integral idea applied to the Bessel analogue appears in [Davis's work on the limiting sequences, §2 and §8](https://itsdavis.com/solved-conjectures/results/lopez-pouso-segura-bessel/proof/).

## 2. The center controls the circle deficit

Write $A_n=A(1)$, displaying its degree. Parity, the three-term recurrence and the center values $P_0(0)=1$, $\mathsf Q_1(0)=-1$ give

$$
A_{2j}=\frac{\pi(2j+1/2)}2\,c_j^2,\qquad
A_{2j+1}=\frac{2(2j+3/2)}{\pi(2j+1)^2c_j^2},
\qquad c_j=4^{-j}\binom{2j}j .
$$

Both subsequences tend to 1 by Wallis' formula. For $n\ge1$ set $D_n=\kappa A_n/\sqrt{n(n+1)}$. The center recurrence gives

$$
\left(\frac{D_{n+2}}{D_n}\right)^2
=\frac{(2n+5)^4(n+1)^5 n}{(2n+1)^4(n+2)^5(n+3)}<1 .
$$

The denominator minus numerator is $24n^5+180n^4+510n^3+675n^2+415n+96$. Hence $D_n>1$ on both parity classes. The displayed quotient differs from 1 by $O(n^{-5})$, so summing logarithms to infinity gives $D_n=1+O(n^{-4})$. We conclude that

$$
0<B(v)\le B(1)=1-A_n^2<1/(4\kappa^2),
\qquad B(1)=1/(4\kappa^2)+O(\kappa^{-4}).
\tag{6}
$$

The [Ferrers Wronskian](https://dlmf.nist.gov/14.2.E4) is $P_n\mathsf Q'_n-P'_n\mathsf Q_n=1/v$. At a root $x_i$, the Gauss weight formula gives $w_i=2/(vP'_n(x_i)^2)=2v C_n(x_i)$. Thus $1-x_i^2-(w_i/h)^2=B(1-x_i^2)$, proving (1). The odd-degree center proves asymptotic sharpness.

## 3. Place the nodes on a uniform grid

Take the continuous argument of $P_n(x)+(2i/\pi)\mathsf Q_n(x)$, subtract its value at zero and divide by $\kappa$. Denote the resulting coordinate by $u$. The Wronskian makes it strictly increasing, with inverse $X$ satisfying

$$
y(u):=X'(u)=\frac{2\kappa}{\pi}(1-X^2) C_n(X)
=\sqrt{1-X^2-B(1-X^2)}.
$$

The derivative of the argument is even, so $X$ is odd. Successive roots of $P_n$ correspond to successive crossings of the imaginary axis, hence to phase increments of $\pi$. Therefore

$$
u_i=(i-(n+1)/2)h,\quad X(u_i)=x_i,\quad h y(u_i)=w_i .
\tag{7}
$$

On the full node interval $[-u_n,u_n]$, define $g(u)=X(u)B'(1-X(u)^2)$. Differentiating and using (5) gives

$$
X''+X=g,\qquad
g'=y(B'-2X^2 B'')>0,\qquad y''+y=g'.
\tag{8}
$$

In particular $X$ is increasing and strictly concave on the positive half. We have $0<g(u)<X(u)/8$ there. Indeed

$$
\frac1{1-x_n}\le \sum_i\frac1{1-x_i}=\frac{P_n'(1)}{P_n(1)}=\frac{n(n+1)}2,
$$

so $1-X^2\ge1-x_n^2\ge2/(n(n+1))$. Now apply (5) and (6). Also $u_n<\pi/2$ and variation of constants in (8) gives $X(u)\ge y(0)\sin u$ for $0\le u\le u_n$.

## 4. Intermediate nodes

Suppose $\bar z_i>0$ with $i<n$. Set $U=u_i\ge0$ and take the symmetric grid of centers $c=-U,-U+h,\ldots,U$. Symmetry and telescoping give

$$
2\bar z_i=\sum_c h y(c),\qquad
2\bar x_i=\sum_c \frac{X(c+h)-X(c-h)}2 .
\tag{9}
$$

By variation of constants, each term in the second sum is

$$
\sin h\, y(c)
+\frac12\int_0^h\sin(h-t)\,[g(c+t)-g(c-t)]\,dt .
$$

The correction is strictly positive by (8). This proves the lower bound of (2).

For the upper bound use the exact symmetric Taylor remainder

$$
h y(c)-\frac{X(c+h)-X(c-h)}2
=\frac14\int_{-h}^h(h-|t|)^2\,[y(c+t)-g'(c+t)]\,dt .
$$

The sum of the translated kernels $K(u)=\sum_c(h-|u-c|)_+^2$ is at most $h^2$ everywhere, vanishes outside $[-U-h,U+h]$, and is at least $h^2/4$ on $[-U-h/2,U+h/2]$ by nearest-center distance. Consequently

$$
\int K(y-g')\ge
2h^2\left(\frac14 X(U+h/2)-g(U+h)\right)>0.
$$

Here concavity gives $X(U+h/2)\ge X(U+h)/2$, whereas $g(U+h)<X(U+h)/8$. This includes the case of a single center at zero. Reflection proves (2) on the other half.

## 5. Nodes and partial moments

Suppose $x_i>0$, set $U=u_i$, and use the consecutive grid intervals in $[-U,U]$. The integral of $y$ is $2x_i$ and the composite trapezoidal sum is $2z_i$ by (7) and symmetry.

On a grid interval $[a,a+h]$, the solution of $Y''+Y=0$ with the two endpoint values of $y$ lies strictly above $y$ in the interior. Indeed $Y-y$ has zero boundary data and $-(Y-y)''-(Y-y)=g'>0$. The Dirichlet Green function is positive for $h<\pi$, with kernel $\sin(s_<)\sin(h-s_>)/\sin h$ in coordinates measured from $a$. Integrating the sine interpolant gives $\tan(h/2)(y(a)+y(a+h))$. This proves $x_i/z_i<\tan(h/2)/(h/2)$.

For the reverse inequality let $W(u)=(u-a)(a+h-u)$ on each grid interval. Integration by parts gives

$$
2(x_i-z_i)=\tfrac12\int_{-U}^U W(y-g')\,du .
$$

Put $W_0=h^2/4$. Then $0\le W\le W_0$, its average on each cell is $2W_0/3$, and $y\le y(0)$. Hence

$$
\int W y\ge 2 W_0(X(U)-U y(0)/3)
\ge 2 W_0 X(U)(1-\pi/6),
\qquad
\int W g'\le 2W_0 g(U)<2W_0 X(U)/8 .
$$

For the second inequality in the first chain use $X(U)\ge y(0)\sin U\ge2U y(0)/\pi$. This proves the strict lower bound in (3).

For $\bar z_i\ge0$, telescoping gives $1-\bar z_i^2=2\sum_{j>i}z_jw_j$. The moment ratio in (3) is therefore a positively weighted average of the ratios $x_j/z_j$ for $j>i$. For negative $\bar z_i$ reflect the index. This proves (3) in full.

The interlacing $\bar z_{i-1}<x_i<\bar z_i$ also follows. For positive $x_i$ the lower inequality follows from $z_i<x_i$, and the upper one from $x_i<\bar x_i<\bar z_i$ or $\bar z_n=1$. The remaining cases follow from symmetry. Interlacing is also a classical consequence of the Chebyshev–Markov–Stieltjes inequalities.

## 6. Sharp leading constants and fourth-order terms

For each fixed $\epsilon>0$, uniformly on $v\in[\epsilon,1]$, one has

$$
B'(v)+|B''(v)|=O_\epsilon(\kappa^{-4}).
\tag{10}
$$

Here is a convenient verification. The density in §1 and Rodrigues' positive integral show that $S^2$ has the law of $U_1 V_1$ with independent factors, where $U_1$ has beta parameters $(1/2,n+1)$ and $V_1$ has beta-prime parameters $(1/2,n+1/2)$. Indeed set $u=(1-t)/2$, then $s=\sqrt{u v_1}$ in the double integral. The resulting density is proportional to
$u^{-1/2}(1-u)^n v_1^{-1/2}(1+v_1)^{-n-1}$. Thus $\mathbb E S^4=O(n^{-4})$ for $n\ge2$ by the elementary beta moments, and $\mathbb E R^2\le\mathbb E S^4$ by convexity. Formula (5) proves (10).

Consequently $0<g'\le O_\epsilon(h^4)y$ on compact subintervals of $-1<X<1$. In (9) the sine correction per center is at most $O_\epsilon(h^7)$ by integration, since $y\le1$. On these compact sets $y$ is uniformly bounded below in large degree by (6). It follows that $\bar x_i/\bar z_i=\sin h/h+O_\epsilon(h^6)$ there. In the trapezoid argument the integral of the positive Green kernel over both variables on one cell is $O(h^3)$. Thus the error in replacing $y$ by its sine interpolant, integrated over a cell, is also $O_\epsilon(h^7)$. Division by the trapezoid sum yields $x_i/z_i=\tan(h/2)/(h/2)+O_\epsilon(h^6)$. These estimates hold even for the nonzero ratios nearest the center, since the errors and denominators both scale with the number of cells. Explicitly,

$$
\frac{\bar x_i}{\bar z_i}=1-\frac{h^2}{6}+\frac{h^4}{120}+O_\epsilon(h^6),
\qquad
\frac{x_i}{z_i}=1+\frac{h^2}{12}+\frac{h^4}{120}+O_\epsilon(h^6).
$$

For the first expansion take both adjacent nodes in the compact interval. All intervening arguments of $X$ then lie in the same or a larger fixed compact subinterval by symmetry and monotonicity. This proves the two sharp leading constants.

For the moment ratio take even $n$ and $i=n/2$. The positive weights $2z_jw_j$ for $j>i$ sum to one. The weight of terms with $x_j>1-\epsilon$ is bounded by $2\sum_{x_j>1-\epsilon}w_j$, tending to $2\epsilon$ by weak convergence of the Gauss rules to Lebesgue measure. This convergence follows from polynomial exactness, positivity and uniform polynomial approximation. On the remaining terms the normalized excess $(x_j/z_j-1)/h^2$ tends uniformly to $1/12$. Since the other terms have nonnegative excess, the lower limit of the weighted average is at least $(1-2\epsilon)/12$. Let $\epsilon\downarrow0$ and use (3) for the upper limit. This proves the last sharpness assertion. ∎

## Verification

The [Lean supplement](moment/README.md) of 23 December 2026 checks the
last summation in Section 5 for $\bar z_i\ge0$.
[`LegendreMoment.partial_moment`](moment/AstraLive/Solution.lean)
assumes both strict node bounds. It proves the telescoping identity
and transfers those bounds to the moment ratio. Deriving the node
estimates, identifying the quadrature data and reflecting the remaining
indices are steps in the written argument.

The [second Lean supplement](deficit/README.md) checks the transfer in
equation (6).
[`LegendreDeficit.all_node`](deficit/AstraLive/Solution.lean) proves
strict positivity and the upper bound throughout the interval assuming
a positive, integrable probability-measure representation and the center
bound. Deriving the representation, center bound and identification with
the quadrature weights are separate steps.

For finite numerical checks, run `python -B check.py` here. The
[script](check.py) checks 44 degrees at 80 decimal digits.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. OpenAI Codex prepared the formal statement and GPT-6.3 Astra generated the Lean proof. Prior results are credited where used.
