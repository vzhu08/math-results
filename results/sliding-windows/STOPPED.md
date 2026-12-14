# A sharp stopped inequality for finite killed chains

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the argument and supporting checks.
See the [main note](README.md) for the assumptions and scope.
We believe the [sharp constant for this stopped inequality](../../PRIOR-WORK.md#stopped-chain-inequality)
is new.

Let $Q$ be any nonnegative substochastic matrix on $d\ge1$
states with spectral radius $\rho<1$, killing probabilities
$\kappa=\mathbf1-Q\mathbf1$ and $\gamma=1-\rho$. Start in any
live state, and let $T$ be the number of live letters before
killing. A real process $Y_t$ starts at $Y_0=0$ and at time
$t\le T$ can use the first $t$ letters. The next transition,
including killing, must retain law $Q,\kappa$ given this history.
Then

$$
\mathbb E\sum_{t=1}^T(Y_t-Y_{t-1})^2
 \ \ge\ L_d(\rho)\,\mathbb E Y_T^2 .
\tag{1}
$$

The largest universal constant at fixed $d,\rho$ is

$$
H(x)=x-\frac{x^2}{\gamma(1+x)},\qquad
u=\rho^{-1/2}-1,\qquad L_d(\rho)=H^{\circ d}(u)
\quad(0<\rho<1).
$$

At $\rho=0$ it is $1/d$. In particular, setting $q_0=1/4$,
$q_{r+1}=q_r(1-q_r)$,

$$
L_d(\rho)\ge\gamma q_{d-1},\qquad
\lim_{\rho\uparrow1}L_d(\rho)/\gamma=q_{d-1}.
\tag{2}
$$

This recursion was introduced for nested rare-state examples in
[Xiang and Zhang, Theorem 1.4](https://arxiv.org/pdf/2609.27836v3#page=6).
See [RARE](RARE.md) for its optimality in the full limiting
excursion problem, even under reversibility and with count tests.

## A bounded potential

Suppose first $0<\rho<1$. Write $b(x)=x^2/(1+x)$.
We claim that for every $0<\lambda<L_d(\rho)$ there are
$0\le v_i\le u$ with

$$
\frac{v_i}{1+v_i}=\lambda\kappa_i+(Qv)_i.
\tag{3}
$$

Start all coordinates at $\lambda$ and iterate the map

$$
v_i\longmapsto\min\{u,\ \lambda\kappa_i+(Qv)_i+b(v_i)\}.
$$

It is increasing in all coordinates and the first step increases
them weakly. The limit is a fixed point satisfying
$(I-Q)v\le\lambda\kappa+b(v)$. We must rule out clipping.

Relabel states so that $v_1\le\cdots\le v_d$, and put $v_0=\lambda$.
For every $r$ we have

$$
H(v_r)\le v_{r-1}.
\tag{4}
$$

Indeed $H$ increases on $[0,u]$ and $H(x)\le x$, so a violation
implies $v_r>v_{r-1}$. On $J=\{r,\dots,d\}$ put
$x_i=v_i-v_{r-1}>0$. Subtracting the constant $v_{r-1}$,
the inequalities on $v$ give

$$
((I-Q_{JJ})x)_i\le b(v_i)<\gamma x_i.
$$

The first inequality uses $\lambda\le v_{r-1}$ and all the
deleted coordinates being at most $v_{r-1}$. The strict one
uses $H(v_i)\ge H(v_r)>v_{r-1}$. This would give
$Q_{JJ}x>\rho x$, impossible by the spectral radius bound. Iteration would grow at least as fast as $(\rho+\epsilon)^k$
for some $\epsilon>0$ while $Q^k$ dominates the embedded
powers of $Q_{JJ}$. Thus (4) holds. If $v_d=u$, iterating
(4) gives $L_d(\rho)\le\lambda$. This proves (3).

## Summing squares

Use the exact identity

$$
(b-a)^2+v a^2-\frac{v}{1+v}b^2
 =\frac{(b-(1+v)a)^2}{1+v}.
\tag{5}
$$

At time $t$ use $v=v_{X_t}$, $a=Y_{t-1}$ and $b=Y_t$.
By (3) the terms on the left telescope in expectation. Up to a
deterministic horizon $N$ the energy equals the sum of the
expected right sides plus

$$
\lambda\mathbb E[1_{\{T\le N\}}Y_T^2]
+\mathbb E[1_{\{T>N\}}v_{X_{N+1}}Y_N^2].
$$

Assume the energy finite, since otherwise (1) is immediate.
Drop the nonnegative remainder and let $N\to\infty$, then
$\lambda\uparrow L_d(\rho)$. When $\rho=0$ the chain lasts
at most $d$ steps by nilpotence, and Cauchy–Schwarz suffices.
A deterministic path of $d$ states with $Y_t=t$ is sharp there.

## Sharpness

Take $Q_{ii}=\rho$, $Q_{i,i-1}=\gamma$ for $i>1$, with
killing at 1 and start at $d$. Put $v_d=u$,
$v_{i-1}=H(v_i)$ for $i=d,\ldots,1$. Then (3) holds with
$\lambda=v_0=L_d(\rho)$. On visiting a live letter $i$,
multiply by $1+v_i$, with two adjustments. Use $Y_1=1$
and replace the multiplier at $d$ by $z\in(1,1+u)$.
The holding counts are independent geometric variables, so all
sums converge for each such $z$. By (5) slack is incurred
only at the first letter and the additional visits at $d$.
Its expectation is

$$
\frac1{1+u}\left(1+\frac{\rho(1+u-z)^2}{1-\rho z^2}\right).
$$

The endpoint second moment is at least
$\gamma/(1-\rho z^2)$. Thus the quotient tends to $L_d(\rho)$
as $z\uparrow1+u$. The identity at infinite horizon is valid
here since the expected sum of all live $Y_t^2$ is finite.

Finally $H(u)=\gamma/(1+\sqrt\rho)^2$. Furthermore
$H(\gamma y)/\gamma=y-y^2/(1+\gamma y)$, and $H$ maps $[0,u]$
increasingly into itself. Iteration gives (2).
