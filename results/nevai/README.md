# Where uniqueness fails for the quartic Freud recurrence

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

**Proposed classification.** Fix a starting boundary. Uniqueness holds
for every real parameter if and only if that boundary is nonpositive.
At $A=1$ and $K=-150$ there are at least three distinct positive
solutions. [Lean verifies this counterexample](CHECKS.md#lean-replay).

We believe the classification by starting boundary and the logarithmic
multiplicity bound are new, with moderate confidence. See the
[dated comparison](../../PRIOR-WORK.md#the-quartic-freud-recurrence). The zero-boundary theorem is classical.

Fix $A,K\in\mathbb R$. We seek sequences satisfying

$$
 x_0=A,\qquad x_n>0,\qquad
 n=x_n(x_{n-1}+x_n+x_{n+1}+K)\quad(n\ge1).                 \tag{1}
$$

Let $N(A,K)$ be the number of possible $x_1$, allowing infinity. All
later entries are determined by $x_1$.

**Theorem.** There is always a solution. When $K\ge0$ or $A\le0$ it is
unique. For each fixed $A>0$,

$$
 \liminf_{T\to+\infty}\frac{N(A,-T)}{\log T}
 \ \ge\ \frac{4}{3\log 3}.                                  \tag{2}
$$

In particular the starts $A$ for which there is uniqueness for **every**
real $K$ are exactly the nonpositive ones. The logarithm is natural.
Even $N(1,-150)\ge3$, as certified below. We do not determine the exact
onset of multiplicity for each $A$.

[Nevai's 2013 lecture](https://www-user.tu-chemnitz.de/~potts/cms/cms13/slides/chemnitz_09_2013%3Dnevai%3Dtalk2.pdf#page=78)
states the $K\ge0$ result for arbitrary real $x_0$ on slide 24, gives
a convexity proof of uniqueness on slides 25–28, offers a reward for
extending the proof to $K<0$ on slide 29 and explicitly distinguishes the
known $A=0$ theorem and the $A\ne0$ conjecture on slide 30. The unrestricted
extension is impossible. For all $A\le0$ we give a modification that
transports the comparison to $K=0$ using only finite differential
equations, compactness and elementary estimates. In particular $A=0$
needs no orthogonal polynomial theory. A [finite-array proof](ELEMENTARY.md)
also handles $A=0$ without differential equations. The [prior-work comparison](../../PRIOR-WORK.md#the-quartic-freud-recurrence)
separates this method from the earlier use of the Volterra lattice.

## Shooting with first failures

Put $T=-K$. Try $x_1=b>0$, then iterate
$x_{n+1}=T+n/x_n-x_{n-1}-x_n$ as long as entries from index one
are positive. The first $m\ge1$ with $x_m\le0$ is the exit index.

**Parity lemma.** If two trials have exit indices of opposite parity,
some trial strictly between them yields an infinite positive solution.

Indeed the sets of trials with finite even and odd exits are disjoint
and open in $(0,\infty)$. At a strictly negative exit all entries
through the exit depend continuously on $b$ and have strict signs.
At a zero exit the preceding entries starting at index one stay
positive nearby. On the side where $x_m$ becomes positive, it tends to
zero, so $x_{m+1}$ tends to positive infinity and $x_{m+2}$ to negative
infinity. Thus every nearby trial exits at $m$ or $m+2$. Connectedness
of the interval proves the lemma. For sufficiently small $b>0$ the
exit is at 3, since $x_2$ tends to positive infinity. For sufficiently
large $b$ the exit is at 2. This proves existence for every $A,K$.

For $A=1,T=150$ the following table gives the entries starting at $x_1$
and stopping at the first nonpositive entry. It can be checked by
rational substitution in (1).

| Exit | Positive prefix | First nonpositive |
|---|---|---|
| 3 | $1/2,\ 301/2$ | $-297/301$ |
| 6 | $3/2,\ 889/6,\ 925/2667,\ 16670553/1644650,\ 1438315239823/10280174350$ | $-108384052239475/8990442608240357$ |
| 5 | $297/2,\ 301/594,\ 441631/89397,\ 38592622233/265861862$ | $-8376572627843/114772379457118$ |
| 2 | $150$ | $-149/150$ |

Thus the three successive open intervals with endpoints
$1/2,3/2,297/2,150$ each contain a different successful first entry.
The strict signs also persist on an open neighborhood of $(A,K)$.
[Three-step shooting](MULTIPLICITY.md) proves (2) and gives an
explicit threshold for $2m+1$ solutions.

## A comparison at the end of the transport

Suppose two solutions $x,y$ at the same $K\ge0$ have $y_0\ge x_0$ and
$y_1>x_1$. With $e_n=y_n-x_n$, Nevai's subtraction gives

$$
 e_{n+1}+\left(1+\frac{n}{x_n y_n}\right)e_n+e_{n-1}=0.
$$

In particular $e_2<-e_1$. For $n\ge2$ both entries $x_n,y_n$ are at
most $\sqrt n$, so $2|e_n|\le |e_{n+1}|+|e_{n-1}|$. The successive
differences of $|e_n|$ from index 1 on are nondecreasing, starting
strictly positive. This contradicts $|e_n|\le2\sqrt n$ for $n\ge2$.
The argument deliberately separates the first step since $x_0<0$
can invalidate the square-root bound at $n=1$.

This proves the stated uniqueness for $K\ge0$. Crucially it also
excludes a pair whose boundary entries are weakly ordered and whose
first entries are **strictly ordered in the same direction**.

## Transport of a single solution

Now $A\le0$, $K<0$. Set $k(s)=K+2s$, $0\le s\le S=-K/2$.
Starting with any solution of (1), we construct a differentiable family
$X_i(s)$ satisfying (1) at parameter $k(s)$ with a possibly moving
nonpositive boundary. For $i\ge1$ use the Volterra flow and at index
zero use the following auxiliary law, with dots denoting derivatives.

$$
 \dot X_i=X_i(X_{i-1}-X_{i+1}),\qquad
 \dot X_0=X_0(X_2-X_1-1/X_1).                                \tag{3}
$$

The auxiliary law provides bounds before we know that (1) persists.
Once (1) is proved it will simplify to a polynomial in $X_0,X_1,k$.

### Finite approximations

For $L\ge2$ take the initial values $X_i(0)=x_i$ for $0\le i\le L$,
evolve (3) only on these sites, and put $X_{L+1}=0$ throughout.
Work first on the local interval where $X_i>0$ for $1\le i\le L$.
The zero boundary site stays nonpositive by its multiplicative equation.
For $2\le n\le L$ define

$$
 E_n=\frac12\sum_{i=1}^n X_i^2+\sum_{i=1}^{n-1}X_iX_{i+1}.
$$

The contributions from each neighboring pair cancel in the derivative,
leaving

$$
 \dot E_n=X_0 X_1(X_1+X_2)
           -X_n X_{n+1}(X_{n-1}+X_n)\le0.
$$

Indeed at an internal site $i$ the derivative contribution is
$X_i(X_{i-1}^2-X_{i+1}^2)+X_i^2(X_{i-1}-X_{i+1})$.
The original recurrence gives $x_i\le |K|+\sqrt i$ for $i\ge2$ and
$x_1\le |K|+|A|+1$. Thus $E_n(0)\le C_0 n^2$, and there is a common
constant $C$ with $0<X_i(s)\le Ci$ for all $1\le i\le L$ (use $E_2$
for $i=1$). Also

$$
 |X_0(s)|\le |A|\exp(2Cs).
$$

Each fixed positive site's logarithmic derivative is now bounded on
$[0,S]$ while the solution exists, uniformly in the truncation length.
In particular $X_1$ stays bounded away from zero. Local existence and
continuation for the finite system therefore give solutions up to $S$.

Each fixed coordinate and its derivative are bounded independently of
$L$ on this interval. By Arzelà–Ascoli and a diagonal subsequence the
coordinates converge uniformly, one site at a time. Passing to the
integral equations uses only finitely many neighbors and the lower
bound on $X_1$. This gives a solution of (3) on the half-line, still
positive at every site $i\ge1$, with the same upper bounds.

### Why the recurrence persists

For $i\ge1$ set
$F_i=X_i(X_{i-1}+X_i+X_{i+1}+k)-i$ and put $F_0=0$.
Differentiating and substituting (3) and $\dot k=2$ gives

$$
 \dot F_1=X_0 F_1-X_1 F_2,\qquad
 \dot F_i=X_i(F_{i-1}-F_{i+1})\quad(i\ge2).                  \tag{4}
$$

The first equation is where the auxiliary boundary law matters.
For example after adding $X_1F_2$ to $\dot F_1$ the result is
$X_1(X_0^2+2X_0X_1+kX_0+\dot X_0)=X_0F_1$.
Initially all the defects vanish. To justify propagation through the
infinite system, take constants $D,B>0$ such that, everywhere on $[0,S]$,

$$
 |F_i|\le B(i+1)^2,\qquad
 |\dot F_i|\le Di\max_{1\le j\le i+1}|F_j|.
$$

Such constants exist by the growth bounds and (4). If all $F_i(a)=0$,
put $G_i(s)=\max_{1\le j\le i}|F_j(s)|$. Then
$G_i(a+h)\le Di\int_0^h G_{i+1}(a+r)\,dr$. Iterating $p$ times yields

$$
 G_i(a+h)\le B(i+p+1)^2 {i+p-1\choose p}(Dh)^p.
$$

For each fixed $i$ this tends to zero when $Dh<1$. Finitely many
such intervals cover the transport. Thus (1) holds everywhere
along (3).

### Order at the two boundary sites

Set $u=X_0\le0$ and $v=X_1>0$. Eliminate $X_2$ using $F_1=0$ to get

$$
 \dot u=-u(u+2v+k),\qquad
 \dot v=v(2u+v+k)-1.                                          \tag{5}
$$

Consider two such transports with the same initial $u=A$ and
$v_2(0)>v_1(0)$. Write $U=u_2-u_1,\ V=v_2-v_1$. Then

$$
 \begin{aligned}
 \dot U&=-(u_2+u_1+2v_1+k)U-2u_2 V,\\
 \dot V&=2v_1 U+(2u_2+v_2+v_1+k)V .
 \end{aligned}
$$

Until any first zero of $V$, the first equation with its integrating
factor gives $U\ge0$ since $U(0)=0$ and $-2u_2\ge0$. The second equation
then gives $V(s)\ge V(0)\exp(\int_0^s(2u_2+v_2+v_1+k)\,dr)>0$,
excluding that first zero. At $s=S$ the two sequences contradict the
comparison at $k=0$. This finishes the proof.

Vincent Zhu directed the research. An OpenAI Codex search agent identified
the lecture and suggested truncation and defect propagation for $A=0$.
The lead AI found the obstruction at nonzero boundary, developed the
shooting and multiplicity arguments, and extended the flow and comparison
to nonpositive boundary data. It also developed the finite-array proof.
See [checks and scope](CHECKS.md) for independent AI review and Lean roles.
