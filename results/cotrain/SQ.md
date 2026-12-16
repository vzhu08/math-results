# A bounded-query learner for halfspaces

**Vincent Zhu** (research direction) · AI-assisted proof · 16 December 2026

Here are details of the statistical query primitive used in
[the pair algorithm](README.md). Learnability in this model is classical.
See [Blum, Frieze, Kannan and Vempala, Theorem 1 and remark](https://www.math.cmu.edu/~af1p/Texfiles/learn.pdf#page=3).
We include a derivation to specify the treatment of adaptive answers.

We have fresh unlabeled draws and can ask for expectations of functions
in $[-1,1]$ of the point and its binary label, up to an additive tolerance.
For error $\eta$ and failure probability $\beta$ in $(0,1/4]$, time is
polynomial in dimension, input bit bound and $1/\eta,1/\beta$.
The following explicit inverse polynomial works for **every** valid reply,
including adaptive replies that depend on the history. Take the two input parameters
as dyadics rounded down within a factor two if needed. Require polynomial
time access to $O(\log(1/\rho))$ fractional bits of each bounded reply
for the $\rho$ below, enough to round within $\rho/32$. This is available
directly with the rational estimates in the pair algorithm. Subsequent
LP data and comparisons are rational, including the threshold grid. Use
fresh independent draws after each choice of region. No oracle has access to future coins.

## A bounded change of coordinates

Append a 1 and clear denominators at each point by a positive multiplier.
The resulting integer vectors in dimension $D=d+1$ have entries at most
$2^B$ in absolute value for a known polynomial $B$ in the input bit bound
and $d$. There is a separator $w$ with $y w^T x\ge1$ everywhere and
$\|w\|_2\le H=(2D\,2^B)^{4D+4}$. Indeed the domain is finite, so any
positive boundary ties can be made strict by shifting the intercept, then
we can scale. Keep a basis of columns of the signed constraint matrix and
zero the other weights. The resulting feasible polyhedron has no lines,
hence a vertex. Cramer's rule on active rows and the determinant bound
$D!\,2^{BD}$ suffice. This is only an existence argument.

For any current unlabeled distribution draw $n$ points. Starting with all
indices $I$, put
$$
 A=H^{-2}I_D+n^{-1}\sum_{i\in I}x_i x_i^T.
$$
Choose $L$ a power of four larger than
$8D\log(1+D\,2^{2B} H^2)$ and at most a polynomial in $D,B$
(use the next power above eight times $D$ times the bit length).
While some $x_i^T A^{-1}x_i>L$ among retained points, remove that
index and recompute. Each deletion multiplies the determinant by
$1-x_i^T A^{-1}x_i/n<\exp(-L/n)$. The initial determinant divided
by the final one is at most $(1+D\,2^{2B}H^2)^D$, by the ridge and
the initial operator norm. Fewer than $n/8$ points are deleted.

By rational triangular diagonalization followed by powers of two scaling
choose $T$ with $I_D\preceq TAT^T\preceq4I_D$. In particular
$\|Tx\|^2\le 4x^TA^{-1}x$. Set $z(x)=Tx/(2\sqrt L)$ if
$\|Tx\|\le2\sqrt L$, and zero otherwise. All retained points pass.
Let $v=T^{-T}w$, $u=v/\|v\|_1$ and
$S=n^{-1}\sum_{i\in I}(w^Tx_i)^2\ge7/8$. Then
$\|v\|_1^2\le D w^T A w\le D(1+S)\le 3DS$.
The empirical mean of $(u^Tz)^2$ is at least $1/(12LD)$.
Moreover $y u^Tz=|u^Tz|$ everywhere.

With high probability the true mean of $|u^Tz|$ is therefore at least
$\alpha=1/(24LD)$. Indeed threshold sets of positive levels of
$|u^Tz|$ are intersections of an ellipsoid with a union of two halfspaces.
Their VC dimension is polynomial in $D$ by lifting to degree two and
multiplying the three growth-function bounds. Uniform deviation at most
$\alpha$ for their probabilities transfers to the means by integration
over $[0,1]$. Choose $n$ by this standard VC uniform convergence bound.
It is polynomial since $\alpha$ was fixed before sampling.
Rational inverses and an LDL decomposition have polynomial bit length
by minors. The clipping test uses squared norms only.

## Selective prediction

Let $R$ be the residual region, initially the entire domain. Stop and
assign an arbitrary sign there when an unlabeled estimate of its mass
within $\eta/8$ is at most $5\eta/8$. Otherwise its mass is at least
$\eta/2$. Apply the change of coordinates to fresh unlabeled draws
conditioned on $R$ by rejection sampling.

Put $\rho=\alpha\eta^2/8$. Over $\|a\|_1\le1$ maximize the concave score
$$
 J(a)=E[1_R\{Y a^Tz-(1-\eta/2)|a^Tz|\}].
$$
At $u$ this is at least $2\rho$. Estimate each linear coefficient
$E[1_R Y z_i]$ by SQ at tolerance $\rho/16$, giving uniform score
error at most $\rho/16$ for that term. Estimate the absolute value
term on fresh unconditional unlabeled draws uniformly within $\rho/8$.
The same VC argument applies with $R$ and $T$ fixed. Optimize the
empirical objective by rational linear programming, using an upper
variable for each absolute value and the negative sign in the objective.
Its maximizer has true score at least $\rho$. Round SQ replies to a
polynomial bit grid if needed, allowing an additional $\rho/16$ error.

Write $t=a^Tz$. At a threshold $h$ in $(0,1]$ the score
$$
 E[1_R 1_{|t|\ge h}(\eta/2-2\,1_{Y\ne\operatorname{sign}(t)})]
$$
integrates to $J(a)$ over $h$. A uniform right-endpoint grid of step
at most $\rho/8$ changes the average by at most $\rho/4$ since each
example has one jump of size at most two. Estimate each score divided
by two by SQ within $\rho/32$ and allow another $\rho/32$ rounding.
Taking the best estimate gives true score at least $\rho/2$.
The selected part of $R$ thus has unconditional mass at least $\rho/2$
and conditional sign error at most $\eta/4$. Predict there using
$\operatorname{sign}(t)$ and delete that part from $R$.

Cap at $\lceil4/\rho\rceil$ rounds. On the good events the cap suffices,
and the covered errors plus residual mass sum to at most $\eta$.
Give each round four failure allowances, for the mass estimate, getting
enough conditional points, the change of coordinates and the absolute
value estimate. Divide $\beta$ equally among all allowances. A polynomial
cap for rejection sampling follows by a binomial tail with success
probability at least $\eta/2$. Abort with a default answer if any cap is
exceeded. Uniform concentration, conditionally on the past each time,
works for every admissible adaptive oracle. Take $\tau=\rho/32$ for
all calls. The successive regions and sign rules can be evaluated as
a list of polynomial length, with rational data of polynomial bit size.
