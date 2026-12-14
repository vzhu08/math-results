# Closing a window to control escaping mass

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Fix a finite irreducible reversible transition matrix $P$
with stationary law $\pi$. Its period $p$ is one or two.
Use the stationary chain $X$, the count vector $K$ of
$X_0,\ldots,X_{n-1}$, and the shifted count $K'$ after one
step. For $F=F(K)$ write

$$
D_n(F)=\tfrac12\mathbb E(F(K')-F(K))^2.
$$

There is a constant depending only on the fixed kernel such
that, for all $n$,

$$
\mathbb E\!\left[F(K)^2\,\frac{|K-n\pi|^2}{n}\right]
\le C_P\left(\mathbb E F(K)^2+nD_n(F)\right).
\tag{1}
$$

In particular, normalized functions with bounded rescaled
energy cannot put a positive fraction of their squared norm
outside every central-limit box. This supplies the compactness
estimate for [the fixed-kernel spectrum](SPECTRUM.md).

## End blocks

For $1\le l<n$, conditioning on the prefix of length $n-l$ gives

$$
\mathbb E\,\mathrm{Var}(F\mid X_0,\ldots,X_{n-l-1})\le 2l^2D_n(F).
\tag{2}
$$

Indeed shift the whole window $l$ places left on a two-sided
stationary path. The shifted value is conditionally independent
of the missing suffix, so the expected squared shift dominates
the left side. Telescope the $l$ steps and use Cauchy–Schwarz.
Only this endpoint estimate uses the original shift.

## A cycle and a fixed correction

For large $n$ take $N=n$ except when $p=2$ and $n$ is odd.
In that case take $N=n-L$ even for a fixed odd $L$ described
below. Use the cyclic word $x_0,\ldots,x_{N-1}$ with probability
proportional to

$$
\prod_{i\bmod N}P(x_i,x_{i+1}).
$$

The normalizer $\mathrm{tr}(P^N)$ tends to $p$. When $p=2$
condition on the starting class, which has probability $1/2$
in either the cycle or the stationary path. Work separately
for each such class. The cycle law is invariant under rotations
by multiples of $p$.

For period two with odd $n$, choose a vertex $b$ in the
starting class and a spanning tree of the undirected support.
Double all tree edges and write $d_i$ for the resulting degrees.
Take $a_i=d_i/2+1_{\{i=b\}}$, so $L=\sum a_i$ is odd. From
*any* possible last state of the cycle we can append a word
of length $L$ and count $a$. To see this, start the word at
a neighbor $c$ of that last state. If $c=b$, take the doubled
tree Euler circuit based at $b$, writing both endpoints.
Otherwise along the even tree path from $c$ to $b$ alternate
multiplicity changes $-1,+1,\ldots,-1,+1$. The graph stays
connected and the degrees change by $-1$ at $c$, $+1$ at $b$.
An Euler trail from $c$ to $b$ has precisely the prescribed
vertex counts. All steps are available because support is
symmetric. In the other cases set $a=0$ and $L=0$.

Let $K^\circ$ be the cycle count and $U=F(K^\circ+a)$.
Append one fixed choice of the prescribed word for each possible
last state. This law on length-$n$ paths is dominated by a
constant times stationary path law. Indeed, the ratio is bounded
by the reciprocal of $\pi(x_0)$, the normalizer and the product
of at most $L$ positive transition probabilities, up to a factor
$p$. In particular $\|U\|_2^2\le C_P\mathbb E F^2$. For any
cyclic interval $I$ of $l\le N/2$ sites,

$$
\mathbb E_\circ\,\mathrm{Var}_\circ(U\mid x_{I^c})
 \le C_P(l+L+p)^2D_n(F).
\tag{3}
$$

Rotate by a multiple of $p$ so that $I$ lies in the last
$l+p-1$ cycle sites. The count and the correction are unchanged.
Predict $U$ using the stationary conditional mean on the shared
prefix of length $N-l-p+1$. Use domination, (2) and the
least-squares property of the cycle conditional expectation.

## A second moment under the squared test function

Fix a letter observable $g$ of mean zero in *each* periodic
class, and set $S=\sum_i g(x_i)$ on the cycle. For a site $i$
write $B_r$ for the cyclic interval of radius $r$ about $i$
and

$$
G_r=\mathbb E_\circ[g(x_i)\mid x_{B_r^c}],\qquad G_{-1}=g(x_i).
$$

There are constants $C<\infty$, $\delta<1$ depending only on
$P,g$ with $\|G_r\|_\infty\le C\delta^r$ for
$0\le r\le R=\lfloor N/5\rfloor$. Indeed, conditional on the
two neighboring exterior letters $y,z$, the law at $i$ has
weights $P^{r+1}(y,x)P^{r+1}(x,z)/P^{2r+2}(y,z)$. On each
compatible class the powers converge exponentially to the
corresponding class-stationary probabilities. For large $r$
the denominator is uniformly positive on the allowed pairs.
The bounded smaller radii cost only a constant.

Put $M=\|U\|_2$ and $Z=\|SU\|_2$ in cycle law. In
$\mathbb E_\circ[(G_{r-1}-G_r)SU^2]$ one can subtract a
conditionally resampled copy $S'U'^2$ of $SU^2$ given
$x_{B_r^c}$, independent of the original block given its
exterior. Since $|S-S'|\le C(r+1)$,

$$
\mathbb E_\circ|SU^2-S'U'^2|
\le C(r+1)M^2 +2 Z\|U-U'\|_2.
$$

For this bound write the difference as
$(SU+S'U')(U-U')+(S-S')UU'$.
By (3), $\|U-U'\|_2\le C_P(r+1)\sqrt{D_n(F)}$.
Telescope from $G_{-1}$ to $G_R$, estimating the residual by
$C\delta^R ZM$. Sum over sites to get

$$
Z^2\le Cn\left(M^2+ Z\sqrt{D_n(F)}+\delta^R ZM\right)
 \le \tfrac12 Z^2+C'(nM^2+n^2D_n(F)).
$$

Apply this to indicators centered in each class. The cycle has
exact class totals $N/p$. We obtain
$\mathbb E_\circ[|K^\circ-N\pi|^2U^2]\le
C_P(n\mathbb E F^2+n^2D_n(F))$.

## Return to the path

Choose a fixed large $b_0$ so every compatible transition of
length $b_0+1$ is positive. In the original path keep the first
$N-b_0$ letters, and sample a bridge of $b_0+1$ steps from the
last retained state to the first. Its interior gives the remaining
$b_0$ cycle letters. Compatibility is automatic since $p\mid N$.
The resulting cycle law is bounded by a constant times the above
cycle law, by cancellation of path weights and the uniform
positive lower bound on the bridge denominator.

Append the same fixed correction. The resulting path differs
only in the last $b_0+L$ sites, and is dominated by a constant
times stationary law. Comparing both values with the stationary
conditional mean on the common prefix gives
$\mathbb E|F(K)-U|^2\le C_PD_n(F)$ by (2). The two count vectors
differ by a bounded amount and always lie within $O(n)$ of
their centers. Using the cycle bound on $U$ and the deterministic
$O(n)$ bound on the error term proves (1). Finitely many small
$n$ are covered by increasing the constant.

All estimates can be taken uniform on a compact family with a
common irreducible support and all its positive probabilities
bounded below. They need not be uniform towards a reducible
kernel.
