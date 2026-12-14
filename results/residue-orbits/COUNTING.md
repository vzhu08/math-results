# Counting simultaneous residue sets and constraining collisions

**Vincent Zhu** · Research direction · 14 December 2026

AI assistance from GPT-6.3 Astra for the argument and checks.

Put $r(n)=|A(n)|-2$ for $n\ge3$ in
[Cherukupally, arXiv:2603.17434v2](https://arxiv.org/pdf/2603.17434v2#page=5).
By the [descent](SHIFTS.md), $r(n)$ counts the pairs
$(i,P)$ with $i\ge2$, $P\ge3$, $n=G_i(P)=U_{i+1}(P)$.
One index permits at most one parameter. Indeed the successive
ratios starting with $P$ increase strictly with $P$, by the map
$t\mapsto P-1/t$. Also

$$
(P-1)^i<G_i(P)\le P^i.
$$

We give pointwise and distributional improvements to Corollary 3.5
and §4. The proposed upper bound $r(n)\le1$ remains open.

## A bound for the second-largest index

Write $L=\log n$. For any representations with $i>j$,

$$
ij^2\le 2\cdot10^{15}L^2(1+\log(i+1)).
\tag{1}
$$

In particular

$$
r(n)\ll(\log n)^{2/3}(\log\log n)^{1/3}
\quad(n\to\infty).
$$

In fact all but the largest index are bounded by the cube root of
the right side of (1) evaluated at $i=\log_2 n$. If one parameter
$P$ is fixed, its index is at least $L/\log P$, improving the
multiplicity bound along its orbit to $O_P(\sqrt{L\log L})$.
These are effective asymptotic bounds. The large constant makes
the source's elementary estimate preferable at ordinary sizes.

Let $U_{i+1}(P)=U_{j+1}(Q)=n$, so $P<Q$. Set

$$
D=P^2-4,\quad E=Q^2-4,\quad
\alpha=(P+\sqrt D)/2,\quad \beta=(Q+\sqrt E)/2,
$$

$$
B=\alpha^{i+1}/\sqrt D,\qquad C=\beta^{j+1}/\sqrt E .
$$

The recurrence gives $B(B-n)=1/D$, $C(C-n)=1/E$.
Both numbers lie in $(n,n+1/(5n))$ and are distinct since $D\ne E$.
In particular

$$
0<\left|\alpha^{i+1}\beta^{-j-1}\sqrt{E/D}-1\right|
=|B/C-1|<n^{-2}.
$$

Use [Matveev's bound in Luca, Togan and Togbé, Theorem 2.1](https://ami.uni-eszterhazy.hu/uploads/papers/finalpdf/AMI_50_from131to144.pdf#page=3).
There are three positive algebraic numbers different from 1,
in a real field of degree at most 4. Their logarithmic heights
are $\frac12\log\alpha$, $\frac12\log\beta$ and at most $\log Q$,
the last because the square is the rational $E/D$. Thus the
ceilings of $2\log P,2\log Q,4\log Q$ are admissible height
parameters and are bounded by $3\log P,3\log Q,5\log Q$.
With coefficient bound $i+1$ the cited estimate gives

$$
2L < 1.4\cdot30^6\,3^{4.5}\,16(1+\log4)
(1+\log(i+1))\,45(\log P)(\log Q)^2.
$$

Now $\log P<2L/i$, $\log Q<2L/j$, giving (1).
Keeping the discriminant ratio as one number saves a height factor.

**Equal quadratic fields are impossible.** If the fields of
$\alpha$ and $\beta$ coincide, $\alpha^i/\beta^j$ is a totally
positive unit of norm 1. But

$$
n=\alpha^i\sum_{h=0}^i\alpha^{-2h}
=\beta^j\sum_{h=0}^j\beta^{-2h}.
$$

Both sums lie in $(1,4/3)$ and the first is larger because
$\alpha<\beta$ and $i>j$. Thus the unit lies in $(3/4,1)$.
Its trace would be an integer strictly between 2 and 3.

## Almost every occupied value occurs once, to every power scale

For every fixed $\epsilon>0$ and $b\ge0$,

$$
\sum_{\substack{3\le n\le X\\r(n)\ge2}} r(n)^b
\ll_{\epsilon,b} X^\epsilon.
\tag{2}
$$

For any fixed $K\ge2$, each of the following quantities has the
same expansion. They are the count of $r(n)=1$, the count of
$r(n)\ge1$ and the sum of $r(n)^b$ for fixed $b>0$, all over
$3\le n\le X$. The expansion is

$$
\sum_{i=2}^K X^{1/i} + O_{K,b}(X^{1/(K+1)}).
\tag{3}
$$

The key prior theorem here is
[Dujella and Tichy, Theorem 2](https://dujella.github.io/pdf/dutichy.pdf#page=4),
with their $B=-1$ and their indices $i+1,j+1$. For each **fixed**
pair $i\ne j$ of degrees at least 2, there are only finitely many
integer solutions of $G_i(P)=G_j(Q)$. This also follows for
degrees at least 3 from [Stoll, Theorem 2.3](https://igm.univ-mlv.fr/~fpsac/FPSAC07/SITE07/PDF-Proceedings/Posters/3.pdf)
with both parameter pairs $(1,1)$.

For fixed $K$, collisions involving only the first $K$ degrees
therefore contribute $O_{K,b}(1)$. Any other collision uses an
index $i\ge K+1$. By the growth bound there are at most
$X^{1/i}$ parameters for this index and $i\le\log_2 X$.
The total number of these representations is at most

$$
X^{1/(K+1)}+(\log_2 X)X^{1/(K+2)}.
$$

Since $r(n)\le\log_2 X$, choosing $1/(K+1)<\epsilon$ proves (2).
For each $2\le i\le K$ the two growth inequalities sandwich its
parameter count between $X^{1/i}+O(1)$ bounds. Add the tail estimate
and use (2) for the difference between any two statistics in (3).
The constants coming from fixed-pair finiteness need not be effective.

As a consequence, for each of the weights
$w(n)=1_{\{r(n)=1\}},1_{\{r(n)>0\}},r(n)^b$ with $b>0$ in the last
case, $\sum_{n\ge3} w(n)n^{-s}$ has a meromorphic continuation
to $\Re s>0$. In this region its poles are precisely the simple
poles at $s=1/i$ for every $i\ge2$, of residue $1/i$.
Indeed partial summation amounts to integrating the counting
function against $s x^{-s-1}$ on $[1,\infty)$. Subtracting (3)
leaves a holomorphic remainder for $\Re s>1/(K+1)$, with $K$
arbitrary. The poles accumulate at zero.

## Limits of the argument

Fixed-degree finiteness supplies no uniform bound on how many
pairs can occur as the degrees grow. In particular (2) allows an
infinite exceptional set. The pointwise argument only bounds the
second-largest degree in terms of the target. Both arguments here
are written proofs, with the named literature inputs. The shifted
square verification is separate.

We believe the sublogarithmic multiplicity bound is new. See the
[comparison](../../PRIOR-WORK.md#residue-multiplicities).
