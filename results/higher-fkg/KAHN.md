# Quantitative independence for limits of increasing maps

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

We believe [the dimension-free estimate](../../PRIOR-WORK.md#independence-in-the-ui-closure) is new.

For increasing events $A,B,C$ use lower-case letters for
probabilities and put
$$
 u=P(AB),\quad v=P(AC),\quad w=P(BC),\quad t=P(ABC),
 \qquad r=t-cu,\quad s=t-bv,\quad g=w-bc,\quad \delta=r+s .
$$
Juxtaposition of events means intersection. A law on a finite
cube is FUI if it is an increasing image of finitely many
independent bits, and UI if it is a limit of such laws.

**Theorem.** For UI laws,
$$
 (a g)^3\le 288\,\delta\,\big(2+\log(2/\delta)\big), \tag{1}
$$
with value zero on the right at $\delta=0$. One can replace
$a$ on the left by $u/b$ if $b>0$, or by $v/c$ if $c>0$.

Thus if $AB$ is independent of $C$, $AC$ is independent of
$B$ and $a>0$, then $B,C$ are independent. This extends
[Kahn's Theorem 2](https://arxiv.org/pdf/2210.08653#page=2)
from FUI to UI with a dimension-free modulus. The three-event
Sahi conjecture would give the stronger $ag\le\delta$.
The proof below uses no such conjecture.

## A function convex in each input bias

It suffices to treat independent bits with arbitrary increasing
events, since we may pull events back and then use continuity.
All pair covariances of increasing functions are nonnegative
by Harris. Assume first $b,c>0$ and put
$$
 k=u/b,\qquad z=k g,\qquad
 L(d)=d\left(\log d-\tfrac14\log(bc)-2\right).
$$
Take $L(0)=0$. The function we use is
$$
 \mathcal B=z^3+288\,[L(r)+L(s)]. \tag{2}
$$
If $bc=0$ take $\mathcal B=0$. These extensions are continuous
since $r,s,z$ are between zero and $\min(b,c)$.
We show that (2) is convex in each Bernoulli parameter separately.
It vanishes at every deterministic input. Repeated interpolation
then gives $\mathcal B\le0$. Dropping the favorable
$\frac14\log(bc)$ in the upper bound for $z^3$ and using
concavity of $-d\log d$ proves (1), since $k\ge a$.
Swapping $B,C$ gives the other version.

Vary a single parameter on the open unit interval. All seven
probabilities are affine, with slopes
$$
 x=b',\quad y=c',\quad h=u',\quad l=v',\quad m=w',
 \quad j=t'
$$
nonnegative. Moreover
$$
 m\le x+y,\qquad j\le h+l. \tag{3}
$$
Indeed $B\cup C$ and $AB\cup AC$ are increasing.
If $b$ or $c$ vanishes identically the assertion is trivial.
Otherwise they are positive inside. Each of $r,s$ is nonnegative
and concave, with $r''=-2yh$ and $s''=-2xl$, so each is either
identically zero or positive inside.

Write
$$
 X=x/b,\quad Y=y/c,\quad Q=X^2+Y^2,\quad
 R=|r'|+|s'|,\quad E=r'^2/r+s'^2/s,\quad P=xl+yh .
$$
Omit terms for identically zero defects. Then
$R^2\le\delta E$. Direct differentiation gives
$$
 L(d)''=d''\left(\log\frac{d}{(bc)^{1/4}}-1\right)
       +\frac{d'^2}{d}-\tfrac12 d'(X+Y)+\tfrac14 dQ .
$$
Here $d=r$ or $s$ and $d\le\min(b,c)$. Bounding the absolute
cross term by $3d'^2/(4d)+d(X+Y)^2/12$ yields
$$
 H:=L(r)''+L(s)''\ge 2P+(E+\delta Q)/12 . \tag{4}
$$

## The ratio estimate

The useful cancellation comes from writing $z=u(w/b-c)$.
Since $u,b,w,c$ are affine,
$$
 \tfrac12 z''=-hy+k'(m-wx/b).
$$
Set $Z=z^2/(bc)$, $M=z^2|k'|$, $I=Zu$, $J=Zck$.
By (3), $-z^2 z''/2\le hy+M(x+y)$. The identities
$$
 bk'=h-kx,\qquad
 bc k'=b l-u y+(r-s)X+s'-r'
$$
follow from $bv-cu=r-s$. Since $Z\le1$ and $z^2/b\le1$,
$$
 M\le l+I y+\delta X+R,\qquad M\le h+J x. \tag{5}
$$
Both $I,J$ are bounded by each of $u$ and $ck$ because
$Z\le\min(b/c,c/b)$ and $u=bk$.
Now $u y\le j+|r'|$ and $ck x\le v x+\delta X
\le j+|s'|+\delta X$. Consequently
$$
 (I+J)y\le2(h+l+R),\qquad
 (I+J)x\le2(h+l+R+\delta X). \tag{6}
$$
Use the first inequality times $x$ when $x\le y$ and
the second times $y$ otherwise. In both cases
$$
 (I+J)xy\le2P+R(x+y)+2\delta XY .
$$
Using (5) on $Mx,My$ respectively and then
$2R X\le E+\delta X^2$ and likewise for $Y$, we get
$$
\begin{aligned}
 hy+M(x+y)
 &\le 4P+R(2x+y)+\delta(X^2+2XY)\\
 &\le 4P+4(E+\delta Q).
\end{aligned}
$$
It follows that $(z^3)''\ge 3z^2 z''\ge-288H$ by (4).
This proves the promised convexity. The proof uses only
one-variable interpolation, so the estimate has no dependence
on the number of input bits.
