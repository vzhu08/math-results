# Large positions are unavoidable in proofs for the game

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#game-certificates) · [Study index](../../VERIFY.md#december-15-studies)

In [Althöfer’s game](https://althofer.de/collatz-prizes.html), players alternate choosing a sign and removing every factor of two from $3n\pm1$. The player reaching 1 wins. We give lower bounds on how far some **finite proofs** must go. The existence of finite verdicts for every odd start remains open here.

A finite certificate for a positive odd position is a tree. The terminal
1 has label $P$. At an internal node $N$ retain a $P$ child, and at a
$P$ node retain both $N$ children. The options are the odd parts of
$3n-1$ and $3n+1$. The finite labels are exclusive by induction on a
certificate. There can be vertices with neither label unless the
conjecture holds. Grant free use of any already certified label
strictly below the root $x$. Thus when measuring depth and maximum
visited integer we can stop each branch at its first such visit.

**Theorem.** Let $r,c$ be positive integers. Suppose $1+8^r c$ has
label $P$. Then every certificate for $x=1+2\cdot8^r c$ contains a
branch whose first $2r$ edges keep the position at least $x$. At step
$2r-1$ that branch visits a position at least
$1+24\cdot9^{r-1} c$. This applies even with the free labels above.

**Proof.** We use the forward implication in
[Wang's reduce_plus1](https://github.com/zianyan233/althofer-3npm1-collatz/blob/8d396bbc4e2d57db555bad1642eb0ac4ff014af5/lean/Barrier.lean).
If $1+32t$ is $P$ for $t\ge1$, then $1+36t$ is $P$. Indeed the
children, with offsets $48t,24t$ from 1, must both be $N$. Their
common child has offset $36t$. If that child is not $P$, both
other children, with offsets $72t,18t$, must be $P$. But each
child of the common child is also a child of one of the latter two.
In fact the odd parts of $108t+2$ and $108t+4$ are those of
$216t+4$ and $54t+2$, respectively. This would make both children
$N$ and hence the common child $P$ after all.

Write $D_j=8^{r-j}9^j c$. Thus $1+D_j$ is $P$ for all $0\le j<r$.
Only $0\le j<r-1$ requires the preceding implication, and there
$64\mid D_j$. While the offset $u$ is divisible by eight, the two
moves at $1+u$ take the offset to $3u/2$ and $3u/4$.

At time $2j$, maintain offset $2^b D_j$ with some $b\ge1$, initially
$b=1$. If $b=1$ the smaller child has offset $3D_j/2$. It is $N$
since it is a child of $1+D_j$. Therefore the proof must include the
larger child, which we select. If $b\ge2$, take any included child.
Either way the intermediate offset is at least $3D_j$, and is still
divisible by eight. Take any included child for the second step.
If the numbers of halvings were $i,l$, the resulting exponent for
$D_{j+1}$ is $b+3-i-l$. This is at least one since $i=l=2$ was
excluded at $b=1$. All selected positions stay at or above the root
since $D_{j+1}\ge D_j$. The last intermediate offset is at least
$3D_{r-1}$, proving the claim.

## Consequences at every scale

For any $r,a\ge1$, put $z=1+12\cdot8^r a$. Either $z$ is unresolved
or one of $z$ and its two children is $P$. In the second case we may
use $c=12a,18a$ or $9a$, respectively. Therefore among the four
positions

$$
1+u\cdot8^r a,\qquad u\in\{12,18,24,36\},
$$

at least one admits no certificate with peak less than
$1+24\cdot9^r a$, and no certificate with depth less than $2r$.
Indeed the same position works for both conclusions. All four are
units modulo 3. The statement is unconditional, counting a missing
certificate as infinite cost.

Take $a=1$ and $r$ maximal with $1+36\cdot8^r\le X$. The worst
required peak up to $X$ is $\Omega(X^{\log_8 9})$, with
$\log_8 9>1$. More generally for fixed $r$ and odd $a$ prime to 3
the four-element sets are disjoint across different $a$, by removing
all factors 2 and 3 from the offset. Thus up to $X$, each such
$a\le (X-1)/(36\cdot8^r)$ contributes a separate root requiring
a peak-to-offset factor of at least $(2/3)(9/8)^r$, measured from 1.

## Explicit guards

Even without assuming any large positions are resolved one can
supply a $P$ label in the hypothesis for each $r$. Let
$h=2\cdot 3^{2r}$ and $c=(2^h-1)/9^r$. Euler's theorem modulo
$3^{2r+1}$ shows $3\mid c$. The odd part of $1+9^r c$ is 1. For
any $t>0$ the two children of $1+8t$ have the common child
$\operatorname{odd}(1+9t)$. If the latter is $P$, they are both $N$
and $1+8t$ is $P$. Apply this backwards from $j=r$ through $j=1$
to get $P(1+8^r c)$. This family alone grows too rapidly with $r$
to give the preceding power of $X$.

## Scope and checks

[The September study, section 3](https://github.com/eliottcassidy2000/math/blob/594ce9a4d2e1556f05c59616f9a4f1f456353b60/05-knowledge/results/collatz_procgen_20260922_althofer_game.md)
bounds peak by a forced initial expanding ray.
[Pochuev](https://github.com/Grisha-Pochuev/3n-plus-minus-1-game/blob/7b11e972376914498009ff4f72e1b5f1f6a7fe26/docs/pitfalls.md)
gives an arithmetic obstruction to short returns on a single ray.
[Wang](https://github.com/zianyan233/althofer-3npm1-collatz/blob/8d396bbc4e2d57db555bad1642eb0ac4ff014af5/lean/Game.lean)
excludes 22 successive winning alternatives and constructs free
local draw patterns. The present proof uses a chosen branch in
**every** finite certificate, allowing both kinds of move, and
uses genuine finite $N$ labels to exclude smaller exits. I checked
those references, code, discussion, web and related games on
December 15. No earlier general peak estimate of this form was located.

## Verification

The [definitions](lean/AstraLive/Game.lean) allow a known label strictly below the root as a free leaf. Only expanded nodes must obey the cap. [The proofs](lean/AstraLive/Solution.lean) of `GamePeak.forced_peak` and `GamePeak.four_roots` establish the numerical lower bounds on peak and depth, writing positive $r$ as `r+1`. See the [replay instructions](../../VERIFY.md#december-15-proof-projects).

The asymptotic interpretation and the branch description are written. These bounds concern this certificate model. They neither exhibit a draw nor exclude a different inductive proof of termination.
