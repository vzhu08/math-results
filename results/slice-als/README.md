# Linear width by alternating least squares with fixed tie rules

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026

**Proposed solution to COLT 2026 Problem 2 for scheduled ALS with ties.**
The algorithm first fits two slices of a tensor. When many choices fit both
slices perfectly, a fixed rule can move between these choices without
increasing the loss. Each iteration stores a vector. Two sweeps provide
enough paired vectors to fit every remaining slice in a single update.

We believe this reachability result is new. See the
[dated comparison](../../PRIOR-WORK.md#alternating-least-squares-with-fixed-ties).
[Holden's Theorem 7.1](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/holden-tr09-2026-09-13/report.pdf)
already gives an algebraic decomposition with $2r-1$ terms. Section 9
identifies the missing step of reaching useful factors by optimization
from an input-independent random start. This distinction motivated the
construction here. We make no claim of novelty for interpolation itself.

## Claim and conventions

For $1\le r\le n$, $n\ge2$, put $m=2r-1$ and $k=3r+m=5r-1$.
Write $T=\sum_{i=1}^r a_i\otimes b_i\otimes c_i$, with real $n$ by $r$ factor matrices $A,B,C$.
For arbitrary deterministic base matrices with independent nondegenerate Gaussian
entry perturbations, a randomly initialized block ALS algorithm returns zero
residual almost surely using $O(r)$ block steps of polynomial arithmetic cost.
It uses one draw of the input. No condition, scale or separation parameters
enter the operation count. Bit complexity and floating-point stability are open.

At every step we minimize the **original** squared Frobenius error over a
specified block of entries of one factor matrix, with all other entries fixed.
If needed, among those minimizers we minimize a specified sum of squared linear
forms in the updated block. Remaining ties go to smallest Euclidean norm.
These triangular choices can be implemented by solving the normal equations,
then doing least squares on their affine solution space, and so on.
All secondary forms have coefficients in $\{0,1,-1\}$ fixed before seeing $T$.
No external computation on $T$ supplies factors. In particular the matrices
and rational functions in the proof below are for analysis only.

This addresses [Arvanitakis, Srinivas and Vijayaraghavan, COLT 2026, Problem 2](https://proceedings.mlr.press/v336/arvanitakis26a.html)
in the sense allowing scheduled blocks and deterministic selection among
minimizers. The convention matters. Most steps move within the set of
optimizers for a two-slice fit with unchanged loss. Ordinary cyclic ALS with
the Moore–Penrose convention would keep a free column zero. Its behavior from
independent dense starts is a separate question.

## Schedule

Use three groups of $r$ slots each with indices $0,p,q$, initially $p=1,q=2$.
The third factors in the groups are respectively $e_1,e_2,e_2$ in every slot.
The remaining $m$ slots have third factors zero and first and second factors
$x_j,y_j$ for $1\le j\le m$. Initialize all first and second factors to zero
except $X_0=X_p=R$, where $R$ is an input-independent $n$ by $r$ random
matrix. For example take independent uniform signs below the diagonal,
ones on the diagonal and zeros above it, including independent signs in
all rows beyond $r$. The initial zero prediction has random active design.

1. Fit $Y_0,Y_p$, then $X_0,X_p$ by least squares.
2. Run the following sweep for $j=1,\ldots,m$.
   * Fit $Y_0,Y_p,Y_q$. Break ties by minimizing
     $\|Y_q-Y_p-Y_0\|_F^2$.
   * Fit $X_0,X_p,X_q,x_j$. Break ties by minimizing
     $\|X_p\|_F^2+\|x_j-X_q e_1\|^2$.
   * Interchange the **names** $p,q$.
3. Fit $Y_0,Y_p,Y_q$ with tie cost $\|Y_q-Y_0\|_F^2$.
   Fit $X_0,X_p,X_q$ with tie cost $\|X_p\|_F^2$.
   Swap the names $p,q$. Fit $Y_0,Y_p,Y_q$ with tie cost $\|Y_q\|_F^2$.
4. Run step 2 with $X,Y$ interchanged everywhere, including $x_j,y_j$.
5. Fit all third factors simultaneously, preferring the three groups' third
   factors to be zero by minimizing their sum of squares.

The algorithm may stop on reaching zero loss. Each fit is unconditional
least squares on its indicated block before any tie is considered. The
schedule uses only swaps of indices, fixed linear tie costs and these fits.
In fact **every fit minimizes over the whole updated mode**. At the two
initial fits the unused group has a zero partner. During the sweeps the
only omitted columns have zero third factors. All omitted columns may
therefore keep their previous values as an additional tie preference.
The mode order alternates between $Y$ and $X$ until the single final $Z$ fit.

## Proof of reachability

Write $M=T(:,:,1)=A\operatorname{diag}(\alpha) B^T$ and
$N=T(:,:,2)=A\operatorname{diag}(\beta)B^T$. Until step 5 the variable part of
the loss is precisely
$$
 \|M-X_0Y_0^T\|_F^2+\|N-X_pY_p^T-X_qY_q^T\|_F^2.
$$
Write $R^+=(R^TR)^{-1}R^T$, $L=R^+ A$. We work on the generic event
specified below. The first fit gives
$Y_0=E=B\operatorname{diag}(\alpha)L^T$ and
$Y_p=F=B\operatorname{diag}(\beta)L^T$. Both have full column rank.
The next fit gives $X_0=X_p=D=A L^{-1}$ because
$M=D E^T$ and $N=D F^T$. This attains the minimum possible two-slice
error of zero, which all steps up to the last preserve.

At entry to iteration $j$ the anchor pair is $(D,E)$, $X_q=0$ and
$Y_p=F+(j-1)E$. The active $X_p$ has rank $r$ and $X_pY_p^T=N$.
Consequently the first fit fixes $Y_0,Y_p$ uniquely and leaves $Y_q$
free. Its tie sets $Y_q=F+jE$. The next fit can attain zero tie cost by
taking $X_p=0$, $X_0=D$ and
$$
 X_q=A\operatorname{diag}\left(\frac{\beta_i}{\beta_i+j\alpha_i}\right)L^{-1}.
$$
Indeed $X_q(F+jE)^T=N$, uniquely determining $X_q$ once $X_p=0$.
The slot $x_j$ is free in the primary loss and gets the first column of
this matrix. This proves the induction after the swap.

Step 3 sets $Y_q=E$, then $X_p=0$ and
$X_q=H=A\operatorname{diag}(\beta_i/\alpha_i)L^{-1}$, since $N=H E^T$.
Following the swap the inactive $Y_q$ becomes zero. Thus the anchor is
unchanged and $Y_p=Y_0=E$. The transposed sweep starts from
$M^T=E D^T$, $N^T=E H^T$. Exactly the same induction solves
$Y_q(H+jD)^T=N^T$ with the old $Y_p$ set to zero. With
$u=L^{-1} e_1$, $v=\operatorname{diag}(\alpha)L^T e_1$ and
$\lambda_i=\alpha_i/\beta_i$, the stored pairs are therefore
$$
 x_j=\sum_i\frac{u_i a_i}{1+j\lambda_i},\qquad
 y_j=\sum_i\frac{v_i b_i}{1+j\lambda_i}.
$$

For $P_i(s)=\prod_{h\ne i}(1+s\lambda_h)$ form the matrix polynomial
$$
 G(s)=\left(\sum_i u_i P_i(s)a_i\right)
       \left(\sum_i v_i P_i(s)b_i\right)^T.
$$
It has degree at most $2r-2$. At $j=1,\ldots,m$ it is a scalar multiple
of $x_j y_j^T$. At $s=-1/\lambda_i$ it is a **nonzero** scalar multiple of
$a_i b_i^T$. Entrywise interpolation puts each of these matrices in the
span of the stored products. Every slice of $T$ belongs to that span.
Step 5 therefore admits zero loss and zero tie cost. Neither interpolation
nor evaluation at any unknown point is performed by the algorithm.

## Genericity and cost

For any fixed full-rank $R$, the columns of $L$ have a joint density since
$R^+$ is surjective. Almost surely $L$ is invertible, every coordinate of
$L^{-1}e_1$ is nonzero by the cofactor formula, and no entry of the first
row of $L$ is zero. Each excluded polynomial is nonzero, as is seen using
permutation matrices for individual cofactors. Also $A,B$ have full column
rank and almost surely $\alpha_i,\beta_i,\beta_i+j\alpha_i$ are nonzero and
the ratios $\alpha_i/\beta_i$ are pairwise distinct. These facts use only
absolute continuity of the perturbed factors. There are finitely many
initial draws of $R$ in the specified distribution, so almost every single
smoothed instance works for **every** such draw.

There are $4m+6$ fits, each with at most $nk$ unknowns and $n^3$ primary
residual entries. Gaussian elimination, including on null spaces for tie
selection, gives a polynomial operation bound independent of the requested
positive tolerance. Rank tests and singular cases use ordinary pivoting.
The $n=r=1$ case can use a single scalar least-squares fit with the two
fixed factors independent random signs.

## A rank-two example

Take $R$ with rows $(1,0),(1,1),(1,1)$ and $A=RL$ with
$L=\left(\begin{smallmatrix}1&1\\1&2\end{smallmatrix}\right)$.
Take $B$ to be the first two coordinate vectors and the rows of $C$
to be $(1,2),(1,1),(3,4)$. Then $u=(2,-1)^T$, $v=(1,2)^T$.
The pairs for $j=1,2,3$ are
$$
 x_j=\frac{2a_1}{1+j}-\frac{a_2}{1+2j},
 \qquad
 y_j=\frac{b_1}{1+j}+\frac{2b_2}{1+2j}.
$$
Multiplying $x_j y_j^T$ by $(1+j)^2(1+2j)^2$ gives three samples
of a quadratic matrix polynomial. At $-1$ it equals $2a_1 b_1^T$,
and at $-1/2$ it equals $-a_2 b_2^T/2$. Thus the three pairs already
span what is needed for the third slice.

## Random initialization for every fixed input in a larger class

There is a second start that works even without smoothing. Fix any
$A,B$ of full column rank. Assume that each $c_i$ is nonzero and no two
are parallel. The third factor matrix may have rank two for arbitrarily
large $r$. No bound on condition numbers is needed.

Draw the entries of $R$ and a matrix $W=[h_1,h_2]$ of size $n$ by two
independently from $\{1,\ldots,S\}$ with equal probabilities, where $S$
is the smallest power of two at least $128r^2$. Replace $e_1,e_2$ in
the **third mode only** by $h_1,h_2$. Also initialize $Y_0,Y_p$ with
independent draws from the same grid. This gives a nonzero initial
prediction and keeps the repeated active designs. Change nothing else.
For each fixed input as above the probability of exact recovery is at least
$109/128$. The bounds hold uniformly in the input. Independent restarts and
a residual test amplify the probability.

To see this, for full-rank $W$ take $\alpha_i,\beta_i$ to be the entries
of $W^+ c_i$, where $W^+=(W^T W)^{-1}W^T$. The projection of $T$ onto the
third-mode plane has coefficient matrices $M,N$ as in the proof, in the
basis $h_1,h_2$. Its orthogonal complement contributes a constant to the
loss before step 5. In the first fit the best coefficient matrices are
$RR^+M,RR^+N$. Indeed, projecting the first mode onto the range of $R$
commutes with projecting the third mode onto the plane. This projects
onto exactly the space of attainable predictions in that fit. Since the
two directions are independent and $R$ has full column rank, the same
$E,F$ result. All subsequent intermediate fits have zero error in the
plane. Positive definiteness of $W^T W$ makes this equivalent to exact
agreement in both coefficient matrices. Thus all tie rules, the sweeps
and the last fit work unchanged on the stated generic event.

For completeness, the following polynomial exclusions have total degree
at most $10r^2+5r+4$, meaning the sum of the individual degrees.

* Exclude zeros of $\det(R^TR)$ and $\det(R^TA)$, of degrees $2r,r$.
  For $u=(R^TA)^{-1}R^TR e_1$ exclude its $r$ Cramer numerators of
  degree at most $r+1$. For $v$ exclude zeros in the first row of
  $\operatorname{adj}(R^TR)R^TA$, which has $r$ entries of degree at
  most $2r-1$, and the zeros of $\alpha_i$ counted below. For each of
  the $R$ exclusions a witness exists by taking $R=A J$ for a suitable
  permutation matrix $J$, giving $L=J^{-1}$. The witness may vary
  with the polynomial.
* Exclude $\det(W^T W)=0$ at cost four. For each $i$, the two entries of
  $\operatorname{adj}(W^TW)W^T c_i$ and the second plus $j$ times the
  first for $j=1,\ldots,2r-1$ cost at most $3(2r+1)$ in total.
  For nonvanishing as polynomials one may set either column of $W$
  equal to $c_i$ and choose the other independent.
* The determinant of $W^T[c_i,c_h]$ for each $i<h$ has degree two.
  Setting $W=[c_i,c_h]$ witnesses nonvanishing. This exclusion
  separates the ratios because the same invertible matrix acts on
  every projected pair.

The polynomial zero bound on independent uniform grid entries now
gives failure probability at most $(10r^2+5r+4)/S\le19/128$.
Indeed, a nonzero polynomial of degree $d$ vanishes with probability
at most $d/S$ by induction on the variable count. If its last variable
has degree $q$, the leading coefficient vanishes with probability at
most $(d-q)/S$, and otherwise there are at most $q$ roots. The random
initialization needs only $O(nr\log(2r))$ bits.

## Checks and proof status

The argument above is a proposed proof. Independent AI reviews supported
it under its stated conventions. It has not been peer reviewed. The two
Lean lemmas below were replayed with the pinned Comparator. They cover
specific parts of the calculation. The schedule, projection and genericity
arguments and the assembly of the result remain written mathematics.

* [SliceALS.transfer](AstraLive/Transfer.lean) verifies the equations of
  one sweep step. For the translation multiply every $X$ group on the
  right by $L$ and every $Y$ group by $L^{-T}$. This preserves the products
  and all zero tie equations. The stored column becomes the product
  with $u=L^{-1}e_1$. Use $a=A$, $b=B\operatorname{diag}(\beta)$,
  $l=\alpha/\beta$, $w=1+(j-1)l$ and $c=1$. With incoming groups
  $a,a/w,0$, the equations for the two exact fits with zero tie costs
  are equivalent to the displayed update formulas. Independence of $a$
  fixes the first fit before any use of the second. For the reset use
  $c=0$ and discard the auxiliary stored product. For the reverse
  sweep use $a'=bl$, $b'=a/l$ and $u'=L^Te_1$.
* [SliceALS.diagonal](AstraLive/Diagonal.lean) is the interpolation
  argument in dual form. If a linear functional $f$ kills all stored
  products, take $d_i=-1/\lambda_i$, sample at $1,\ldots,2r-1$ and set
  $K_{ih}=u_i v_h f(a_i b_h^T)/(\lambda_i\lambda_h)$. Vanishing of the
  reciprocal sum at the samples forces $K_{ii}=0$ for every $i$. By
  finite-dimensional duality the stored span contains every $a_i b_i^T$.

From this directory run `lake build` for Lean 4.36.0 with the Mathlib
revision in [lakefile.toml](lakefile.toml). The axioms for both theorems
are `propext`, `Classical.choice` and `Quot.sound`.

Run `python -B check.py` with Python 3.12, SymPy 1.14.0 and assertions
enabled. The [checker](check.py) solves the primary normal equations
together with the zero tie conditions and verifies the normal equations
over the entire mode. It checks the intermediate loss, final span and
exact reconstruction. Expect 156 fits across six examples including
a large cancellation, and 88 more across four examples with both
standard slices zero and nonorthogonal random directions. The tests
do not establish the probability estimate.

OpenAI Codex developed the construction, proof and checker under Vincent
Zhu's research direction. Separate AI sessions reviewed the arguments
and drafted the formal proofs. The scope of the algorithm, including
its reliance on tied minimizers, should be kept explicit in any use.
