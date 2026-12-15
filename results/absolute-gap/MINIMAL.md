# Minimality of the A110128 recurrence

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#absolute-gap-permutations) · [Study index](../../VERIFY.md#december-15-studies)

This [recurrence](README.md) is known. Here we ask whether any lower order can work, regardless of degree or finitely many exceptions.

## Theorem

Write $b_n$ and $P_0,\ldots,P_{24}$ as in the [proof](README.md).
If $Q_j\in\mathbb C[n]$ are not all zero and

$$
\sum_{j=0}^r Q_j(n)b_{n+j}=0
$$

for all sufficiently large $n$, then $r\ge24$. If $r=24$ then
$Q_j=F P_j$ for a single polynomial $F\in\mathbb C[n]$. In particular
the lowest possible degree at this order is 64, even if one discards
an arbitrary finite prefix.

### Rational independence

Use section 3 of the proof. Set $Y=(I,J,E_u,E_v,E_w,1)^T$,
$\theta=t\,d/dt$, and write $\theta Y=M Y$ over $\mathbb C(t)$.
Here $M=H/D$ in the notation of section 4. This matrix is upper triangular.

First $1,E_u,E_v,E_w$ are linearly independent over $\mathbb C(t)$.
Indeed $dE_p=-E_p\,dp-dp/p$ admits no rational solution. At a zero
of $p$ (use infinity for $v$), $dp$ is regular while $dp/p$ has a
simple pole. A pole of a rational solution would differentiate to a
strictly higher order pole that cannot cancel. A regular solution
is likewise impossible. In a first dependency, express one $E_p$ in
terms of earlier $E_q$ and 1. Differentiation would force every
nonzero coefficient $f$ of $E_q$ to satisfy $df/f=d(q-p)$, impossible
at a pole of the nonconstant rational function $q-p$.

If $J$ lay in that span, comparison of the $E_v$ coefficients would
require a rational $f$ with

$$
\theta f=(M_{22}-M_{44})f+M_{24}
=\frac{2t^2+1}{t^2(t^2+1)^2}\left(2-(t^4+t^2+4)f\right).
$$

A finite pole of $f$ away from $0,\pm i$ is ruled out by differentiation.
At each exceptional point the multiplier of $f$ has a double pole
and the additive term has at most a double pole. A pole of $f$ there
would give strictly higher order on the right. Hence $f$ is a
polynomial. This is impossible since the multiplier tends to $-2$
and the nonzero additive term tends to zero at infinity.

Lastly a relation expressing $I$ through the other five would require
$\theta f=(M_{11}-M_{33})f+M_{13}$ for the coefficient of $E_u$,
since $M_{23}=0$. At $-1$ both diagonal coefficients are regular and

$$
\frac{M_{13}}{t}=-\frac{2t}{t^2+1}
 +\frac{4(t+1)}{t^2+2t-1}+\frac1{t+1}-\frac1{t-1}-\frac2t
$$

is the logarithmic derivative of $A-u$ and has a simple pole.
This rules out both a regular and a polar solution.
Thus all six series are independent. This argument uses local information
about rational functions only. It requires no analytic continuation of $B$.

### A bound per differentiation

Set $\nabla V=\theta V+VM$ on rational rows. Put $B=V_0Y$ and
$V_j=\nabla^j V_0$, with $V_0=(h^2/m,h,0,1,0,0)/t$ in the notation
of section 3. Thus $V_0$ here includes the denominator.
The five rows $V_0,\ldots,V_4$ and the last unit row $e_6$ span all
six dimensions. At $t=2$ their determinant in that order is

$$
5148097419292702729929 / 30732800000000000000.
$$

An eventual recurrence gives a polynomial $p$ such that

$$
\sum_{k=0}^d a_k(t)\theta^k B
=\sum_{j=0}^r t^{r-j} Q_j(\theta-j)B=p(t).
$$

Here $d=\max_j\deg Q_j$ and $a_d\ne0$ has degree at most $r$, since
different shifts give distinct powers of $t$. Independence turns this
into the row identity $\sum a_k V_k=p e_6$.

Fix a finite point $\alpha$ and write $z=t-\alpha$. Let $L_N$ be
the span of $V_0,\ldots,V_N,e_6$ over the rational functions regular
at $\alpha$. Then $\nabla L_N\subseteq L_{N+1}$. For $N\ge\max(1,d)$,

$$
a_d V_N\in L_{N-1}
$$

by applying $\nabla^{N-d}$ to the row identity, since $\nabla e_6=0$.
For $N\ge4$ let $m_N$ be the least valuation of a nonzero determinant
of six rows in $L_N$, with zeros counted positively and poles negatively.
It is finite and attained on generators by multilinearity. Each new
determinant needs at most one copy of $V_N$. Consequently for
$N\ge\max(5,d)$ one has $m_N\ge m_{N-1}-\operatorname{ord}_\alpha a_d$.
In particular
$$
m_N\ge -N\operatorname{ord}_\alpha a_d-O(1).
$$

### The forced zeros

Choose $s\ge0$ so that every $z^s e_j$ belongs to $L_4$. This is
possible by the spanning determinant. All $\nabla^k(z^s e_j)$ then
belong to $L_{k+4}$. We use two elementary computations.

1. The coefficient in column $j$ is $(\theta+M_{jj})^k z^s$ by
   triangularity. If the diagonal has pole order $b$ greater than 1
   at a nonzero point, or greater than 0 at zero, its valuation is
   $s-bk$. Multiplication dominates differentiation at every step.
2. At a nonzero point suppose columns $j,l$, starting at $e_j$,
   evolve by
   $$(x,y)\longmapsto(\theta x+p x,\theta y+q x+r y),$$
   with $p,r$ regular and $q$ having a simple pole. For initial
   $(z^s,0)$ the first coordinate is a unit after $s$ steps.
   Until then the second coordinate stays regular, as $x$ vanishes
   at every earlier step. At step $s+1$ it has a simple pole and
   thereafter differentiation strictly dominates. Its valuation is
   $s-k$ for $k>s$.

Form each determinant from the indicated iterated rows, completing
with the uniterated $z^s e_j$ for columns outside the selected minor.
Diagonal pole orders below follow from $M_{11}=-\theta A$,
$M_{22}=-\theta m/(2m)-\theta b$, and $M_{jj}=-\theta p$
for $j=3,4,5$ respectively with $p=u,v,w$.

- At zero take rows and columns 1 to 5. The pole orders are
  $2,2,1,2,2$, giving $m_{k+4}\le6s-9k$.
- At each of $i,-i$ take 1 and 2. Both orders are 2, giving
  $m_{k+4}\le6s-4k$.
- At $1$ take rows 3 and 5 with columns 3 and 6. The first diagonal
  has order 2. The second entry in row 5 uses rule 2 for the pair
  $(5,6)$ since $M_{56}=-\theta w/w$ has a simple pole. Row 5 has
  zero in column 3, so $m_{k+4}\le6s-3k$.
- At $-1$ use rows 1 and 5 with columns 3 and 6. The pairs $(1,3)$
  and $(5,6)$ both satisfy rule 2. In the first pair no contribution
  comes through column 2 since $M_{23}=0$. This gives
  $m_{k+4}\le6s-2k$.
- At either root of $t^2+2t-1$ use row 1 and column 3. Rule 2 gives
  $m_{k+4}\le6s-k$ by the displayed formula for $M_{13}/t$.

Letting $k$ grow forces $a_d$ to be divisible by
$$
t^9(t^2+1)^4(t-1)^3(t+1)^2(t^2+2t-1),
$$
of degree 24. Thus $r\ge24$.

### Equality

If $r=24$, subtracting $Q_{24}P$ from $P_{24}Q$ eliminates the
highest shift. The order bound forces every coefficient of the
difference to vanish. The 25 polynomials of the published operator
have constant gcd over $\mathbb Q$, hence over $\mathbb C$.
Therefore the common rational multiplier is polynomial, as claimed.

## Review and reproduction

The [earlier solution](../../PRIOR-WORK.md#absolute-gap-permutations) of the recurrence by Mapika does not assert minimality in the manuscript. The
[coefficient file](https://oeis.org/A110128/a110128_1.txt) is the same
in both arguments. The order bound itself uses only the differential
system in the [alternative proof](README.md).

With SymPy 1.14 and python-flint 0.8 use the two inputs of section 4.
Run `python -B minimal.py path/to/directory`.
[The script](minimal.py) checks the matrix entries, determinant,
gcd 1 and $a_{64}$ for the published operator. The latter equals the
forced product times $-31850496$. The determinant check uses the
Taylor series at 2 through degree four. An independent AI
reviewer supported the proof given section 3 and the gcd, reproduced
the determinant with fractions and caught a boundary indexing issue,
corrected above. This is a written result, with no Lean verification
of minimality or human referee report.
