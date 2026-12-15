# Binary test for solid tableaux of shape $(3,1)\times[n]$

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#solid-tableau-parity) · [Study index](../../VERIFY.md#december-15-studies)

A parity criterion with a finite proof by linear algebra over the two-element field. The conclusion for all indices uses the accompanying written induction. The prime-block tests are finite.

Let $a(n)$ count positive unit-step paths from the origin to $(n,n,n,n)$
satisfying $x_1\ge x_2\ge x_3$ and $x_1\ge x_4$ throughout. In the
[alternative second rigorous challenge](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/ssyt.pdf#page=5)
Ekhad and Zeilberger offer ten dollars to prove that $a(n)$ is nonholonomic.
See the [comparison](../../PRIOR-WORK.md#solid-tableau-parity). The following
result leaves that question open.

**Theorem.** For every $n\ge0$, $a(n)$ is odd if and only if
$3(n+1)$ has exactly two ones in base two. Equivalently,
$$
a(n)\equiv\frac{1}{n+1}\binom{4n+2}{n}\pmod 2.
$$

The right side is the coefficient of $t^{n+1}$ in the solution of
$W=t(1-W)^{-3}$ with zero constant term, by Lagrange inversion.
Its 2-adic valuation is $s_2(3n+2)-1-v_2(n+1)=s_2(3n+3)-2$
by the factorial valuation formula and binary carries. This entire
parity pattern is shared by a hypergeometric sequence. The valuations
can differ. At $n=84$ they are 7 and 6 respectively.

## Reflection

Put $(m,x,y,z)=(x_1,x_2+1,x_3,x_4+1)$. Temporarily remove $x>y$
and require $0\le x,y,z\le m+1$. Start a path at either
$(0,1,0,1)$ or $(0,0,1,1)$, and let $D(m,x,y,z)$ be the parity of
the combined number ending at the given point. At a strict endpoint
$x>y$, paths touching equality cancel in pairs by exchanging $x,y$
up through the first equality. Every path from the second source
must touch equality. Hence
$$
a(n)\bmod2=D(n,n+1,n,n+1).
$$
Writing $u=(m,x,y,z)$, $B$ for the two sources and $e_i$ for unit
vectors, we have the following identity over $\mathbb F_2$.
$$
D(u)=1_B(u)+[x,y,z\le m+1]\sum_{i=1}^4 D(u-e_i).
$$
Taking negative arguments to give zero, this determines $D$ uniquely
by induction on the coordinate sum.

## Finite proof for unrestricted indices

Run [parity.py](parity.py) with Python 3.12 and NumPy, assertions
enabled. From this directory use

~~~sh
python -B parity.py
~~~

The first two routines propose a column $b$ of length 143 and
sixteen binary matrices $M_d$ indexed by $d\in\{0,1\}^4$. They fit
sections $D(2^i u+r)$ on a small box. The proof only uses the
subsequent identities. We first test $M_0 b=b$. Then $V(0)=b$ and
$V(2u+d)=M_dV(u)$ define a column function on the whole nonnegative
orthant. Set $V$ to zero outside it. The first coordinate $f$ is
our proposed count.

To prove an identity, take its sixteen sections $u\mapsto 2u+d$
repeatedly and show all of them vanish at zero. This suffices by
binary expansion. To make the check finite, keep a linear basis
of reached identities separately for each choice of discrete
parameters. Evaluation at zero and taking a section are linear on
that space. A dependent identity adds no new obligation. The routine
`span_check` uses elimination over $\mathbb F_2$, encoding each row
as an integer mask. The finite list of discrete parameters and fixed
row sizes guarantee termination.

In `verify_counts` the initial identity is the displayed defining
equation with $f$ substituted for $D$, moving all terms to the left.
Allow one ungated row on $V(u)$ and five gated rows on $V(u)$ and
$V(u-e_i)$. The gate is $\prod_{i=2}^4[u_i\le u_1+q_i]$ with
$q_i$ initially 1. A section changes $q_i$ to
$\lfloor(q_i+d_1-d_i)/2\rfloor$ in $\{-1,0,1\}$. The digit of a
predecessor flips in coordinate $i$, with a borrow exactly if $d_i=0$.
This rule also gives zero when the predecessor is negative. A source
mass either vanishes or becomes a mass at zero. We obtain 638
independent rows across the gates, all evaluating to zero. Thus
$f=D$ everywhere by uniqueness.

Finally `verify_diagonal` tests $f(n,n+1,n,n+1)$ against the
two-ones indicator. Reading the low bit $d$ of $n$, the four offsets
$c_i$ start at $(0,1,0,1)$, the input digit is $(d+c_i)\bmod2$ and
the next offset is $\lfloor(d+c_i)/2\rfloor$. The other carry starts
at 3. Add $3d$, count the low bit, and shift right once. Saturating
the accumulated count at three preserves the test. At zero the
remaining carry contributes its own binary weight. The checker
obtains 12 independent rows, all zero at the origin. This establishes
the theorem without extrapolating from a finite range.

## Earlier work and remaining question

The December 15 public searches by name, shape, finite group, parity,
Kreweras walks and linear extensions found no matching parity theorem.
[Padhi's account](https://github.com/jaideepsaipadhi/zeilberger-challenges/blob/361ce3c8d75f61bc10a23a58cdb250a3d520fd05/paper/zeilberger-monograph.tex)
covers the principal exponent. [Bostan et al.](https://specfun.inria.fr/bostan/publications/BoBoKaMe16.pdf)
explain the failure of the ordinary orbit sum in related finite-group
models. Here the gaps have steps $(1,0,1),(-1,1,0),(0,-1,0),(0,0,-1)$.
The four monomials $a=XZ,b=Y/X,c=1/Y,d=1/Z$ are permuted by the
three kernel involutions. Since $XYZ=a^2bd$, interchanging $b,d$
cancels the alternating sum.

For any eventual polynomial recurrence over the rationals of order
$r$ and degree at most $d$, the matrix of blocks
$(a(ip+j)\bmod p)_{i\ge0,0\le j<p}$ must have bounded rank as $p$
grows through primes. Indeed clear denominators. Outside finitely many
primes the leading polynomial reduces to a nonzero polynomial. In
each block beyond the prefix, the first $r$ entries and at most $d$
exceptional positions then determine the rest by a common linear rule.
One extra row suffices for the early prefix at large $p$. Our finite
experiment gives full rank through 23 at odd primes. An unbounded-rank
proof would settle the question. The parity theorem does not give one.

The [finite check](blocks.cpp) runs the original four-dimensional
walk recurrence directly. It uses a separate computation modulo 256
at 84 and otherwise the product of primes through 23. Build with
`g++ -O3 -std=c++17 blocks.cpp -o blocks` and run `./blocks`.
For $p=2,3,5,7,11,13,17,19,23$ the first $p$ rows have determinants
$0,2,3,1,1,10,15,14,13$ respectively modulo $p$. Independent
elimination by FLINT gave the same residues.
