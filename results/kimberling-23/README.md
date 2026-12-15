# A binary characterization of Kimberling's special numbers

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#special-numbers) · [Study index](../../VERIFY.md#december-15-studies)

[Kimberling problem 23](https://faculty.evansville.edu/ck6/integer/unsolved.html) was already answered by [z0lw, December 12](https://github.com/z0lw/kimberling-23/blob/3dcdfa8222dcacb7bf039f4974e475f19fb152be/SHORT.md). We give an independent characterization, a Lean proof and a different [catalogue in algebraic bases](CATALOGUE.md) with a [Hausdorff dimension calculation](BINARY.md#size-of-the-set).

## The result

Take a real number $r$. Call it special if some strictly increasing sequence
of positive integers $N_i$, indexed from zero, makes $\lfloor rN_i\rfloor$
satisfy a homogeneous linear recurrence of positive order with constant
complex coefficients. Allowing eventual recurrence or starting the original
sequence at zero makes no difference by taking a tail.

**Every $|r|\le1$ is special. For $|r|>1$, $r$ is special exactly when
the following sequence of natural numbers is bounded.**

Use $s=\operatorname{sign}r$, $x=1/|r|$. At stage $m=0,1,\ldots$ put
$R=2^m$, $M=R^2$, $X=\lfloor Mx\rfloor$. This uses the first $2m$ binary
places of $x$, taking a terminating expansion when available.

1. For $0\le j\le m$ decode a triple of order $d$, integer coefficients
   $c_0,\ldots,c_{d-1}$ and integer seeds $u_0,\ldots,u_{d-1}$. Any fixed
   computable listing covering all triples works. Lean uses the standard
   encoding of dependent pairs and finite vectors. Invalid codes and order
   zero give the zero sequence.
2. Compute terms through $u_{m+1}$ by $u_{i+d}=\sum_{k<d}c_ku_{i+k}$.
   Require $2\le s u_i<s u_{i+1}$ for every $0\le i\le m$.
   Whenever $|u_i|\le R$, also require the least nonnegative residue of
   $-Xu_i$ modulo $M$ to be at most $X+R+1$ or at least $M-R$.
3. Output the least passing code, or $m+1$ if there is none.

The test still enumerates finite recurrence data. Each output only needs
integer operations on a finite input. There is no oracle for infinite hit
sets. Boundedness of the outputs is an infinite criterion. Code sizes can
be large even for simple slopes. For instance the Lean code for $u_i=2^{i+1}$
is 5636255626. Its stage-eight checks pass at $r=2$ if tested directly.
This listing is intended for the characterization, not efficient search.

## Why it works

- [Lattice](lean/AstraLive/Lattice.lean). Truncate each shift of a
  recurrent integer sequence to the original order $h$. In $\mathbb Z^h$
  the ascending chain of spans stabilizes. Some shift of positive index
  is an integral linear combination of its predecessors in these coordinates.
  Shifts and their linear combinations solve the same complex recurrence.
  Uniqueness from the first $h$ values extends the identity to all coordinates,
  giving a monic integer recurrence of possibly different order.
- [Digits](lean/AstraLive/Digits.lean) and [sieve](lean/AstraLive/Sieve.lean).
  The exact phase condition is $\{-xu_i\}\le x$, with braces denoting
  fractional part. The unrounded phase times $M$ differs from the observed
  residue by at most $R$ up to full turns when $|u_i|\le R$. Thus a true
  success always passes, including wraparound. At a fixed failure the two
  gaps from the phase to $x$ and to $1$ are strictly positive. Eventually
  the cutoff includes this term and the tolerances divided by $M$ are too
  small to hide either gap. An order failure is also permanently visible
  at large depth. If all codes up to a proposed bound fail, take the largest
  of their failure depths and go beyond the bound. Conversely one successful
  code bounds every output, even before its first appearance.
- [Floors](lean/AstraLive/Floors.lean). For $|r|>1$ actual floor
  subsequences have the required signed increase and, after dropping at
  most the first term, magnitude. Their floor errors give the phase condition.
  Conversely $N_i=s\lceil xu_i\rceil$ is positive and
  $r N_i=u_i+|r|\{-xu_i\}\in[u_i,u_i+1]$. If every upper inequality is
  strict, the floors are correct and signed order forces increasing indices.
  **If any upper endpoint is hit**, a positive multiple of $r$ is integral.
  Multiples of this index then supply a separate arithmetic progression.
  For example $3,5,7,\ldots$ at $r=2$ passes the exact closed condition
  despite missing the actual floors. For $0<|r|\le1$ use consecutive signed
  targets starting at magnitude two. At zero use the constant zero sequence.

## Verification

See [definitions](lean/AstraLive/Statement.lean), [the theorem](lean/AstraLive/Solution.lean) and [replay instructions](../../VERIFY.md#december-15-proof-projects).

~~~lean
theorem classification (r : ℝ) :
    Special r ↔ |r| ≤ 1 ∨ (1 < |r| ∧ BoundedDigits (sign r) (1 / |r|))
~~~

The [bounded search](lean/AstraLive/Binary.lean) and [irrational reconstruction](lean/AstraLive/Reconstruction.lean) lemmas concern the separate spectral approach. The algebraic catalogue and dimension claim are written results. The full Lean classification above needs neither.

For example, put $\phi=(1+\sqrt5)/2$ and let $L_j$ be the Lucas numbers. For $j\ge4$,
$$
  \phi(L_j+1)-(L_{j+1}+1)=\phi-1+\sqrt5(-1/\phi)^j\in(0,1).
$$
Thus the indices $8,12,19,\ldots$ give $12,19,30,\ldots$.
Run `python -B check.py` in this directory to test [finite prefixes and endpoints](check.py), including 512 stages for the golden ratio. No finite cutoff decides an arbitrary real input.
