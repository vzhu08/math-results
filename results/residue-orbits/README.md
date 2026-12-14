# Lucas terms in prescribed square classes

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the arguments, comparison with earlier
work, finite tests and Lean formalization. The general bounds
are written proofs. The formal checks concern the residue problem
below, with two explicit classical inputs.

Let $U_0=0,U_1=1,U_{m+2}=P U_{m+1}-Q U_m$ for coprime integers
$P>0,Q\ne0$ with $P^2>4Q$. Write $U_m=d y^2$ with $d$ positive
squarefree. How far out in the sequence can the index $m$ lie
if only $d$ is given?

**Index theorem.** For odd $P,Q$ or for $|Q|=1$,

$$
m\le12d^2.
$$

The Fibonacci number $U_{12}(1,-1)=144$ attains the constant.
If $|Q|=1$ and $d>1$, the coefficient 4 suffices. The
[proof](INDICES.md) uses ranks of apparition, the first indices
at which particular primes divide the sequence. A prime can
disappear from the squarefree part at a later index. We account
for these cancellations by assigning large primes of a quotient
of indices to distinct primes in an earlier index.

For each $d$, only finitely many triples $(m,P,Q)$ in these
families have $m\ge8$. For odd parameters the threshold is exact.
At each index up to seven, a single representation generates
infinitely many. At index seven there are two counting laws.

- [For a given represented class](SEVENTH.md), the number of
  pairs with term up to $X$ grows as a positive constant times
  $(\log X)^{r/2}$ where $r$ is the rank of an explicit twist.
- [Across different classes](SIEVE.md), the number of squarefree
  parts visible with term up to $X$ is asymptotic to a constant
  times $\sqrt X$. Allowing larger terms, at least order
  $\sqrt X\log X$ classes $d\le X$ occur.

We believe the [uniform index theorem](../../PRIOR-WORK.md#lucas-index-bound)
is new. The proof does not give a bound for the heights of
both parameters varying together at indices at least eight.
See the [separate comparison for the seventh term](../../PRIOR-WORK.md#seventh-term-counts).

## Simultaneous residue sets

[Cherukupally's Conjecture 3.3](https://arxiv.org/pdf/2603.17434v2#page=5)
asks if at most three integers $1\le a<n$ satisfy $n\mid a^2-1$
and $a\mid n^2-1$. These form $A(n)$. The nontrivial companions
correspond to terms at indices at least three with $Q=1$.
The general conjecture remains open.

- [Two shifted families](SHIFTS.md). For all integers $x\ge3$,
  $A(x^2-1)=\{1,x,x^2-2\}$ and $A(x^2+1)=\{1,x^2\}$.
- [Counting collisions](COUNTING.md). The set has size
  $O((\log n)^{2/3}(\log\log n)^{1/3})$. For every $\epsilon>0$
  only $O_\epsilon(X^\epsilon)$ integers up to $X$ can violate
  the conjecture.
- [Square classes](FILTER.md). Among squares, only 144 and
  38613796 have a third companion. For prime multiples of
  squares, any violation requires least prime factor at least 47.

## Verification

Use Python 3.12 and SymPy 1.14.0 in this directory. Run

```sh
python3 check_indices.py
python3 check_seventh.py
python3 check_shifts.py
python3 check_filter.py
```

The [index tests](check_indices.py) cover 4,739 terms and 361
repeated-root tests. The [seventh-term checks](check_seventh.py)
find 13,224 classes among 13,230 pairs at $X=45^6$ and test
11 admissible multiples among the first 21 multiples of a point.
The [shift tests](check_shifts.py) cover 50,000 terms and 597
complete residue sets. The [local filter](check_filter.py) finds
the first repeated candidate residue at the prime 383. The
finite checks do not certify asymptotic claims.

For Lean use the pinned [toolchain](lean-toolchain) 4.36.0 and
[Mathlib revision](lakefile.toml). Run

```sh
lake update
sh check-lean.sh
```

The [script](check-lean.sh) exports the three declarations in
[ResidueChecks.lean](ResidueChecks.lean) and replays the export.
A successful replay exits with code zero.

- `ResidueOrbits.shifted_terms` excludes shifts by one of
  higher Lucas terms under the [two inputs](SHIFTS.md#two-inputs).
- `ResidueOrbits.residue_sets` deduces both membership
  equivalences from this exclusion.
- `ResidueOrbits.exact_residues` combines them, retaining both
  inputs as hypotheses. They are justified in writing.

[Prior work and scope](../../PRIOR-WORK.md#lucas-index-bound)
