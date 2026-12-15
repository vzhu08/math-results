# Exceptional small terms in binary recurrences

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the proofs, literature comparison,
arithmetic tests and Lean formalization. The unconditional
bounds are written proofs. A conditional norm estimate has
a separate Lean proof.

Fix a recurrence with integer coefficients and initial values

$$
u_0=P,\quad u_1=Q,\quad u_{n+2}=A u_{n+1}-B u_n.
$$

Suppose $ABPQ\ne0$, $A^2<4B$ and the two characteristic
roots have ratio of infinite order. The
[Hajdu–Tijdeman conjecture after Theorem 2.3](https://link.springer.com/article/10.1007/s11139-025-01269-2)
asks for growth beyond an index depending only on the starting
values. Our results give a partial answer.

## One possible exception across all starts

Write $q=Q/P$ in lowest terms with $P>0$ and set
$h=\max(P,|Q|)$. Larger integer multiples only help the lower
bound. For each $A,B$ there is **at most one pair** $(q,n)$
such that

$$
n\ge C\log(2h),\qquad |u_n|\le B^{n/3}
$$

for an absolute effective $C$. Here the starting slope is allowed
to vary. Moreover, among $B\le X$, all such pairs give only

$$
O((1+\log X)^2)
$$

distinct triples $(n,A^2/B,qA/B)$. In particular for any one
fixed start, only that many coefficient pairs can have a small
term in this range.

- [Growth and uniqueness](GROWTH.md). The index is always
  $O(\log(2Bh))$ for a small term. Comparing phases of two
  unusually small terms forces a rational equality between the
  slopes, then a contradiction unless both pairs coincide.
- [Counting on short arcs](ARCS.md). After clearing denominators,
  an approximate parametrization uses a bounded number of
  powers of the root ratio. This gives a determinant argument
  uniform in the index.
- [Rational directions](WINDING.md). If the argument of the
  upper root approaches a rational multiple of $\pi$ sufficiently
  fast, even this last exception disappears. In particular the
  uniform bound holds for $|A|\le c\sqrt B/\log B$.
- [A weak abc criterion](ABC.md) gives the conjecture assuming a
  bound stated in [OpenAI's external Lean development](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60).
  The 15 December comparison explains the specialization.

We believe the [simultaneous exception and counting bounds](../../PRIOR-WORK.md#small-terms-with-nonreal-roots)
are new. The comparison distinguishes the existing theorem on
zero terms and the classical logarithm estimates.

## Verification

Use Python 3.12, standard library only.

```sh
python3 check_growth.py
```

The [arithmetic checker](check_growth.py) verifies the norm,
coprime reduction when both variables are nonzero, and phase
identity on a sample of 170,940 terms. It counts five zeros and
4,406 nonzero small terms before the index cutoff is imposed.
The substitution matrices of degrees 1 through 10 have ranks
3, 6, 10, 15, 21, 28, 36, 45, 55, 66 modulo 1,000,003.

Use [Lean 4.36.0](lean-toolchain) and the [pinned Mathlib](lakefile.toml).

```sh
lake update
sh check-lean.sh
```

The [script](check-lean.sh) checks the export of
`BinaryGrowth.norm_bound` in [NormBound.lean](NormBound.lean).
Success gives exit code zero. For $X^2+D U^2=H B^n$, $U^3\le B^n$
with positive $X,D,U,H,B$, Lean verifies the conclusion
$B^n\le K^6 D^{78} B^{42} H^{27}$ under the explicit abc
hypothesis with exponent $7/6$ and constant $K$. This local proof
assumes that premise. The external proof has not been replayed
here. The application to the recurrence and the analytic estimates
are outside this formalization.
