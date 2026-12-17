# A negative term in the middle hyperpfaffian expansion

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Exact calculation](check.py)

[Aboud, Belbachir and Luque, Conjecture 4.4](https://arxiv.org/pdf/2612.21942v1#page=16)
asks whether every nonzero term of their middle Laplace expansion
equals the square of its first minor. **No.** Take eight families
and blocks of size two. Each four-digit string lists the families
containing one symbol, in order from symbol 1 through symbol 16.

~~~text
1234 1234 1234 2348 1245 3458 1468 1256
2467 1378 1357 3567 2678 5678 5678 5678
~~~

Each digit occurs eight times. The shuffle sign is positive. The first
minor is $-4\,461\,480$ and its complement is $6\,167\,340$. The
signed product is $-27\,515\,464\,063\,200$, while the proposed
square is $19\,904\,803\,790\,400$.

## Why the sign matters

Encode each symbol by a determinant of order four. In the product of
the sixteen determinants, extract the monomial having exponent two
in every variable. A permutation of the 64 incidences relates the
coefficient to the ordered minor. The preprint gives this sign
argument and a separate recurrence using layer and family inversions.

Relabeling symbols and swapping the two sides gives at least
$2\cdot 16!/(3!)^2$ negative ordered summands. The sum of the first
squares strictly exceeds the Laplace sum. This rules out the associated
self-duality. The example leaves the sign of the total and the
Alon–Tarsi conjecture open.

We believe this counterexample is new. See the
[dated comparison](../../PRIOR-WORK.md#complementary-hyperpfaffian-minors).

## Reproduce the checks

In this directory, use Python 3.8 or later with the standard library.
The two ordered coefficients should be $-107\,075\,520$ and $148\,016\,160$.

~~~sh
python3 check.py
~~~

With Lean 4.36.0 and the [pinned Mathlib revision](lakefile.toml), run

~~~sh
lake exe cache get Mathlib.GroupTheory.Perm.Sign Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Ring Mathlib.Tactic.Linarith
lake build Check
~~~

[Check.lean](Check.lean) prints the five statements and their axioms.
Only `propext`, `Classical.choice` and `Quot.sound` occur.
[Definitions](AstraLive/Defs.lean) and [proofs](AstraLive/Solution.lean)
cover both type lists, the exponents, an abstract composition of signs,
the coefficient convolution, the square gap identity and the final
arithmetic conditional on the two counts. The layer correspondence and
the orbit argument have written proofs. The large integer counts are
checked outside Lean.

Vincent Zhu directed the research. OpenAI Codex found the example,
developed the proof and computations, wrote the paper and formalized
parts in Lean. Separate Codex sessions reviewed the argument.
This preprint has not been peer reviewed.
