# Two-tap filters over a radix ring

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

The exact radix-ring product count is n + ceil((n−1)/p), with p the least prime missing from the radix. The paper gives the precise hypotheses and the written argument.

## Unequal corrections

For the least prime p missing from B, the two-tap pencil has a radix-B formula with n+ceil((n−1)/p) terms. At q=B^L its n main terms are O(q^(n−1)), one correction is O(q^−2), and each additional correction is O(q^−2 B^−E), on a common B-power grid of exponent O(L+E+1).

Fixed integers B,n ≥ 2. L ≥ 1 and E ≥ 0 integers. Term coefficients in Z[1/B], complete entries measured over the reals. Constants may depend on n,B only.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-unequal-corrections)

## Binary grid

For all sufficiently large powers q of two, the two-tap pair admits n main terms O(q^(n−1)) and floor(n/2) corrections O(q^−2) on the exact grid of denominator q².

Each complete simple term has dyadic entries. Dimension n ≥ 2 fixed. This is a sufficient denominator, not necessarily the least for the computed witness.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-binary-grid)

## Correction lower

For n main terms and k corrections of size at most C/q² on a common grid of denominator D one has q² ≪ D and q^(n−1) ≪ D^k.

Exact pair (I,J) for n ≥ 2, k ≥ 1, q,D positive integers. Fixed integer entry bound C. No normalization of either slice. Constants may depend on n,k,C.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-correction-lower)

## Local rank

For p prime and D an integer nonzero modulo p, an integer m-term representation of D times (I,J) requires (p+1)n ≤ pm+1.

Lower shift of size n ≥ 2, both slices expressed with common rank-one integer matrix factors. The coefficients of the two slices can differ. The factors and D need no sign assumptions.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-local-rank)

[Checked Lean lemma](lean/lower/README.md).

## Normalized grid

If only the second slice is corrected and the main slopes are z_i/q with integer numerators of magnitude at most M, at most one zero, then q^ceil((n−1)/k) ≪ D.

Exact identity and lower shift on the common grid D, k ≥ 1, n ≥ 2, q,D positive integers. No size restriction on the k corrections. Every first-slice correction coefficient vanishes.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-normalized-grid)

[Checked Lean lemma](lean/normalized/README.md).

## Rational grid

At each integer scale q ≥ 1 a rational exact decomposition with n main terms O(q^(n−1)) and k corrections O(q^−2) admits a common denominator O(q^d), d=max(2,ceil((n−1)/k)).

Fixed n ≥ 2 and 1 ≤ k ≤ floor(n/2). Complete term entries on one grid. No restriction on prime factors.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-rational-grid)

## Tail weight

Above the radix length threshold, the infimum of the maximum term norm divided by its weight is comparable to max(S^(n+1),w_n^2 S^(n−1))^(−1/(n+1)), uniformly in length. Here S is the weight after the first n slots.

Exact two-tap formula over Z[1/B] with zero slots allowed. Fixed n,B ≥ 2. Nonincreasing weights w_i=2^b_i for nonnegative integer bits. m ≥ n+ceil((n−1)/p), p least prime not dividing B.

[Prior work](../../PRIOR-WORK.md#two-tap-grid-tail-weight)

## Reproduction and verification

[allocate.py](allocate.py), [balanced.py](balanced.py), [certificate.py](certificate.py), [examples.py](examples.py), [grid.py](grid.py), [localize.py](localize.py), [test_balanced.py](test_balanced.py), [test_grid.py](test_grid.py), [test_localize.py](test_localize.py).

Run python -B -m unittest discover from this directory to check the finite Python examples. Lean checks the cleared-denominator rank bound and the normalized-grid lower bound. The constructions and full norm law have written proofs.

## Attribution and prior work

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the arguments and formalized the linked lemmas. Liu studies the related real approximation problem. This paper studies exact radix-ring length, denominator growth and weighted term norms. [Original source](https://arxiv.org/abs/2612.21447v1).
