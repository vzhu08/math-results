# Large openings and winning extensions in Catch-Up

[Paper, version 1](large-openings.pdf) · [LaTeX](large-openings.tex) · [Prior work](../../PRIOR-WORK.md#large-openings-in-catch-up) · 19 December 2026

**Vincent Zhu** (research direction). OpenAI Codex developed the arguments, wrote the paper and programs and prepared the Lean proofs. Separate AI sessions contributed to the strategy for three pairs and reviewed the arguments. These are proposed results, without peer review.

## Large openings

In Catch-Up a player keeps picking until their score catches or passes the other score. At a tie the move passes. The [question of Isaksen, Ismail, Brams and Nealen](https://www.nealen.net/papers/catch-up-a-game-in-which-the-lead-alternates-2015.pdf) asks whether optimal play on 1 through N draws whenever the total is even. **That conjecture remains open.**

**Theorems 1 and 2.** If N ≥ 3 and the first pick is one of the largest ⌊(N − 2)/√5⌋ integers, the second player can start with 1 and avoid losing. This rules out about 44.7% of possible winning openings, for either parity. Equivalently the player behind after the picks 1 and b can avoid defeat whenever 3 ≤ b ≤ N and N − 2 ≥ √5 (N − b + 1). For b = N − 2 this holds for every N ≥ 6 and fails at N = 5.

More generally, remove f counters from 1 through N. If the current deficit m is still available, the player behind can avoid defeat when m ≥ (√5 − 1)(N − m) + 2f + 6. A hypothetical loss forces a larger deficit on a smaller set unless all suitable pairs summing to the current deficit have been blocked. The total weight used in any k groups of small picks is at most k(N − m − k). That bound makes blocking all the pairs impossible.

We believe this is a new linear range of excluded openings and a new bound for arbitrary missing counters, with moderate confidence. See the [comparison with earlier fixed offsets](../../PRIOR-WORK.md#large-openings-in-catch-up).

## Complete sequences

**Theorem 4.** Start with any finite set of positive integers of sum t − 1 ≥ 6. Choose a positive integer s with 7s ≤ t. Adjoin

    t, 2t, 2t+2s, 2t+3s, 4t+5s, 4t+7s, 4t+10s, 6t+6s.

The unique winning pick is t and the final margin is s + 1. If every integer subset sum from zero to the original total was possible, that property survives. Starting from 1 through N for N ≥ 3 and taking the largest allowed odd s gives an even total and a winning margin asymptotic to 1/215 of the total. For instance, on {1,2,3,7,14,16,17,33,35,38,48}, opening 7 secures 108 of 214 points.

We believe the eight-counter construction with this margin formula is new, with moderate confidence. The [earlier examples](../../PRIOR-WORK.md#complete-sequences-in-catch-up) already show that the possibility of an equal partition alone does not force a draw.

## Adjacent pairs

**Theorem 6.** Let the bases of three pairs be real numbers a ≥ 1, b ≥ a + 2 and c ≥ b + 2. Each pair consists of its base and the base plus one. At deficit one the player to move can draw by starting with x + 1. Use the first applicable rule.

1. Choose x = c when 2c ≤ 2a + b.
2. Choose x = b when 2b − a < c ≤ 2a − 2.
3. Otherwise choose x = a.

The five pairs based at 5q, 6q − 1, 7q, 8q − 1 and 9q have margin −2 at deficit one for q in {4,5,6} and for all real q ≥ 7. Rescale all weights and the deficit together for pairs of another width.

We believe the explicit strategy over this real domain and the varying exact-margin family are new, with moderate confidence. The [prior comparison](../../PRIOR-WORK.md#adjacent-pairs-in-catch-up) credits an earlier draw theorem for integer bases at least three and an explicit loss on five pairs.

## Verification

The general results have written proofs. Two separate Lean 4.36.0 checks cover specific parts. Neither is a proof of the [initial interval conjecture](https://github.com/google-deepmind/formal-conjectures/blob/d824babbad769d5dfaf05b19bed6958b6649987b/FormalConjectures/Paper/CatchUpConjecture.lean).

* [Rules](AstraLive/Defs.lean) and [ascent proof](AstraLive/Solution.lean). `CatchUpStep.advance` assumes the one-pick sign rules, the simultaneous losing and winning positions after the two possible first picks, and a complementary pair after each allowed sequence of small picks. It proves that a larger available deficit is losing. The counting argument in Section 3 supplies the pair condition on paper.
* [One-pick model](model/AstraLive/Defs.lean) and [finite certificate](model/AstraLive/Solution.lean). `CatchUpCertificate.bounded_certificate` checks all 28 margins in Section 6 for the doubled seven-counter set. The extension from a finite table to the real parameter regions is a written argument.

In the project directory and separately in `model/`, run `lake build`. The first project uses Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `lake update` and `lake exe cache get` there first. The second project uses only Lean's standard library. Each has its own module tree.

Run the independent checks here with Python 3.7 or later and assertions enabled.

```text
python -B endpoints.py
python -B verify.py
python -B three_pairs.py
```

[Endpoints](endpoints.py) uses individual picks. It verifies six small cases and the margins −1, 1, 0, 0, 1 for the third-largest reply at N = 5 through 9. [Tail verification](verify.py) uses whole turns. It checks 409 distinct signed forms, 2,272 positions, the doubled base case and the four five-pair margins. [Three pairs](three_pairs.py) independently checks the draw on 7,480 relative cells from 59 cutting planes. It includes the equality cases, since an exact catch passes the move.
