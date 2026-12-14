# Exactly one rare label

**Vincent Zhu** · Research direction · 14 December 2026

## Result

Let increasing events of independent bits each have probability at most
$\varepsilon<1$. Put $d$ equal to the probability none occurs. If every
event has at most $r$ bits that could individually turn it on at any point
where all events are false, then

$$
\Pr(\text{exactly one})\le
\left(1+\frac{r}{\log(1/\varepsilon)}\right)(-d\log d).
$$

Thus for monotone CNFs with clause width $o(\log(1/\varepsilon))$ the
sharp limiting upper bound is $1/e$. The avoidance curve is sharp too.
Input biases may vary. The number and total probability of the events
are unrestricted. See the [proof and weighted refinement](ONE.md).

This is a partial answer to [Jeff Kahn's conjecture, recorded by
Gladkov](https://www.math.ucla.edu/~pak/papers/Gladkov-thesis.pdf#page=122).
The result has a proposed written proof. We believe the weighted bound
and its consequence for these CNFs are new. See the
[dated comparison](../../PRIOR-WORK.md#one-rare-increasing-event).
The general conjecture remains open.

## How the argument works

Expose each input in stages, deferring any independent mark that would
already force a label. The probability of one deferred mark is controlled
by entropy. Several marks can force one label, so it matters how early
the first mark arrived. [Directed thinning](THINNING.md) bounds that
time even after excluding all the other labels. This gives the estimate
by charging only marks after activation.

## Verification

Run the following commands from this directory.

```sh
python3 -B check_one.py
sh check-lean.sh
```

The [finite check](check_one.py) uses exact rational arithmetic, including
enclosures for logarithms, for 1,026 directed comparisons and 3,420
three-label families with repetition. These tests support the proofs.

[Lean](Thinning.lean) proves the directed thinning inequality for
$1<v\le2$, including the finite product induction and the real power
estimate. The proof passed a local statement comparison and kernel
replay using Lean 4.36.0 and the [pinned mathlib](lakefile.toml).
The extension by composition and the exactly-one argument are written.
There has been no independent peer review.

Vincent Zhu directed the research. OpenAI's Astra model developed
the arguments, checked the sources, prepared the notes and carried
out the local computations and formal verification.
