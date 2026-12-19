# Which distributions can a sparse quadratic form approach?

**Vincent Zhu** · 19 December 2026 · Version 1

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Verification](#verification) · [Prior work](../../PRIOR-WORK.md#weak-closure-of-sparse-quadratic-forms)

Choose the vertices of a deterministic simple graph independently
and count edges whose endpoints were both chosen. Which distributions
can arise as limits when every vertex has small selection probability?

[Bhattacharya, Mukherjee and Mukherjee, page 1553](https://sites.stat.columbia.edu/sumitm/bernoulli_quad.pdf#page=6)
ask whether the class in their Definition 1.2 really needs to be
closed under weak convergence. **Yes.** Take a matching of $m$ edges
with selection probability $\sqrt{\lambda/m}$. The limiting count
is Poisson with mean $\lambda>0$. It is approached by stars with
Poisson numbers of leaves and centres, yet no member of the original
class has that law. The proof also gives non-Poisson examples with
all exponential moments.

## Characterization of the closure

The original model uses an integrable core of random edges on Poisson
points and independent private stars attached to them. Theorem 1.1
identifies its entire weak closure. Allow any locally finite deterministic
loopless graphex and add an independent Poisson number of disjoint edges,
called dust. For a limit with finite expectation the only addition
needed is dust. Precisely this finite-mean class is attainable under the
bounded positive expected-count hypothesis of the source paper.

## Prescribed sampling probabilities

Theorem 2.1 treats arbitrary independent vertex probabilities fixed
in advance with vanishing maximum. Let $L$ be the lower limit of
their sum in each row.

* If $L$ is finite, the attainable laws are exactly those from
  ordinary graphons on a feature interval of length $L$. Any
  convergent sequence of expectations has the mean of its limit law.
* If $L$ is infinite, one obtains the entire closure. The limiting
  expectation may take any value from the limit law's mean to
  infinity. Very rare high-degree centres realize the extra mean.

The classification works for whole sampled graphs after deleting
isolated vertices. Independent Poisson copies of a vertex with
probability $p$ have rate $-\log(1-p)$ in the coupling. This makes
the occupancy indicators exact. Only copies of visible endpoints
can change the outcome. For the converse we construct deterministic
hosts using two independent samples of the same random host.

## Detecting independent edges from the count

Theorem 3.1 gives a tail condition under which the scalar law determines
the dust intensity and all the star intensities. A finite positive
exponential moment suffices. A nonzero core would force a probability
of at least $\exp(-O(\sqrt{k}\log k))$ for counts at least $k$.
Once the core is excluded, a Laplace transform separates the dust
and stars. We leave open how far this identification extends to
heavier tails.

## Verification

The paper gives written proofs, including the examples, and uses
the published sampling coupling and the graphex compactness theorems
listed in its references. The results have not been formally verified
or peer reviewed. Earlier graphex theorems give the common-rate
classification and approximation results. We believe the new
results include strict separation for non-Poisson laws, identification
from light tails, and the classification for arbitrary prescribed
arrays including all choices of limiting mean.
[Scope and earlier work](../../PRIOR-WORK.md#weak-closure-of-sparse-quadratic-forms).

Vincent Zhu directed the research. OpenAI Codex agents developed
and checked the arguments and prepared the manuscript.
