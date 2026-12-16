# Optimal label dependence

**Vincent Zhu** (research direction) · AI-assisted proof · 16 December 2026

We believe the optimal passive label order for this efficient learner on
the union of the two promises is new, with moderate confidence.
See [the comparison](../../PRIOR-WORK.md#co-training-from-low-rank-pairs).
The lower bound uses the standard random-sign argument.

Under the promises in [the algorithm](README.md), the worst-case number of
random labels needed, allowing arbitrary unlabeled access, is

$$
 \Theta\big((k+\log(1/\delta))/\epsilon\big)
$$

for $k\ge4$, $0<\epsilon\le1/16$, $0<\delta\le1/4$, over dimensions at
least $k$ with enough bits for the basis vectors. The efficient upper
bound is for each fixed $k$ and holds also for $\epsilon\le1/4$ in any
dimension. Its running time exponent depends on $k$.

## Upper bound

Keep the same representatives and minimization rule, using a fresh
labeled sample of size
$N=\lceil 32(4k+\log(32/\delta))/\epsilon\rceil$.
Condition on the previous good events. For a representative of true joint
error $p$, let $\hat p$ be its empirical error. The representative with
$p\le 34\epsilon/256<\epsilon/4$ has
$\Pr(\hat p\ge\epsilon/2)\le\exp(-N\epsilon/12)$ by binomial domination
and the multiplicative Chernoff bound. For a bad representative of
$p>\epsilon$, the probability of $\hat p\le\epsilon/2$ is at most
$\exp(-Np/8)$.

Group bad representatives by $2^j\epsilon<p\le2^{j+1}\epsilon$, $j\ge0$.
Under the positive semidefinite promise each member satisfies
$\|h-f\|_B\le 2\sqrt p$, since $B(u,u)\le E[u(X)^2]$.
The separation proved in the algorithm is greater than
$\sqrt{38\epsilon/256}>\sqrt\epsilon/3$.
Thus the number in shell $j$ is at most
$(1+12\sqrt{2^{j+1}})^k\le(18\cdot2^{j/2})^k$ by disjoint balls.
Under the product promise the same bound follows from four representatives.
In both cases its logarithm is at most $3k\,2^j$.
The union bound for bad representatives is therefore at most

$$
 \sum_{j\ge0}\exp((3k-N\epsilon/8)2^j)
 \le \sum_{j\ge0}(\delta/32)^{j+1}<\delta/16.
$$

The good representative's upper tail costs less than $\delta/16$ too.
This replaces just the last $\delta/8$ in the algorithm.

## Lower bound

Take $X=Z$ on the $k$ coordinate unit vectors, so the pair law is
diagonal. All signs on them are realizable by one linear separator.
Let $m=k-1$. Each of $m$ rare points has mass $8\epsilon/m$ and the
last point gets the balance. Assign independent uniform signs to the rare
points. Even given the whole unlabeled law, if $N\le m/(32\epsilon)$,
each rare point is unseen in the labeled sample with probability at
least $3/4$. Its label then remains a fair sign. The expected number
of errors on those points is at least $3m/8$, including for randomized
learners. Success entails at most $m/8$ errors. Since the count is at
most $m$, failure has probability at least $2/7$ on average. Some fixed
choice of signs has at least that failure probability.

Separately use two points with one mass $2\epsilon$ and hide its sign.
Average failure is at least $(1-2\epsilon)^N/2$. Consequently
$N\ge\log(1/(2\delta))/(4\epsilon)$ using
$-\log(1-2\epsilon)\le4\epsilon$. The maximum of the two lower bounds
gives the asserted order.
