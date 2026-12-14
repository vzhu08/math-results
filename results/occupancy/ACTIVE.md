# Reducing to the components at the sampling scale

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

The [parity-corrected local theorem](PARITY.md) extends to some
connected graphs of unbounded size even when every finite vertex
deletion leaves an infinite component. Here is a test for a fixed
law on loopless edges at sample size $n$.

1. Remove the vertices with $np_i\ge8\log n$, where $p_i$ is
   the probability one edge contains $i$. Keep the residual part of
   each edge, possibly a singleton or empty.
2. Optionally replace some more residual edges by the empty outcome,
   with total probability at most $C n^{-4}$.
3. Suppose the residual components have at most $K$ vertices for
   all sufficiently large $n$, with $C,K$ fixed. Write $\delta_n$
   for the probability the residual outcome is nonempty.

Then $\delta_n\to0$. With the notation of the parity theorem the
error on the left of (1), for fixed sample size, is

$$
 O_{C,K}\left(\sigma^{-1}+\delta_n+n^{-1}\right)
$$

as $\sigma\to\infty$. For Poisson samples it is $O_{C,K}(1/\sigma)$.
The same bounds hold for varying laws if $\delta_n\to0$ is imposed.

## Proof

For a fixed law every edge of positive probability eventually has
both endpoints removed, so dominated convergence gives the assertion
about $\delta_n$. Use the number removed as a deterministic offset.
In both sampling designs this modified count agrees with the actual
one except with probability $O_C(n^{-3})$. At most $2n$ removed
vertices each have miss probability at most $n^{-8}$, and the
expected number of discarded observations is at most $C n^{-3}$.
The difference also has $L^2$ norm $O_C(n^{-3/2})$, by summing the
norms of the removed vacancy indicators and using twice the count
of discarded observations, which is binomial or Poisson with mean
at most $C n^{-3}$.

Apply the independent-component proof to the modified Poisson
count with singleton outcomes allowed. Its standard deviation is
$O_K(\sqrt n)$ since each component has second moment at most
$K$ times its mean and at most $2n$ vertices are seen in expectation
before adding the offset. This proves the Poisson assertion after
restoring the small error. The count's variance can even be bounded
by $2Kn\delta_n$ before restoring the error.

For the modified fixed count take the empty outcome as the entire
core in equation (4) of [the parity proof](PARITY.md). We can sharpen
that estimate at the mode. With $M$ the Poisson number of nonempty
outcomes of mean $n\delta_n$, the weight has bounded supremum and

$$
 |w(M)-1|\le C\left(\delta_n+
                \frac{1+|M-n\delta_n|^2}{n}\right).
$$

Indeed set $h=n(1-\delta_n)$, which is at least $n/2$ eventually.
For the Poisson mass $p_h$ the first difference at the integer
nearest $h$ is $O(n^{-3/2})$ by the adjacent mass ratio and the
maximum mass bound. All second differences are $O(n^{-3/2})$ by
integrating $|1-e^{it}|^2 e^{-h(1-\cos t)}$ on $[-\pi,\pi]$.
Sum these bounds from the nearest integer and use the same Stirling
estimate at that integer and denominator of order $n^{-1/2}$ as
before. Thus $\|w-1\|_2=O(\delta_n+n^{-1})$ by the central fourth
moment $3(n\delta_n)^2+n\delta_n$.

Since the weight is bounded, divergent fixed variance implies
divergent Poisson variance, by centering at
the Poisson mean. The same split into two variance blocks shows
that the pointwise difference times the Poisson standard deviation
is $O_K(\delta_n+n^{-1})$. Use
$|M-\mathbb E M|^2\le2\sum_{j=1}^2|M_j-\mathbb E M_j|^2$,
the point mass bound on the other block, and the sum of the
two block variances $n\delta_n$. Cauchy–Schwarz and the fourth
moment bound there give that same order for the change of parity
probabilities, the standardized mean shift and the relative change
in standard deviation. The normal density is uniformly Lipschitz
under these small translations and dilations since both $\varphi'$
and $x\varphi'(x)$ are bounded. This proves the stated estimate,
including after restoring the removed vertices and edges.

## An infinite connected example

Join a countable star and a one-sided infinite path at the star
center. Give the successive path edges probabilities $e^{-2^j}$
for $j\ge1$, and the star edges probabilities $c/j^2$ for $j\ge1$,
with $c$ chosen to normalize. The center is removed for large $n$.
A surviving path edge cannot have probability above $8\log n/n$.
Discard all path edges with probabilities below $n^{-4}$, whose
total is at most $2n^{-4}$ since the probabilities square at
each step. Every remaining nonempty path edge has

$$
 \log n-\log(8\log n)\le2^j\le4\log n.
$$

Only boundedly many powers of two fit. The remaining star edges
are singletons. The Poisson variance diverges from order $\sqrt n$
star leaves with intensities between one and two, independent of
the path and one another after the center is removed. The comparison
in the proof gives divergence also in the fixed model. No finite
vertex deletion could have removed the entire infinite path tail.

This test still excludes laws with large connected components
persisting among the intermediate intensities.

We believe this sampling-scale criterion is new. See the
[dated comparison](../../PRIOR-WORK.md#components-at-sampling-scale).
