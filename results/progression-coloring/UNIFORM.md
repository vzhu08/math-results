# A quantitative consequence for uniform subsets of cyclic groups

**Comparison, 15 December 2026.** [Research log 32](https://github.com/555tery/quandle-orbit-series/issues/135#issuecomment-7682550265) proposes a stronger estimate from a different palette bound. We have not verified that claim. The comparison below is with the cited Davis and Codex result.

**Vincent Zhu (research direction) and OpenAI Codex (quantitative application and writing)** · 13 December 2026

This is a consequence of the [coloring estimate](README.md) using the written transfer in [Cinna Davis and GPT-6.2 Astra's project](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/), [density proof at revision febd5dbf0](https://github.com/1337isnot1337/solved-conjectures/blob/febd5dbf0bf18e458ef4bc6325478e9316073ca8/results/ruzsa-uniform-progressions/density.md), based on [Deng, Tidor and Zhao](https://doi.org/10.1017/S0305004125000106). The contribution here is a stronger rate in the density. The qualitative resolution of [Ruzsa's question](https://ecroot.math.gatech.edu/E2S-01-11.pdf) and the simultaneous transfer belong to the earlier work.

Fix $`k\ge4`$ and a nonempty finite collection $`\mathcal A`$ of strictly increasing integer $`k`$-tuples. For every sufficiently small fixed $`\alpha>0`$ put $`T=\log(1/\alpha)`$. There are subsets $`A_N\subseteq G_N=\mathbb Z/N\mathbb Z`$ of size $`\lceil\alpha N\rceil`$ with normalized Gowers norm $`\|1_{A_N}-\alpha\|_{U^{k-2}}=o(1)`$ as $`N\to\infty`$ and

```math
 \limsup_{N\to\infty}\max_{a\in\mathcal A}
   \frac1{N^2}\sum_{x,d\in G_N} \prod_{i=1}^k 1_{A_N}(x+a_i d)
 \le \exp\!\left(-c_{\mathcal A}
            \frac{T^{10/9}}{(\log T)^{5/9}}\right).
```

This counts all steps. It improves the exponent scale $`T\log T`$ of the cited December 12 bound. In particular it applies to four consecutive indices with $`U^2`$ uniformity.

## Substitution into the transfer

We spell out the dependence on the free parameter $`M`$ in the cited proof. Let $`H`$ be the largest span of the tuples, $`L`$ the lcm of their positive differences, and $`W`$ the maximum sum of absolute integer interpolation weights from its §1. All are fixed before choosing $`\alpha`$. A coloring at length $`M`$ with $`K`$ colors and the partial-progression property of the main theorem supplies a circle labeling with at most $`R=(4HL)^2K`$ labels by §1. Sections 2 and 3 give the uniform sets and a limit superior at most $`2/M`$ whenever

```math
              J=1+|\mathcal A|R^k,\qquad 2W^2 J\alpha<1
```

for small $`\alpha`$. In fact $`J`$ is the size of the height alphabet obtained by a union bound over the tuples of labels. The displayed inequality places the weighted error from the interval lengths below one unit of the height grid. The construction then restricts the steps to $`\|(a_2-a_1)Ld/N\|_{\mathbb R/\mathbb Z}<1/M`$. Its equidistribution and size adjustment only require that $`M`$ be fixed as $`N`$ grows.

Take $`M=\lfloor\exp(\eta T^{10/9}/(\log T)^{5/9})\rfloor`$ with $`\eta>0`$ small and fixed. By (1) of the main theorem,

```math
 \log J\le O_{\mathcal A}(1)+O_{\mathcal A}\big((\log M)^{9/10}
                  \sqrt{\log\log M}\big)
             \le O_{\mathcal A}(1)+C_{\mathcal A}\eta^{9/10}T
```

for all sufficiently large $`T`$, with $`C_{\mathcal A}`$ independent of $`\eta\in(0,1)`$. Thus $`\log J\le T/2`$ on reducing $`\eta`$ and increasing the cutoff. The admissibility condition follows. The bound $`2/M`$ proves the claim, for example with $`c_{\mathcal A}=\eta/2`$.

The [unequal-radius proof](ADAPTIVE.md) improves the exponent in this corollary to $`T^{8/7}/(\log T)^{5/7}`$ up to a constant. Both are written arguments. No uniformity as $`\alpha`$ varies with $`N`$ is asserted.
