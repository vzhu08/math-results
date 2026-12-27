# Maximum commuting families of self-maps of a finite set

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#maximum-commuting-families-of-self-maps)

## Maximum families of full maps

For a set of size $n\ge7$, the maximum is $1+\max_{1\le r\le n}r^{n-r}$. Every maximum family consists of the identity and all maps into a maximizing $r$-set that send that set to a single chosen point within it. For $1\le n\le6$, the maximum is $2^{n-1}$. These families fix a chosen point and either fix each other point or send it there. At $n=2$, the permutation group is also a maximum family. Every maximum commuting family is a monoid. This settles [Cain, Malheiro and Paulista, Conjecture 4.1](https://d-nb.info/1346031509/34#page=16) and [Paulista, Conjecture 7.5](https://arxiv.org/html/2511.09495v1#S7).

## Partial maps and commuting cliques

[Prior work](../../PRIOR-WORK.md#partial-maps-and-cliques-from-the-full-map-classification)

Adjoining one fixed point for undefined values gives the maximum and the equality cases for partial maps. If $F(n)$ is the full-map maximum, the partial-map maximum is $F(n+1)$. For $n\ge1$ the commuting graphs with their centers deleted have clique numbers $F(n)-1$ for full maps and $F(n+1)-2$ for partial maps. On the empty set both monoids are singletons and both graphs are empty. The partial null family needs its identity adjoined to achieve the maximum.

## Verification

[Lean verifies](lean/README.md) attainment, the universal bound and the exact equality classification for pairwise commuting full-map families on every nonempty finite set. The empty-set case, the equivalence for subsemigroups, the partial-map classification and the clique formulas are written. The proof is independent of the [finite checks](check.py). The exact script checks the full families through six points, the partial families through five, the 105 displayed seven-point constructions and the numerical inequalities through 150. Three independent AI reviewers assessed the written arguments. Vincent Zhu directed the research. OpenAI Codex developed and checked the argument, wrote the finite checker and prepared the paper.
