# Prior work and claim boundaries

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

Search date 12 December 2026. This is a record of public sources checked, including AI-assisted research. An unsuccessful search cannot rule out an unindexed preprint, an equivalent theorem under another name or private work.

## Reconstruction from subtree counts

- [Bartha and Burcsi, *Reconstructibility of trees from subtree size frequencies* (2014), pp. 437 and 442](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/03-bartha-burcsi-final.pdf#page=8) define the global and vertex-rooted vectors. Their fourth question in §6 explicitly asks about using all of them. The 30-vertex example gives the two trees, an explicit vertex bijection preserving every polynomial and a proof of nonisomorphism. The global vector is also checked directly.
- [Bartha, *Reconstruction of Rooted Directed Trees* (2019), pp. 258–261](https://acta.bibl.u-szeged.hu/64711/1/cybernetica_024_numb_002_249-262.pdf#page=10) gives the seven-vertex pair and infinite extensions for one root. The limiting conjecture is on [printed p. 261](https://acta.bibl.u-szeged.hu/64711/1/cybernetica_024_numb_002_249-262.pdf#page=13), after Table 1. It is also in the [2018 proceedings version, final page](https://acta.bibl.u-szeged.hu/61765/1/cscs_2018_073-076.pdf#page=4). We use the known pair. Our claims concern simultaneous equality at all vertices and the rate of decay of the number of possible observations relative to the tree count.
- [Bartha's doctoral thesis (2021)](https://doi.org/10.15476/elte.2021.095), chapters 4–5, was checked for later answers. [Wagner and Wang, *Indistinguishable Trees and Graphs* (2014)](https://digitalcommons.georgiasouthern.edu/math-sci-facpubs/219/) give a closely related substitution method using indistinguishable vertices for global invariants. [Aliste-Prieto, Martin, Wagner and Zamora](https://arxiv.org/abs/2402.10333) construct large families sharing the global polynomial that counts by both size and number of leaves. Our comparison uses the complete multiset of univariate counts at individual vertices. No claim about equality of chromatic symmetric functions is made.
- The generating-function method for the exponential estimate is classical. Compare [Otter, *The Number of Trees* (1948)](https://users.math.msu.edu/users/magyarp/Math482/Otter-Trees.pdf) and the literature on avoiding a fixed limb. The [proof](reconstruction.md) gives the needed estimate directly for an exact descendant subtree. The specific contribution here is to identify an interchangeable pair, show every class has an avoiding representative and apply the estimate, also for the entire collection of local counts.

## Reliability

[Yu, *Properties of Node Reliability Polynomials* (TU Delft, 2022)](https://repository.tudelft.nl/record/uuid:1e3f4a48-50b5-4e7d-9907-6f052fcc3216) treats the arbitrary-intersections question as answered in the abstract. [Chapter 3](https://repository.tudelft.nl/file/File_35464569-654a-4b1a-be98-fe8dce043f11#page=31) studies graphs with equal order and size. The passages extending the odd and even iterations on [p. 27](https://repository.tudelft.nl/file/File_35464569-654a-4b1a-be98-fe8dce043f11#page=37) and [p. 30](https://repository.tudelft.nl/file/File_35464569-654a-4b1a-be98-fe8dce043f11#page=40) present beliefs. There is a concrete issue with the [composition rule in Theorem 3.1](https://repository.tudelft.nl/file/File_35464569-654a-4b1a-be98-fe8dce043f11#page=33).

Take the lexicographic product $K_2[P_3]$ and $p=1/2$. The inner graph succeeds on six of its eight subsets, so composing the two reliability functions gives $1-(1-6/8)^2=60/64$. In the product a set meeting both fibers induces a connected graph irrespective of internal connectivity. The only failures are the empty set and the two sets consisting of just the endpoints of a single fiber. This gives $61/64$, also checked by enumerating all nonempty subsets in [verify.py](verify.py).

[Brown and Mol, Lemma 4.2](https://arxiv.org/pdf/1607.08496#page=10) had already given the correct identity in connected-set coordinates. In probability coordinates, with $n=|V(G)|$, $q=1-(1-p)^{|V(H)|}$ and $r=\operatorname{NRel}(H,p)$, it becomes

$$
\operatorname{NRel}(G[H],p)=\operatorname{NRel}(G,q)+n(1-q)^{n-1}(r-q).
$$

The correction accounts for exactly one occupied fiber. This problem with the composition step does not disprove the existence claim. The [two constructions](crossings.md) give independent proofs, with the stronger one prescribing the polynomial difference for bounded-degree trees.

Other relevant work includes [Tittmann, Averbouch and Makowsky](https://arxiv.org/abs/0812.4147) on induced-subgraph counting, [Kelmans](https://archive.dimacs.rutgers.edu/TechnicalReports/abstracts/1998/98-39.html) on crossing multiplicities in edge reliability, [Brown, Koç and Kooij](https://www.nas.ewi.tudelft.nl/Publications/2011_Brown.pdf) on all-terminal edge reliability crossings and [Brown and Mol](https://arxiv.org/abs/2103.13923) on extrema and inflections of a single node-reliability curve. Edge failures and vertex failures give different probability models.

## Explicit checks for AI-assisted work

Searches covered the question wording, authors and citations, RSTF and STF equivalence, rooted and local subtree polynomials, reconstruction from a multiset of vertex measurements, tree polynomial differences, vertex and residual connectedness reliability, crossings, prescribed roots and multiplicities. Searches included arXiv, public GitHub projects, Hexagon, AI preprint indexes and public company research.

- Public company sources included the [OpenAI mathematics index](https://github.com/openai/math/blob/main/overview.tex), [Anthropic's formal mathematics repository](https://github.com/anthropics/formal-math) and Google DeepMind's [Aletheia](https://github.com/google-deepmind/superhuman/blob/main/aletheia/README.md) and [AlphaEvolve](https://deepmind.google/blog/alphaevolve-a-gemini-powered-coding-agent-for-designing-advanced-algorithms/) research. I found no matching resolution in the public results checked.
- [Lucas Alves de Almeida](https://hexagonmath.org/2611.00029v1) discloses AI assistance from Claude and ChatGPT. The work uses cones and sums for the total number of connected sets of a single graph. This scalar inverse problem differs from prescribing every coefficient of a difference.
- [Carptopus's Codex-assisted work](https://github.com/Carptopus/MathExplore-Notes/blob/master/research/connected-set-polynomial-counterexamples/README.md) concerns unimodality of individual connected-set polynomials. [The public AI-assisted Brown–Mol audit](https://itsdavis.com/solved-conjectures/results/brown-mol/algebra_prior_audit/) treats restrictions on zeros of individual subtree polynomials, as does related work by [Jin, Ma and Wang](https://arxiv.org/abs/2608.07898). A separate [AI-assisted result](https://hexagonmath.org/2611.00151v1) treats mean subtree order under edge contraction.
- I found no matching proof of the two named reconstruction questions or the bounded-degree polynomial realization theorem. The appropriate claim is a proposed solution with no earlier equivalent located in this search. External expert review and independent priority checks remain useful.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
