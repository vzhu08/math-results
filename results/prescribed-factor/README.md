# A degree threshold for graph matrix products with a prescribed factor

**Vincent Zhu** · 17 December 2026 · [Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Construction and tests](reduction.py)

[Bose et al., Open Problem 8](https://arxiv.org/pdf/2612.22408#page=25)
asks whether a given simple graph adjacency matrix $A$ factors as
$BC$ when the singular adjacency matrix $B$ is specified. The unknown
$C$ must also be a symmetric zero-diagonal binary matrix. Multiplication
uses ordinary integer arithmetic on the same labelled vertex set.

**The decision problem is NP-complete.** For every fixed $d\ge 3$ this
holds even for a $d$-regular bipartite $B$ with target $K_{2N,2d}$.
The target has rank two and always has some factorization. The difficulty
lies in requiring that particular $B$.

- At maximum degree two in $B$, every entry constrains at most two
  unknown bits. A 2-SAT instance decides feasibility.
- For nullity $r$ of $B$, it suffices to solve at most $2^{\binom r2}$
  polynomial-sized rational linear systems. Symmetry and a choice of
  kernel coordinates determine the solution from a principal submatrix.

## How the reduction works

Adjoin a separate complete bipartite graph on two sets of $d$ labels
to a graph $H$. The target joins every old vertex to every label.
Reading the product in one direction forces a unique label for each old
vertex. Reading it in reverse forces every neighborhood to see each
label once. This is the covering condition for a bipartite $H$.
The proof constructs such graphs from ordinary coloring using a cyclic
ordering of the incidences at each vertex.

We believe the prescribed-factor hardness and sharp threshold are new.
The [comparison](../../PRIOR-WORK.md#graph-matrix-products-with-a-prescribed-factor)
explains the roles of graph coverings and the earlier unrestricted results.

## Verification

Use Lean 4.36.0 with the [pinned Mathlib revision](lakefile.toml).

~~~sh
lake exe cache get Mathlib.Data.Fintype.BigOperators Mathlib.Algebra.Order.BigOperators.Group.Finset
lake build Check
python -B reduction.py
~~~

- [`Prescribed.complete_iff`](AstraLive/Complete.lean) proves the
  equivalence for one complete bipartite target.
- [`Prescribed.factor_iff`](AstraLive/Solution.lean) proves the
  variant with two complete bipartite components.
- [`Prescribed.principal`](AstraLive/Principal.lean) checks that
  coordinate determination implies uniqueness from the principal block
  for adjacency matrices. The paper also uses this argument over the rationals.

[Check.lean](Check.lean) reports only `propext`, `Classical.choice` and
`Quot.sound`. The graph construction, complexity arguments, rank and
linear algebra algorithm are written. The Python tests cover all 63
nonempty labelled four-vertex graphs for each of three, four and five
colors, plus the complete graphs on five and six vertices for four and
five colors respectively. They check 35,261,544 product entries and three
negative certificates.

Vincent Zhu directed the research. OpenAI Codex developed the argument,
wrote the paper and code, and formalized the matrix statements. Separate
Codex sessions reviewed the proof. The preprint has not been peer reviewed.
