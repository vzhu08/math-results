# Canonical labeling evidence

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics and verification)

13 December 2026 · Graph alignment, version 7

## Earlier proofs of the finite theorem

**Priority correction, 13 December 2026.** The finite theorem was already proved. On 2 December [Open Math Agents credited @alireza-karimi](https://github.com/lefttosolve2/open-math-agents/commit/83f1bdc3730d172b83cad9b5ce7b45c01c08fb98) with [a Lean solution](https://github.com/lefttosolve2/open-math-agents/blob/83f1bdc3730d172b83cad9b5ce7b45c01c08fb98/proofs/mo-221066.lean#L334-L350). [Musemath posted another proof on 8 December](https://github.com/Allknowingroger/Musemath/blob/6463058e9b8322cbd194755a95239a8c4e1a7ecf/proofs/mo-221066.lean). Our [version 5](https://github.com/vzhu08/math-results/blob/7ddb870be87b72c861a0e3189345ff7e269b112b/results/graph-alignment/LABEL-CHECKS.md) missed both. Our Lean file is an alternative proof.

The [2 December statement](https://github.com/lefttosolve2/open-math-agents/blob/83f1bdc3730d172b83cad9b5ce7b45c01c08fb98/statements/mo-221066.lean#L66-L73) has Git blob `56cf84df1ccee0f5ab104abc94996120fef9b1d3`, identical to the one used here. The earlier proofs use a single edge and a matching among their five graphs. Our proof uses two incident edges and a three-edge path instead. The sharp minimum of 4/25 for the specific uniform example and the asymptotic estimates below are separate written claims. We checked the earlier sources by inspection. The kernel checks reported here concern our files.

## Our formal verification

[The question by Mathias](https://mathoverflow.net/questions/221066) (16 October 2015 edit) leaves the probability law unspecified. We use ordinary undirected simple graphs, unit insertion and deletion costs, and half the entrywise matrix distance. See [the proof and interpretation](CANONICAL.md).

The pinned Lean comparator accepted **OMA.S_mo_221066.main**, with only `propext`, `Classical.choice` and `Quot.sound`. It checks, for every size and canonical labeling, the identity between expected loss and twice the expected improvement in overlap, nonnegativity for every joint law, and existence of two iid laws giving zero and strictly positive loss for each size at least four.

The secondary [Open Math Agents statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-221066.lean) was frozen at Git blob `56cf84df1ccee0f5ab104abc94996120fef9b1d3`. The comparator was run against those definitions and the original theorem type, with definitions in the common model module and matching tactic imports for challenge and solution. We then checked a separately written local model with the same conventions and the same proof body. There is no claim about a submission or acceptance by that project.

* [Local definitions](AstraLive/GapModel.lean) · [Proof](AstraLive/Gap.lean).
* The positive-law proof uses a full-support uniform law after establishing a strict pair. The explicit value $`4/25`$ for the five-graph law is a written result, independently checked at order four below.
* The proof does not assume how Nauty resolves its choices. It covers any deterministic canonical representative under these conventions.

## Finite sign inequality

[Label model](AstraLive/LabelModel.lean) · [Proof](AstraLive/Label.lean). The pinned comparator also accepted **OrbitLabels.bias_bound**, with the same three standard axioms. Start from a uniform binary word, pick any one of $`M`$ fixed bijections of word space as a function of the word, and apply it. The sum of squares of the coordinate means in sign encoding is at most $`2\log M`$. This follows by factoring the exponential moment on the cube and bounding the exponential of the selected value by a sum over the choices.

Taking edge bits, $`M=n!`$ and vertex permutations acting on words gives $`B(C)\le\log(n!)/2`$ at $`p=1/2`$, since each sign mean is twice an edge bias. This interpretation is written. Neither Lean result proves any asymptotic claim.

## Reproduction

Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In the [pinned project](lake-manifest.json) run `sh check-lean.sh` from this directory. It builds the five declarations in [the entry point](AstraLive.lean), prints their axioms and checks their export with the Lean default kernel. Expect `Lean default kernel accepts the solution`. The files here rename the two local model imports so all five declarations can be checked together.

Run `python -B check-labels.py` from the graph alignment directory with Python 3.7 or later and assertions enabled. [The checker](check-labels.py) exhausts all joint choices of the five representatives on four vertices and independently checks the two sets of leaf quotas in the [nested construction](LABEL-SPARSE.md) for a grid of irrational slopes.

    Four vertices: 27648 choices, 144 minimizers, minimum iid loss 4/25
    Nested trees: 990 slope pairs through size 100, 4434 splits, 228520 connected sets through size 10

## Written results and scope

Separate AI reviews examined the obstruction, the entropy bound, [the small-tilt result](DENSE.md), [the boundary argument](LABEL-BOUNDARY.md), [the sparse paired construction](LABEL-SPARSE.md) and [the worst-case law](WORST.md). The fixed-list observation in the last note follows by summing the fixed-origin bound. The list equivalents are first-order statements for the total gain, with no separate precision for a negligible summand. The sparse paired construction does not cover arbitrary Cartesian splits. The worst-case law is chosen after the rules. These reviews and numerical checks do not constitute peer review or formal verification of those arguments.

For the extensions we searched the MathOverflow thread, the Open Math Agents statement, graph edit distance and canonical labeling, random graph alignment, graph compression, and stability of canonicalization. We did not locate these combined quantitative conclusions. This is no claim of priority. The source question concerns an expected difference. The list problems and the sharp worst-case extension are additional questions posed here.
