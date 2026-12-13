# Checking the regular graph results

**Vincent Zhu** (research direction) and **OpenAI Codex** (mathematics, programming and verification)

13 December 2026 · Graph alignment, version 6

## Scope

These are written proofs with executable checks. The Lean declarations elsewhere in this project do not formalize the regular graph theorems.

* [The main construction](REGULAR.md) gives a sharp surplus for growing subpolynomial degrees and an algorithm achieving the surplus order for sufficiently large fixed degrees. The [technical lemmas](REGULAR-TOOLS.md) include the adaptive induced-subgraph Hamilton procedure.
* [The range argument](REGULAR-RANGE.md) uses both the anchor-cycle procedure and the [earlier deterministic algorithm](ALGORITHM.md). Its critical and dense conclusions concern unrestricted optima. In the sparse transfer the two sandwich probabilities differ. The proof allows half the logarithmic slack in the lower probability estimate while charging all work at the upper probability.
* [The template result](REGULAR-TEMPLATE.md) is existential. The implementation does not construct a canonical rule. It works on two labeled inputs jointly.

These results address the questions of [D'Ascenzo and Michielan, v1, pp. 27–28](https://arxiv.org/pdf/2610.41735v1#page=27). Their theorem already determines the order of the surplus at each fixed degree at least three. The new claims concern its algorithmic attainment at sufficiently large fixed degrees, the sharp growing-degree estimates and the single-template comparison. We do not determine the sharp fixed-degree constant or give a surplus algorithm for all small fixed degrees.

## Code and checks

From this directory run `python -B check-regular.py` on Python 3.7 or later with assertions enabled. The [checker](check-regular.py) uses only the standard library and the local modules. One seeded run on Python 3.7.9 gave

    Hamilton routine: 1096 graphs, 194 cycles returned, 262 endpoint closures checked
    All simple anchor paths verified in 450 cases
    Direct trials: 15 of 15 completed, outer driver checked at n = 1024
    Both algorithms compared on 31 small regular pairs
    Independent paired oracle: 149 hits, 151 misses, 292 unequal witness counts

The first loop tries every labeled input of orders three through five and checks the validity of each returned cycle. Failure is permitted. The rotation test checks the endpoint-neighborhood inclusion on additional inputs. The path test compares every enumerated witness against direct permutations. A separate paired test exhausts endpoint and interior choices for paths with two and three ordinary vertices, including empty intersections. The pipeline uses randomly relabeled regular circulant graphs to exercise the code with one ordinary vertex per path. The driver check permits the identity fallback. These circulant graphs are not uniform regular samples. Counts depending on pseudorandom samples can vary by Python version. In an additional stress test on six deliberately clustered regular graphs with 300 to 600 vertices, a single parameter trial failed on each. To reproduce, take $`n=300,400,500,600`$ and partition by residue modulo $`n/10`$. Join every vertex to all vertices in the neighboring residue classes at cyclic distance one. At orders 500 and 600 also try the variant joining all classes at cyclic distance one or two. For each graph $`G`$ run `trial(G, G, 10, Random(132))` using a fresh Python random generator. Failure is allowed on individual inputs. These tests do not establish an asymptotic probability.

[The reference module](regular.py) takes two lists of neighbor sets indexed from zero. The call `align_regular(g, h)` tries the anchor-cycle trials. The call `align_sparse_regular(g, h)` compares that result with [the general sparse method](match.py). Both return a list giving the image of each vertex of the first input and its total overlap. For the latter method's own tests run `python -B check.py`.

The code interleaves the two path searches and stops on the first common pair of anchor positions. Its Hamilton routine uses all available neighbors at degrees below 32. The theorem's probability bound concerns sufficiently large degrees, where a successful partition gives more than that many neighbors in each required induced graph. The driver always includes the identity, so small orders can skip all parameter trials. The proofs use fresh independent fair bits. The default generator is Python's system random source. The checker passes a seeded generator for repeatability. Worst-case polynomial time refers to the abstract algorithm with the indicated caps. The list of trials and enumeration of paths can be expensive.

## Comparison and review

The arguments use [Moser–Tardos resampling](https://arxiv.org/pdf/0903.0544#page=3), classical [rotation methods](https://arxiv.org/abs/1507.00205), tree extension and the [Kim–Vu sandwich theorem](https://arxiv.org/pdf/2510.20765v2#page=2). Searches through 13 December 2026 for random regular graph alignment, second-order overlap, cycle factors, algorithmic surplus, and degree growth did not locate the stated combination of results. Separate AI reviews supported the slow-degree proof, auxiliary estimates, corrected range argument and template theorem. This is not peer review or a priority claim.
