# Variable absorption and pointwise positivity on an interval

[Preprint](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#variable-absorption) · [Exact checks](check.py)

Vincent Zhu directed the research. OpenAI Codex agents developed the argument, performed exact arithmetic and reviewed the proof.

## Counterexample

The [2011 habilitation thesis of Tomáš Vejchodský](https://users.math.cas.cz/~vejchod/habil_vejch_lowq.pdf#page=86) allows the reaction to vary between elements. Conjecture 5.8 on printed page 80 proposes a separate bound on each element. The example also contradicts Theorem 5.7 in that formulation. The paper checks its extra hypothesis (5.23) analytically.

On [0,3] use homogeneous Dirichlet data and a cubic on [0,1] with zero reaction. Use 200 equal linear elements on [1,3] with reaction 100. All the local tests pass. A unit trace at the junction costs at least 10 units of exterior energy. Replacing the exterior by a single linear element with the cubic’s zero reaction would charge only 1/2. With the indicator of [0.899,0.901] as load, the discrete solution at 0.001 is below −10⁻⁸. Refining the exterior defeats every positive constant in the same local product test.

## Sharp replacement

Let H denote the longest element and L the interval length. For H ≤ L/3 the optimal universal upper bound on the essential supremum of the nonnegative reaction times H² lies between 3.12711916 and 3.12711918. The paper gives the defining sextic and includes equality. This covers exact continuous Galerkin elements of arbitrary positive local degrees, bounded measurable absorption and every combination of Dirichlet and outward Neumann data. In the pure Neumann case the reaction must have positive integral. Three equal elements of degrees 3, 1 and 1 fail immediately above the bound.

## Comparison and checks

The [2010 journal conjecture](https://doi.org/10.1016/j.apnum.2009.10.009) has constant reaction and two homogeneous Dirichlet conditions. The example does not contradict it. Our [earlier threshold](https://github.com/vzhu08/math-results/tree/1b5b63bc5371223183c99817c2a2dd648bfdb462/results/sharp-reaction) of about 3.08882 is sharp for H ≤ L/2. The tighter length restriction here makes two exterior elements relevant. A two-step energy estimate gives a larger threshold. Parameter comparison then covers variable absorption. We believe the counterexample and the sharp one-third result are new as of December 19, 2026, subject to the limits of the literature search.

Run `python3 check.py` under Python 3.8 or newer with assertions enabled. It uses rational arithmetic for the 200-cell elimination and exact load, the auxiliary negative witness, 388 accepted squares, 144 cubic coefficient signs, the discriminant identity, root bracket and high-degree margins. The proof uses the Poisson and row estimates from Section 4 of the linked earlier paper. The result has no Lean certification or peer review.
