# Two scalar functional equations of Bar-Natan

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#explicit-solutions-of-bar-natans-scalar-equations)

For the [two scalar equations in Bar-Natan's 2011 note](https://katlas.math.toronto.edu/drorbn/AcademicPensieve/Projects/w-Computations/nb/FiftyDollarsBounty.pdf), the paper gives an explicit family parameterized by a symmetric function $K(x,y)$. The choice $K=0$ gives an elementary solution. [Lean verifies](lean/README.md) that both displayed equations hold on the stated nonsingular domain, including $y=0$ when its other hypotheses hold.

## Analytic classification and the symmetry condition

[Lean verifies](classification/README.md) the classification of globally real analytic solutions of the rescaled equations by arbitrary symmetric globally real analytic $K$. The two scalar equations permit distinct solutions. Adding the proposed shifted symmetry, or requiring oddness beyond the constants, selects the same unique branch. The paper gives a Lambert $W$ formula on the diagonal. A general elementary representation of that branch remains open here. [Prior work](../../PRIOR-WORK.md#analytic-classification-and-the-bar-natan-symmetry)

## Formal series and the two-arrow conditions

[Lean verifies](formal/README.md) the rational formal-series parameterization, the equivalent coordinate conditions and uniqueness under balance. In the restricted two-arrow logarithm the full R4 and twist conditions recover the distinguished branch and give a finite-order cutoff for the determined coefficients. [Bar-Natan's 2012 exact matrix calculation](https://katlas.math.toronto.edu/drorbn/AcademicPensieve/2012-05/beta5.1/index.html) uses different coordinates and additional equations. [Prior work](../../PRIOR-WORK.md#formal-series-and-the-restricted-two-arrow-condition)

## Verification

The [series checks](check.py) reproduce all 132 printed coefficients and check the scalar identities. The [two-arrow checks](arrows.py) test the stated finite-order algebra. Independent AI reviewers examined the written arguments. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the results and formalized the scalar verification and the rational formal-series and global analytic classifications in Lean.
