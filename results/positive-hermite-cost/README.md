# Sharp exponential costs for positive Hermite interpolation

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Source ZIP](paper-source.zip)

How does the worst cost of positive Fourier-jet interpolation grow as the smallest nonzero frequency tends to zero? Theorem 1 gives the exact limit of $\delta\log K_{j,k}(\delta)$ for fixed derivative order $j$ and sufficiently large fixed $k$, with output weight $e^{B|x|}$ and the frequency-density and support hypotheses stated in the paper. The closed support must contain an interval of every length $L\ge1$ with center within $CL$ of the origin. Each label has its own nonzero-frequency jets, and changes at frequency zero must be common across labels.

The limit is $B R_M(C)$, where $M=\lfloor D\log(2)/2\rfloor$ for the unit-interval multiplicity bound $D\log(2+|u|)$. The radius $R_M(C)$ is an attained maximum over signs of exponential polynomials of total multiplicity at most $M$. Theorem 2 gives the explicit jump law for $M=1$, the one-frequency extremum for $M\ge2$ and $C\ge3/2$, and strictly larger mixed-frequency examples at $C=5/2$. A closed formula for general $M\ge2$, subexponential factors and estimates at the critical radius remain open.

## Evidence and prior work

Both theorems have written proofs reviewed in separate AI sessions. [OpenAI, Remark 6.12](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf#page=28) asks for the optimal exponent. [Chen, §5](https://doi.org/10.5281/zenodo.25683929) treats the line and half-lines and leaves the general support problem open. See the [dated comparison](../../PRIOR-WORK.md#sharp-positive-hermite-interpolation-costs).

Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the argument.
