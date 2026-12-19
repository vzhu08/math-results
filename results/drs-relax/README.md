# Sharp relaxation for Douglas–Rachford splitting

Vincent Zhu (research direction) · 19 December 2026 · Version 1

[PDF](paper.pdf) · [LaTeX source](paper.tex) · [Exact arithmetic](check.py) · [Lean lemma](lean/submission/AstraLive/Solution.lean)

## Result

For convex differentiable $f$ with $L$-Lipschitz gradient and proper closed
convex $g$ on Euclidean space, put $F=f+g$. Use the prox of $f$ first,
then the prox of $g$ at the reflected point, with common parameter
$\gamma>0$. Denote the outputs by $x_i,y_i$ and update the state by
$w_{i+1}=w_i+\lambda(y_i-x_i)$. For every $N\ge1$, every $z\in\mathrm{dom}(g)$,
$\gamma L\le 2\sqrt{2}-1$ and constant $0<\lambda\le(1+\sqrt5)/2$,

$$
F(y_N)-F(z)\le
\frac{\|w_1-z-\gamma\nabla f(z)\|^2}{4\gamma(1+(N-1)\lambda)}.
$$

The constant is attained for each radius and horizon. A two-evaluation
example excludes every larger relaxation. The new part is the upper
bound over the missing constant relaxations, including the golden ratio.
The proof leaves a final block when the one-step energy comparison
becomes too weak. A displacement bound controls arbitrarily long blocks
at small relaxation. For larger relaxations two or three evaluations
suffice, with interpolation weights certified by polynomial signs.

## Prior work and novelty

**Believed novel** · 19 December 2026 · Moderate confidence

[Abbaszadehpeivasti and Zamani, Conjecture 2](https://arxiv.org/pdf/2509.06676v2#page=11)
asked for the bound at a minimizer with both upper parameter endpoints
excluded. [Liu and Hu, Theorem 5 and the question on page 7](https://arxiv.org/pdf/2612.01305v1#page=6)
proved it for schedules in $[15/16,25/16]$. They supplied the energy
comparison, attainment and the example above the golden ratio.
Their Theorem 1 gives the stepsize ceiling for a bound at every horizon.
Their Appendix A also uses a final two-step estimate at unit relaxation.
We believe the sharp bound throughout the remaining constant range,
the small-relaxation displacement estimate and the terminal
interpolation certificates for these ranges are new.
Schedules outside their interval remain a separate question.

[Dated comparison](../../PRIOR-WORK.md#sharp-relaxation-interval)

## Verification

Run `python -B check.py` with SymPy 1.14. The script checks rational
identities and polynomial signs for all four propagation ranges and
three terminal certificates. The displacement argument is written out
in Section 3. A separate AI reviewer supported the entire argument.
The pinned Lean Comparator verified only `Convex19.glue_last_gap`, the
induction for the upper interval assuming the energy and terminal
inequalities. This induction covers $25/16\le\lambda\le(1+\sqrt5)/2$.
The full theorem has no Lean verification. With Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run
`lake env lean lean/submission/AstraLive/Solution.lean` in the project.
The [challenge](lean/challenge/AstraLive/Challenge.lean) contains a statement placeholder.

OpenAI Codex agents scouted the literature, developed and reviewed the
proof, checked the algebra and drafted the paper under Vincent Zhu’s
research direction.
