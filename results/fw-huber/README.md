# Sharp open-loop Frank-Wolfe rates for Huber loss on a nuclear norm ball

[Preprint](huber.pdf) | [LaTeX source](huber.tex) | [Source archive](huber-source.zip)

Assuming a minimizer lies in the relative interior of the face exposed by its gradient, the written theorem gives sharp rates for open-loop step $\ell/(t+\ell)$. The primal order is $t^{-\ell}$ below two, $\log(t)/t^2$ at two and $t^{-2}$ above two. The current gap and running primal-dual bound have order $t^{-\min(\ell,1)}$. The scalar Lean lemma addresses the critical-step obstruction only.

[Believed novel](../../PRIOR-WORK.md#fw-huber).

The [Lean package](lean/README.md) checks the scalar critical-step harmonic obstruction. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
