# Sharp last-iterate bounds for ADMM with two strongly convex blocks

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

For exact first-then-second ADMM with relative strong convexity moduli $c_1,c_2>0$, a saddle point, attained subproblems, $0<t\le c_1$ and $N\ge4$, set $h=c_1c_2/(c_1+c_2)$ and $E=\|\lambda^0-\lambda_*\|^2+t^2\|B(z^0-z_*)\|^2$. The last-iterate dual objective error is at most $E/(4Nt+2h)$ and primal feasibility residual at most $\sqrt E/(Nt+h)$. Separate one-dimensional examples attain the two bounds. The four-step base certificate, reduction from ADMM and sharpness examples are written. The [exact rational certificate checker](certificate.py) accompanies the paper.

[Believed novel](../../PRIOR-WORK.md#admm-two-blocks).

The [Lean package](lean/README.md) checks the conditional energy induction and two terminal estimates. The remaining arguments are written.

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the arguments, prepared the manuscript and formalized the stated scope.
