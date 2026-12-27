# A 3-adic identity for four cubes

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip) · [Prior work](../../PRIOR-WORK.md#a-local-four-cubes-identity)

There are four polynomials of degree 117 over $\mathbb Q_3$ that map $\mathbb Z_3$ into itself and whose cubes sum identically to $X$. The construction uses the iterated integer-valued coordinates discussed by Harry-Jing and signed combinations used by osvo. Different powers of 3 on two pairs of coordinates make it possible to lift a finite seed at fixed degree. [Original MathOverflow question](https://mathoverflow.net/questions/446494) · [Earlier notes](https://lefttosolve.com/p/mo-446494/agent.txt)

The rational-coefficient question in the original problem remains open here. Priority is unresolved.

## Verification

The [integer checker](verify.py) reads the [seed](seed.txt) and verifies the normalized residuals modulo 27 and the 328 unit and 23 divided pivots for the Jacobian. The paper proves that these conditions give a 3-adic lift. A separate AI reviewer recomputed the residuals and the linear condition. Vincent Zhu directed the research. OpenAI Codex developed the argument, certificate and manuscript. Verification is written and computational.
