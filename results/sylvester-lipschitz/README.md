# Counting the Sylvester–Lipschitz numbers

**Vincent Zhu** · Research direction · Version 1 · 25 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#counting-the-sylvesterlipschitz-numbers) · [Verification](#verification)

## Result

[Timothy Chow](https://mathoverflow.net/questions/456764) asks for a combinatorial interpretation of the Sylvester–Lipschitz numbers beyond the tangent-number case. The paper gives a count of the absolute value for every integer $a$ and $k\ge1$, with the exact sign supplied separately. An unordered increasing tree with $j$ binary vertices specifies $j+1$ transitions of one type followed by $k-1-j$ transitions of the other in a closed walk on a folded path. For even $|a|$ a second disjoint family uses full trees and words. The construction includes the zero cases and the sign change for negative $a$.

## Verification

This is a written proof. The [Python checker](check.py) reproduces 732 signed values, 9,679 parent-array trees, 31 matrix identities and 180 explicit walk totals. The exact Lean statement passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed, tested and wrote the argument. A separate Codex session reviewed the mathematical proof.
