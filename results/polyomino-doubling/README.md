# Dissecting two copies of a polyomino

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#dissecting-two-copies-of-a-polyomino) · [Verification](#verification)

## Result

Two copies of any nonempty finite edge-connected polyomino of area $A$, including a polyomino with holes, can be cut into at most $A+3\lfloor(3A+13)/16\rfloor$ simple lattice polygons and reassembled into a copy scaled by $\sqrt{2}$ and rotated by 45 degrees. The reassembly uses translations and rotations. For $A\le10$ the paper obtains $A+3$ pieces. This answers the weaker-bound request in [Apple's question](https://math.stackexchange.com/questions/253518). The $A+3$ conjecture remains open for general area.

## Verification

This is a written and computational proof. The [Python checker](check.py) verifies the 286 block inequalities and checks simple piece boundaries and exact assembly for all 6,473 free shapes through area ten. The exact Lean statement passed elaboration. Vincent Zhu directed the research. OpenAI Codex developed and checked the argument and prepared the manuscript. A separate Codex session reviewed the proof and reproduced the finite evidence.
