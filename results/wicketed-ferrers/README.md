# Four words and a Dyck path for wicketed Ferrers diagrams

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip)

[Four words and a Dyck path for wicketed Ferrers diagrams](paper.tex) answers the mathematical question in [Ayyer, JIS 10 (2007), article 07.10.3, §5 and note 2](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ayyer2/ferrers-jis.pdf#page=9). We use the product in (20), ordered factors, the same orientation and strictly interior holes. Gates, rotated holes and contact at a corner are excluded.

Ayyer counts these diagrams by the sum of the outer and inner half-perimeters. Our map produces four ordinary Ferrers diagrams and a Dyck path. It also reads off the hole half-perimeter and how many southeast unit shifts it permits. Align the two boundaries by diagonal after shifting the inner path. The minimum gap counts the shifts. Cut the gap walk at its record descents and last ascents. Encode the excursions between these cuts as Dyck words in the gaps between unmatched parentheses. Theorem 1 gives the inverse and all three gradings. Corollary 3 gives the joint series, followed by a formula for the shift tail.

## Evidence and reproduction

The written proof was checked by two independent AI reviewers. Run [check.py](check.py) with [bijection.py](bijection.py) in the same directory to reproduce the 75,271 round trips on each side through total half-perimeter 16 and verify all three statistics. An exact Lean statement was typechecked. The bijection remains a written result.

## Attribution and prior work

Arvind Ayyer gave the half-perimeter series in (20) and asked for a combinatorial derivation. His Appendix A and thesis discuss a boundary-path approach. This result gives an explicit inverse and refinements by the hole half-perimeter and the number of legal southeast shifts. [OEIS A133106](https://oeis.org/A133106) records the interior-hole sequence. The original paper's A133107 pointer is transposed with the gate sequence. [Dated comparison](../../PRIOR-WORK.md#wicketed-ferrers-bijection).

Vincent Zhu directed the research. OpenAI Codex developed, computed and wrote the argument. Separate Codex reviewers checked the geometry, inversion and series.
