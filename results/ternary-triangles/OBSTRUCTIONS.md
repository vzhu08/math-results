# Two limitations on ternary constructions

Vincent Zhu · Research direction

Mathematical development and exact checks with OpenAI GPT-6.3 Astra · 14 December 2026

Version 1 · [Project](README.md) · [Comparison](../../PRIOR-WORK.md#ternary-construction-tests)

For [Csajbók, Mukkamala and Nagy v1, §6](https://arxiv.org/pdf/2610.32789v1#page=18)
we tried two constructions aimed at positive density. The coordinate
sum modulo three excludes a triangle with one all-distinct coordinate
and three exceptional leaves, as in the source. Indeed one of the
three distinct central symbols already gives the required sum on the
common background, and that word still needs a nonzero leaf change.
The only other type changes three coordinates in all three words.
In the sum fiber their direction has three equal nonzero entries.

Further fixing all symbol counts modulo four forces such a triple
to cyclically rotate three distinct symbols. Otherwise the counts
would change by a nonzero amount of magnitude at most three. Thus
it is reasonable to try the following on each composition layer.

## Even intersection

Impose over the binary field that the indicator of the set has
sum zero on every triple obtained by a cyclic rotation of three
distinct symbols. Such a set would indeed avoid the forbidden triples.
If the solution space were nonzero, a uniform solution would include
each word of this layer with probability one half by transitivity.

The space is zero already for six coordinates with counts $(1,2,3)$.
Use [the checker](check_obstructions.py). Its columns are the 60
words of this layer. A row is the sum of the three unit vectors
for a rotation orbit. The binary elimination gives rank 60.
The bitsets denote the positions of the first two symbols.
Taking the smallest of the three positions to have the first symbol
selects each row once. Consequently on any layer containing these
three counts or larger in some order the space is zero. For each
word choose six such coordinates and freeze the others. The same
rank test forces that word's value to vanish.

## Binary Lagrangian complements

The vector-space construction for [daisies](https://arxiv.org/abs/2401.16289)
motivated a different test. Use three possible lines at each
coordinate of a direct sum of binary symplectic planes. Select a
word if the product of its lines is transverse to a given Lagrangian.
Transversality alone does not forbid a three-coordinate line.
In the three varying coordinates let the three successive words
select respectively the horizontal, vertical and diagonal product
spaces. This can be arranged by labeling the lines separately at
each site, including for a cyclic rotation of three distinct symbols.
Take as the Lagrangian the graph of the binary symmetric matrix

$$
M=\begin{pmatrix}1&1&0\\1&0&1\\0&1&0\end{pmatrix}.
$$

It misses all three spaces except at zero since both $M$ and $I+M$
are invertible. This is an obstruction to automatic exclusion, not
to every choice of extra restrictions or Lagrangian.

## Reproduction

Run `python3 -B check_obstructions.py` here with Python 3.10 or newer
and assertions enabled. Expect 60 columns, rank 60, and confirmation
that both binary matrices are invertible. It also tests all
seven nonzero binary input vectors for the displayed matrix.
Only the two particular strategies above have been excluded.
For the upper bound, inspect parity or matching constraints in
small sections when almost all available distance-three edges
are used. In particular a pair of two-coordinate changes with
different signs at their shared coordinate can severely restrict
the next change.
