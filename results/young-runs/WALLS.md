# Part I consistency checks

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#restricted-tableau-runs) · [Study index](../../VERIFY.md#december-15-studies)

These tests supplement [Part I](README.md) and the [independent calculation](SHIFTS.md).

Save the two original files [G](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oTableaux3R1.txt)
and [H](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oTableaux3R2.txt)
from [page 6](https://arxiv.org/pdf/2006.10205v2#page=6) as
`kz-g200.txt` and `kz-h200.txt` respectively. The hash checks in
[the script](walls.py) are on the original bytes. Use Python 3.12
and SymPy 1.14 with assertions enabled.

~~~sh
python -B walls.py path/to/directory
~~~

## Interpreting the calculation

For $i\ge j\ge k\ge0$, let $U$ count paths to the indicated prefix
counts and $A_b$ the signed contribution ending with a factor of
type $b$. Write $T$ for subtraction of one occurrence of letter $b$,
with values outside the cone set to zero. Since the last factor
has generating function $r$, the equations are
$$
\begin{array}{rl}
G:& A_b=T^2U+T A_b-T^2 A_b,\\
H:& A_b=T U-T A_b+T^2 A_b.
\end{array}
$$
Use $U=\mathbf1_{\{0\}}+\sum A_b$ in increasing coordinate order.
A straight segment with both endpoints inside stays in the cone.
Only three consecutive layers in the first coordinate are needed.
Both sequences at $(n,n,n)$ agree with the authors' data for all
$1\le n\le200$.

For two scaled arguments $x,s-x$ with product $p$, reduce the numerator
of $r(x)+r(s-x)-e$ modulo $x^2-sx+p$. The sum of the two possible
values of $s$, rescaled to unscaled arguments, gives the formula
for the reflected root. At the critical point we check the explicit
outer root and all denominators. For the conjugate pair we recover
the ratio before (2), then check the lower bound by minimizing two
quadratics. Finally substitute the two roots of $D$ separately in
(3) and clear denominators. Both identities and the partial fraction
expansion returned zero differences.

The tests certify finite computations. They do not prove the infinite
walk analysis in [Part II](RESOLVENT.md). The pole identity is used
there only with the summation and decay hypotheses of Part I.
