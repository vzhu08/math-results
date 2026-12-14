# A three-replica induction that does not close

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

See the [prior-work comparison](../../PRIOR-WORK.md#three-replica-obstruction). We reserve priority.

For three events the conjecture in
[Lieb–Sahi](https://arxiv.org/pdf/2107.09838v2) is equivalent
to nonnegativity of
$$
 \mathcal H(f,g,h)=
 \mathbb E[2 f_X g_X h_X+ f_X g_Y h_Z
 - f_Xg_X h_Y-f_Xh_X g_Y-g_Xh_X f_Y]
$$
for increasing indicators and three independent copies $X,Y,Z$.
Here $f_X=f(X)$, and similarly for the other terms.

An attractive stronger assertion is to condition on the total
in each column of three product samples. The rows remain
exchangeable. A pair comparison available in this setting is
$$
 \mathbb E[(f_X-f_Y)(g_X-g_Y)\mid Z]\ge0 .
$$
Given $Z$, the free bits in $X$ are independent fair bits with
complementary entries in $Y$, so this follows by Harris.
Both the triple assertion, if true, and the pair comparison
would persist under applying the same increasing map to the rows.

**Obstruction.** Exchangeability, the triple inequality for
every increasing test triple, and the conditional pair comparison
for every increasing pair are insufficient to propagate the triple
inequality through a fresh column. This concerns that induction
alone. It gives no counterexample to either the original conjecture
or its conditional strengthening on product samples.

## Exact test

Use the poset of triples of ternary digits, numbered in base
three from $000$ to $222$. Take one of the following row triples
with the indicated integer weight, divided by 59.

| Rows | Weight | Rows | Weight | Rows | Weight |
|---|---:|---|---:|---|---:|
| 0, 0, 26 | 1 | 0, 4, 26 | 6 | 0, 5, 21 | 3 |
| 0, 8, 23 | 12 | 1, 1, 26 | 4 | 1, 2, 25 | 8 |
| 1, 4, 20 | 16 | 2, 12, 12 | 3 | 4, 20, 24 | 6 |

Permute the digits simultaneously in all rows, and permute
the rows, independently and uniformly. The [integer check](check_profiles.py)
lists all 980 up-sets. They have 528 distinct restrictions to
the 23 states of positive marginal mass. For each fixed third
state, multiply the matrix of test values on both sides of the
Laplacian of the remaining pair weights to check the conditional
comparison. For the triple test, contract its symmetric tensor
with the test vectors in all 24,672,560 unordered triples with
repetition. Both minima are zero. All calculations use signed
64-bit integers. The triple tensor has absolute sum at most
$6\cdot59\cdot36$, and the tests are zero-one.

Now append an independent column containing exactly one 1 in
a uniformly chosen row. In each row, for each of the three digits,
test whether that digit plus the appended bit is at least two.
These are three increasing indicators on the enlarged poset.
The same calculation gives
$\mathcal H=-132/(3\cdot59\cdot36)=-11/531$.
Thus additional information about the joint law would be essential.

The script uses Python 3.12 and NumPy 2.1.3. Run
`python3 check_profiles.py`.
