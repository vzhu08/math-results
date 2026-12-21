# Minimum Laplacian entropy of connected graphs and a sharp stability bound for paths

**Vincent Zhu** · Research direction · 20 December 2026 · Version 1

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Degree certificate](degrees.py) · [Tree checks](check.py) · [Lean lemmas](AstraLive/Solution.lean) · [Prior work](../../PRIOR-WORK.md#laplacian-entropy-of-connected-graphs-and-trees)

## The star minimizes entropy

Take a connected simple undirected graph $G$ on $n\ge2$ vertices with
$m$ edges. Divide its combinatorial Laplacian $L=D-A$ by $2m$. The
eigenvalues of this matrix are nonnegative and sum to one. Write $S(G)$
for their Shannon entropy in bits, equivalently the von Neumann entropy
of $L/(2m)$, and $H_\alpha(G)$ for their Rényi entropy of order $\alpha$.
Set $H_1=S$.

[Theorem 1](paper.pdf#page=1) proves that the star uniquely minimizes
$H_\alpha$ up to isomorphism for every real $\alpha\ge1$. In particular,

$$
S(G)\ge \log_2(2n-2)-\frac{n}{2n-2}\log_2 n.
$$

This resolves the remaining range $1\le\alpha<2$ in
[Dairyko et al., Conjectures 1.2 and 3.3](https://arxiv.org/abs/1609.00420).
The graph may have any number of cycles. Adding an edge can lower entropy,
so the tree case alone does not give the result. The proof eliminates
vertices in decreasing order of degree. A bound on each determinant
ratio turns the spectral comparison into an inequality involving only
the degrees at the ends of each edge.

## The cost of an extra leaf

Let $T$ be a tree on $n\ge4$ vertices with $\ell$ leaves. Let $P$ be
the path on $n$ vertices and form $B$ by joining three paths of lengths
$1,1,n-3$ at a common endpoint. [Theorem 2](paper.pdf#page=1) gives

$$
S(P)-S(T)\ge(\ell-2)\bigl(S(P)-S(B)\bigr).
$$

Only $P$ and $B$ give equality. Since $B$ has three leaves, no larger
coefficient of $\ell-2$ works. For example, every four-leaf tree loses
strictly more than twice the entropy lost by $B$.

The proof merges two pendant paths at a time. Each merge removes one
leaf and multiplies $Z_T(x)=\det(I+xL_T)$ by at least $Z_P(x)/Z_B(x)$
for every $x>0$. Taking logarithms and integrating gives the entropy
bound. The same deficit inequality holds with $S$ replaced by
$\operatorname{tr}(L^\alpha)$ for $0<\alpha<1$ and by
$-\operatorname{tr}(L^\alpha)$ for $1<\alpha<2$. These last two
statements concern power sums. The logarithm in Rényi entropy would
require a separate argument.

## Verification

Run the following in this directory with Python 3.7 or later, without
optimization, and with the pinned Lean toolchain.

```console
python -B degrees.py
python -B check.py
lake build Check
```

The [integer certificate](degrees.py) is part of the proof of
[Lemma 4](paper.pdf#page=3). After the analytic reductions it examines
71,369 parameter pairs, retains 388 triples and checks 23,430 degree
lists. The smallest certified lower bound in the final test is
$47{,}276{,}597/10^9$. [Appendix A](paper.pdf#page=6) gives the
enumeration and rational bounds on logarithms.

The separate [tree checker](check.py) makes 9,140 exact determinant
comparisons on all 2,285 unlabelled trees of orders 4 through 13 at
$x=1/10,1,7/3,10$. These are finite tests of the inequalities and
equality cases.

The pinned Lake Comparator verified [two algebraic lemmas](AstraLive/Solution.lean)
with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The [standalone build](Check.lean) reports only `propext`,
`Classical.choice` and `Quot.sound`.

- `AstraLive.degree_slack` derives (8) from the scalar bounds on the
  degree sum of squares and the edge product sum.
- `AstraLive.leaf_gain` compares two values of the rational expression
  in (12), after cancelling the common positive factor, under the
  stated order and sum conditions.

The graph arguments, the finite certificate, the integral comparisons
and the equality cases remain outside Lean. Independent AI reviews
supported the written arguments and reproduced the certificate.
The paper has not been peer reviewed.

## Earlier work

We believe the unrestricted star minimum for $1\le\alpha<2$ and the
sharp deficit per additional leaf are new, with moderate confidence.
The [dated comparison](../../PRIOR-WORK.md#laplacian-entropy-of-connected-graphs-and-trees)
credits earlier entropy bounds and the known path maximum.

Vincent Zhu directed the research. OpenAI Codex agents developed the
proofs, wrote the paper and verification programs, and reviewed the work.
