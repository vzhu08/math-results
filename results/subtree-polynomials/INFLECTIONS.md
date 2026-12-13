# Three inflection points in the node reliability of a tree

**Vincent Zhu** · Research direction · 12 December 2026

[Project overview](README.md) · [Illustrated PDF](inflections.pdf) · [Lean theorems](Crossings/Inflections.lean) · [Exact checks](#reproducing-the-tables) · [Lean replay](VERIFICATION.md#inflection-points)

Each vertex operates independently with probability $p$, and edges are perfectly reliable. Write $R_T(p)$ for the probability that the operating vertices form a nonempty connected induced subgraph. Immediately after Theorem 3.2 of [The shape of node reliability, p. 13](https://arxiv.org/pdf/1703.10573#page=13), Brown and Mol conjectured that $R_T$ has exactly one inflection point in $(0,1)$ for every tree on at least four vertices. Their theorem establishes the lower bound of one.

**Theorem.** Let $T_m$ consist of a vertex $c$ with $m$ leaves and one further branch $c-u-v$, where $m\ge1$. Its node reliability has exactly three interior inflection points for $m\ge30$ and exactly one for $1\le m\le29$. In particular, subdividing one edge of the star $K_{1,31}$ gives a 33-vertex counterexample. The threshold here concerns this family only.

## Counting the successful states

Liu, Kooij and Van Mieghem already gave the reliability polynomial of this family, denoted by $S_N^*$ with $N=m+3$, in [Table I of their accepted manuscript](https://publications.tno.nl/publication/34645039/tzJscIrh/lui-2025-node-reliability.pdf#page=4). We derive it directly to make the inflection argument self-contained.

Put $q=1-p$. If $c$ operates, the only obstruction is that $v$ operates while $u$ fails. The contribution is $p(1-pq)$. If $c$ fails, either a single ordinary leaf operates alone ($mpq^{m+2}$), or all ordinary leaves fail and at least one of $u,v$ operates ($q^{m+1}(1-q^2)$). These cases are disjoint and exhaustive. Thus

$$
R_{T_m}(1-q)=1-2q+2q^2-q^3+q^{m+1}+m q^{m+2}-(m+1)q^{m+3}.
$$

Differentiating twice with respect to $q$ gives the second derivative with respect to $p$ at $1-q$, since the two minus signs cancel. Set

$$
D_m(q)=R_{T_m}''(1-q)=4-6q+(m+1)q^{m-1}\big[m+m(m+2)q-(m+2)(m+3)q^2\big].
$$

The cubic term of the reliability explains the construction. At any fixed $0<p<1$, the other terms and their second derivatives tend to zero as $m$ grows. The limiting curvature $6p-2$ is negative up to $p=1/3$, but at small positive $p$ of order $1/m$ the extra terms can make the curvature positive.

## A self-contained counterexample

For $m=30$ the expression simplifies to

$$
D_{30}(q)=4-6q+31q^{29}(30+960q-1056q^2).
$$

| $p$ | $q$ | Exact bound on $D_{30}(q)$ |
|---|---|---|
| $1/20$ | $19/20$ | $<-79$ |
| $1/10$ | $9/10$ | $>55$ |
| $3/10$ | $7/10$ | $<-1/100$ |
| $1/3$ | $2/3$ | $>1/25$ |

Each comparison follows by multiplying by the positive denominator. In particular, for $q=a/d$ the integer numerator over $d^{31}$ is

$$
(4d-6a)d^{30}+31a^{29}(30d^2+960ad-1056a^2).
$$

Between each consecutive pair of samples the nonzero polynomial $R''$ must change sign at least once, since it is continuous and has only finitely many zeros. Each such change gives a genuine inflection. In ascending powers of $q$, the nonzero coefficients have signs $+,-,+,+,-$. Descartes' rule of signs gives at most three positive roots counted with multiplicity. Hence there are exactly three roots in $(0,1)$, all simple. This proof of the counterexample requires no search or numerical root solver.

## All larger members of the family

For $m\ge30$ the same coefficient signs give the same upper bound. We give four signs in **increasing order of $p$**.

1. At $p=0$, $D_m(1)=-2(m+2)^2<0$.
2. At $p=3/(m+3)$, we have $q=m/(m+3)$, so the bracket in $D_m$ reduces to $m$. Since $(1+3/m)^m<e^3<27$, we have $q^{m-1}>1/27$. Thus $D_m(q)>-2+m(m+1)/27>0$.
3. At $p=3/10$, the bracket is $(21m^2-5m-294)/100$. Hence $D_m(7/10)<-1/5+F_m$, where

$$
F_m=\frac{21}{100}m^2(m+1)(7/10)^{m-1}.
$$

   Direct integer comparison gives $F_{30}=5859(7/10)^{29}<19/100$. For $m\ge30$,

$$
\frac{F_{m+1}}{F_m}=\frac{7}{10}\left(1+\frac1m\right)\left(1+\frac2m\right)\le\frac{7\cdot31\cdot32}{10\cdot30^2}<1.
$$

   Therefore $D_m(7/10)<0$.

4. At $p=1/3$, the linear part vanishes and the bracket is $(2m^2+m-24)/9>0$, so $D_m(2/3)>0$.

These four samples force exactly three simple roots by the preceding argument.

## Sharpness within the family

The following finite integer calculation handles $1\le m\le29$. Set $n=m+1$ and split the failure probability interval at $11/16$. For $(a,b)=(0,11)$ and $(11,16)$ form

$$
H_{a,b}(x)=[16(1+x)]^n D_m\left(\frac{a+bx}{16(1+x)}\right).
$$

The substitution maps $x>0$ bijectively onto $(a/16,b/16)$ and preserves multiplicities. The table gives sign variations in ascending powers, omitting zero coefficients.

| $m$ | $H_{0,11}$ | $H_{11,16}$ | Sign of $D_m(11/16)$ |
|---|---|---|---|
| $1,\dots,3$ | 1 | 0 | negative |
| $4,\dots,29$ | 0 | 1 | positive |

To reproduce the table, write $D_m(q)=\sum_{i=0}^n c_i q^i$, combining terms of equal degree. Start with $H=c_n$ and $B=1$. For $i=n-1,\ldots,0$, first replace $B$ by $16(1+x)B$, then replace $H$ by $(a+bx)H+c_iB$. Count the sign variations of $H$. Its constant term for $(a,b)=(11,16)$ gives the split-point sign. The Lean proof below gives a second way to count these roots.

Since $D_m(0)>0$ and $D_m(1)<0$, there is at least one sign change. The table and Descartes' rule permit only one root. This completes the proof.

## Reproducing the tables

Verification supplement v1 · 13 December 2026

Run these commands from this directory. The [Python checker](check-inflections.py) uses the standard library in Python 3.7 or later. The [arithmetic certificate](InflectionCertificate.lean) uses Lean 4.36.0.

```sh
python3 -B check-inflections.py
lean InflectionCertificate.lean
```

The checker constructs the tree from its parent list. It counts connected sets by their size and their unique vertex closest to the root. At each vertex, each child contributes either the empty set or a connected set containing that child. From these counts the checker expands the reliability polynomial, differentiates twice and compares every coefficient with the formula for $D_m$. It then checks the signs and root bounds using exact arithmetic.

```text
m=1..29: split table and endpoint signs verified
m=30: four strict bounds verified, three roots in (0,1)
```

Lean reports no axiom dependencies for `NodeReliability.fourBounds` and `NodeReliability.uniformBase`. The first checks the four integer comparisons for the witness. The second checks the base case for $F_m$. The [full Lean proof](Crossings/Inflections.lean) independently establishes the result for every $m\ge 1$.

## Prior work

The conjecture also appears in [Lucas Mol's thesis, printed p. 71](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/42938e10-2ef1-4c00-a222-139c7449c91b/content#page=80). [Brown's later construction](https://arxiv.org/pdf/2103.13923#page=5) gives unboundedly many inflections among connected graphs by operations including clique substitution. Those operations can create cycles. The maximum possible number for arbitrary trees is a separate question.

The formula for $S_N^*$ also appears in [Appendix A-F, equation (55), of the earlier preprint](https://arxiv.org/html/2411.07636v1#A1.SS6). The authors [withdrew the preprint during journal revision](https://arxiv.org/abs/2411.07636). The [journal article](https://doi.org/10.1109/TNSM.2025.3607004) retains the formula. We found no analysis of the three inflections in the accepted manuscript.

### Search for earlier resolutions

As of December 12, 2026, we found no earlier resolution of this tree conjecture in the sources checked. This is a bounded search. It cannot establish priority over unpublished, private or unindexed work.

- We checked the original preprint, [Mol's bibliography](https://faculty.tru.ca/lmol/Research.html), the follow-up above, [Yu's thesis, §2.1.1](https://repository.tudelft.nl/file/File_35464569-654a-4b1a-be98-fe8dce043f11#page=18) and citing records from OpenAlex and Semantic Scholar. The statement used here is from the first arXiv version. We could not compare the full [typeset 2018 article](https://doi.org/10.1016/j.dam.2017.11.035) or all paywalled citing papers.
- Search terms included *node reliability*, *residual node connectedness*, *vertex reliability*, *inflection*, *concavity*, *double star*, *subdivided star*, *pendant node*, the authors' names and the arXiv identifier. We searched arXiv, indexed web pages, mathematical forums, GitHub code, commits and issues, and public AI research announcements.
- Two related results are easy to confuse with this question. [Ali Romman's counterexample](https://github.com/aliromman/math/pull/101) addresses the equation $R_G(p)=p$ in Section 4 of the same paper. The [Brown–Mol result in the Solved Conjectures collection](https://itsdavis.com/solved-conjectures/results/brown-mol/sources/) concerns complex roots of the subtree polynomial.

## What Lean verifies

The formal argument begins with an arbitrary finite simple graph. It defines node reliability by summing the weights $p^{|S|}(1-p)^{|V|-|S|}$ over vertex sets $S$ for which the induced graph is connected. Mathlib's connectedness predicate requires a nonempty vertex type. The proof constructs $T_m$, proves it is a tree on $m+3$ vertices and partitions all the vertex sets to establish the displayed formula.

An inflection in the formal statement is an interior zero of the second derivative with strictly opposite signs on two adjoining open intervals. The formalization proves both the exact counts and the negation of the universal uniqueness conjecture. It uses a calculus argument for the upper bounds in place of counting polynomial sign variations.

For $m\ge3$, differentiating $D_m$ twice gives

$$
D_m''(q)=m(m+1)q^{m-3} B_m(q),
$$

$$
B_m(q)=(m-2)(m-1)+(m-1)m(m+2)q-(m+1)(m+2)(m+3)q^2.
$$

For positive $q$, the quotient $B_m(q)/q$ decreases strictly. Thus $D_m''$ can have at most one positive zero. Four distinct positive zeros of $D_m$ would give two distinct positive zeros of $D_m''$ by Rolle's theorem. This proves the upper bound of three. For $m\ge30$ the four signs then force one crossing in each indicated interval, with no additional zeros.

For $3\le m\le29$, the proof exhibits a point $z$ such that $D_m$ is positive on $(0,z]$ and $D_m'(z)>0$.

| Range of $m$ | $z$ |
|---|---|
| 3 to 7 | $2/5$ |
| 8 to 25 | $2/3$ |
| 26 to 29 | $7/10$ |

The first two ranges use positivity of the quadratic bracket in $D_m$ up to $z$. In the last range the same estimate works up to $2/3$. On $[2/3,7/10]$, the tangent at $11/16$ gives a positive lower bound because $D_m''$ is positive there. Lean checks the endpoint and slope inequalities by rational arithmetic.

If two zeros lay to the right of $z$, the mean value theorem would give a negative slope before the first zero and a zero slope between the two. Starting with $D_m'(z)>0$, the slope would have to decrease and then increase. That would require a negative value of $D_m''$ followed by a positive one, which the quadratic factor excludes. The remaining cases $m=1,2$ follow by direct algebra.

Vincent Zhu directed the research. OpenAI Codex contributed to the mathematical investigation, Lean formalization, exact checks and write-up. Sol 6.2 assisted with the literature review, estimates, finite calculations and Lean proof. The literature assessment is separate from the mathematical proof.
