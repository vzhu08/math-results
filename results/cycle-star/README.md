# Four-cycle versus star at three above an odd square

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Partial Lean.** Lean checks the construction and local lemma. The spectral argument and the infinite family are on paper.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [Finite checks](check.py)

Write $f(n)=R(C_4,K_{1,n})$, with $n$ leaves. This is an exact family in [Erdős problem 552(i)](https://www.erdosproblems.com/552). The unbounded-deficit question in part (ii) remains open.

**Theorem.** Suppose $q=2^k\ge512$ and for some integer $j$,

$$
2j+\tfrac12\le \sqrt q <2j+1.
$$

Then

$$
f((q-1)^2+3)=q^2-q+4.
$$

Infinitely many $q$ satisfy the hypotheses. The first two give $f(261124)=261636$ and $f(67092484)=67100676$. An interval test below allows further $q$.

## The construction

In characteristic two, take the points $(x,y)$ of $\mathbb F_q^\times\times\mathbb F_q$. Join two points when $xx'=y+y'$. The graph has no loops and is regular of degree $q-1$, since each nonzero $x'$ gives exactly one $y'$. Two distinct points in the same row (same $x$) have no common neighbor. Two in different rows have at most one, by subtraction. Add $r\le q-1$ independent vertices, each joined to a different whole row. There is still no four-cycle. A cycle using just one new vertex would give a pair in its row with a common old neighbor. Two new vertices have disjoint neighborhoods.

For $n=(q-1)^2+r$, the graph has $q(q-1)+r=n+q-1$ vertices and minimum degree at least $q-1$. Its complement has maximum degree at most $n-1$, giving $f(n)\ge n+q$. Only the upper bound needs work.

## A local restriction on edges outside triangles

Set $d=m+1$, $n=m^2+r$, $N=n+d=d(d-1)+1+r$. Assume $m>r$ and $f(n)>N$. There is a four-cycle-free graph on $N$ vertices with minimum degree at least $d$. The sum of $\deg(u)-1$ over neighbors $u$ of any vertex counts distinct other vertices, so is at most $N-1$. As $(d+1)(d-1)>N-1$, the graph is $d$-regular.

Write $A$ for its adjacency matrix and $E$ for the graph joining distinct vertices with no common neighbor. Use $A(x),E(x)$ for neighbor sets. Then

$$
A^2=m I+\mathbf J-E,\qquad E\mathbf 1=r\mathbf 1,\qquad AE=EA,
$$

where $\mathbf J$ is all ones. Write $H(x)=A(x)\cap E(x)$ and $s_x=|H(x)|$. The other neighbors of $x$ pair off in triangles, so $s_x\equiv d\bmod 2$.

**Lemma.** If $xy$ lies in a triangle, then $s_x+s_y\le r$.

For every $z\in H(y)$, $(AE)_{xz}\ge1$ via $y$. By commutation choose $u\in E(x)\cap A(z)$. Since $y\notin E(x)$ we have $u\ne y$. Also $z\ne x$, and $x,z$ already have common neighbor $y$, so $u\notin A(x)$. Distinct $z$ give distinct $u$, since otherwise they have common neighbors $u$ and $y$. This injects $H(y)$ into $E(x)\setminus H(x)$, proving the lemma.

We use two cases.

| $r$ | $d$ | possible $s_x$ | $s_0$ | $h$ |
|---|---|---|---|---|
| 3 | even | 0 or 2 | 0 | 2 |
| 5 | odd | 1 or 3 | 1 | 3 |

In the second case $s_x=5$ is impossible since $d>5$, so $x$ belongs to a triangle and the other endpoint contributes at least one. In either case the $b$ vertices with $s_x=h$ induce a graph of maximum degree at most $h$. Indeed, $2h>r$ excludes triangle edges between them.

## Spectral interval

Let $L=\sqrt{m+r}$. On $\mathbf1^\perp$ every eigenvalue $\lambda$ of $A$ has $\lambda^2=m-\theta$ with $\theta$ the corresponding eigenvalue of $E$, so $0<m-r\le\lambda^2\le L^2$. Decomposing the indicator of those $b$ vertices into its constant and orthogonal parts gives

$$
db^2/N-L(b-b^2/N)\le h b,
\qquad b\le B=N\frac{L+h}{d+L}.
$$

The integer $P=-\sum_{\mathbf1^\perp}\operatorname{sgn}(\lambda)$, counted with multiplicities, is **odd** since $N$ is even. To bound it, use $c_i=4^{-i}\binom{2i}{i}$, the coefficients of $(1-x)^{-1/2}$. The trace of $A(mI-E)^{-1/2}$ is $d/\sqrt{m-r}-P$. Expanding the matrix function by its absolutely convergent series and using $\operatorname{tr} A=0$ yields the exact identity

$$
P=\frac d{\sqrt{m-r}}-\sum_{i\ge1}\frac{c_i\operatorname{tr}(AE^i)}{m^{i+1/2}}.
$$

Here $\operatorname{tr}(AE)=s_0N+2b$. For $i\ge2$, $0\le\operatorname{tr}(AE^i)\le N r^i$, since each column of $E^i$ is nonnegative with sum $r^i$. Since $c_1=1/2$ and $c_i\le 3/8$ from $i=2$ onwards, we conclude

$$
U-\frac{B}{m^{3/2}}-\frac{3Nr^2}{8m^{5/2}(1-r/m)}
\le P \le U,\qquad
U=\frac{d}{\sqrt{m-r}}-\frac{s_0N}{2m^{3/2}}.
\tag{1}
$$

Whenever this closed interval misses every odd integer we have $f(m^2+r)\le m^2+r+d$.

## The infinite family

Take $r=3$, $d=q$, $m=q-1\ge511$. Then $U>\sqrt q$ and

$$
U^2=q+4+\frac{16}{q-4}<q+9.
$$

We have $N/d=m+4/d\le m+1$, $L+2\le\sqrt m+3$, hence $B/m^{3/2}\le1+4/\sqrt m$. The last term in (1) is at most $4/\sqrt m$ since $27(m^2+m+4)\le32m(m-3)$. Thus $P>\sqrt q-1-8/\sqrt m>2j-1$ under the stated hypothesis. The next odd square $(2j+1)^2$ is larger than $q$ and is $1$ modulo $8$. It cannot equal $q+1$, since $2j$ and $2j+2$ would be powers of two differing by two, forcing $q=8$. Thus $(2j+1)^2\ge q+9>U^2$. This leaves no possible odd $P$.

For $q=2^{2a+1}$ the fractional part of $\sqrt q/2$ is that of $2^{a-1}\sqrt 2$. The nonterminating binary expansion of the irrational number $\sqrt 2$ has infinitely many occurrences of 01, since otherwise its digits would eventually be constant. Each such shift gives fractional part in $[1/4,1/2)$ and hence the required range.

**Other upper bounds.** For $r=3$ and $m$ odd, the interval in (1) has endpoints $\sqrt m-1+O(m^{-1/2})$ and $\sqrt m+O(m^{-1/2})$. For $r=5$ and $m$ even replace $\sqrt m$ by $\sqrt m/2$ in both. In each case the test certifies the one-step improvement to Parsons' general bound for a set of relative density $1/2$ in the indicated parity class. Indeed, for $a=1$ or $1/2$, each period $2j\le a\sqrt m<2j+2$ splits at $2j+1$ into two ranges whose lengths differ by $O(1)$ in the $m$ coordinate. The endpoint errors affect $O(1)$ integers per period and the last period up to $X$ has length $O(\sqrt X)$.

## Scope and prior work

* See the [survey, Theorems 2.1–2.6](https://ccj.pku.edu.cn/Article/DownLoad?id=679227200979013&type=ArticleFile) on Parsons and Zhang et al. The row construction is a standard finite-field method and we make no priority claim for the lower bound.
* [Luis Boza, v2](https://arxiv.org/pdf/2409.12770v2) treats $m^2+3$ with $m\equiv2\bmod6$ by triangle counting. [Reid Kawane, December 7](https://zenodo.org/records/24952193) reports a spectral integrality method and density one for **even** $m$ at offset 3. The argument here uses the same broad method. The local restriction above handles variation in the number of incident edges outside triangles for **odd** $m$ at offset 3 and even $m$ at offset 5.
* Related work indexed by [aiXiv](https://aixiv.online/problems/erdos-552) includes the [offset 2 bound](https://aixiv.online/abs/2612.01411). The [Davis repository](https://github.com/1337isnot1337/solved-conjectures) and the public sources checked did not reveal this exact family. The search is incomplete.

## Checks

Run `python3 check.py` with Python 3.8+ to enclose (1) with rational arithmetic. The first 100 exponents are checked. No floating point decisions are used. In the pinned Lean project run `lake build Star`. The file [Construction.lean](Star/Construction.lean) verifies the graph properties over any given finite field of characteristic two and injection of rows. [Local.lean](Star/Local.lean) proves the local lemma assuming symmetry, unique common neighbors and the commutation count. The spectral, arithmetic and infinitude arguments are on paper.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
