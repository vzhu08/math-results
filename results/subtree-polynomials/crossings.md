# Prescribing node-reliability crossings with bounded-degree trees

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

## Result

For any integer polynomial $f$ of degree $d$ there are two trees $T,U$ on the same $N\ge d+4$ vertices, each of maximum degree at most four, whose node reliabilities satisfy

$$
\operatorname{NRel}(T,p)-\operatorname{NRel}(U,p)=p^3(1-p)^{N-3-d} f(p).
$$

One can also mark a vertex in each tree so that the two rooted subtree polynomials agree. For $f=0$ take the same tree twice and set $d=0$.

In particular, any finite list of rationals in $(0,1)$ is the exact list of interior intersections, counted with multiplicity. Use $f(p)=\prod_i(b_i p-a_i)$ for prescribed values $a_i/b_i$ with $b_i>0$. The ordering reverses precisely at odd multiplicities. Taking $p_i=i/(k+1)$ for $1\le i\le k$ gives exactly $k$ crossings for any $k\ge0$.

The existence question for equal numbers of vertices and edges appears in [Yu (2022), Chapter 3, p. 21](https://repository.tudelft.nl/file/File_35464569-654a-4b1a-be98-fe8dce043f11#page=31). The [prior-work note](prior-work.md) discusses an issue with the proposed iteration there.

## The combinatorial statement

Let $C_G(x)$ count nonempty connected induced vertex sets by cardinality. A tree's polynomial $C_T$ counts its ordinary subtrees. We claim

$$
\{C_T-C_U : T,U\text{ trees of the same order and maximum degree at most four}\}
=x^3\mathbb Z[x].
$$

Necessity follows immediately. The constant coefficient is zero, the linear coefficient is the order and the quadratic coefficient is the number of edges, which is one less than the order. We prove sufficiency constructively.

### A warm-up for general connected graphs

Let $P_k$ be the path on $k$ vertices. The coefficient of $x^j$ in $C_{P_k}$ is $k+1-j$ for $1\le j\le k$. Hence, for $k\ge3$,

$$
 C_{P_k\sqcup P_{k-2}}-C_{P_{k-1}\sqcup P_{k-1}}=x^k.
$$

Each side has $2k-2$ vertices and $2k-4$ edges. Disjoint unions add these differences and swapping the sides negates them. A new universal vertex connects each side and adds the same $x(1+x)^m$ when both forests have order $m$. This proves the analogous statement for connected graphs with equal order and size.

These graphs are outerplanar. Draw the forest in path order along a polygon and put the new vertex at the remaining corner. When every $k\ge4$, each pair of forests also has matching degree sequences, since no component is a singleton. Multiplying the desired difference by $x$ ensures this condition without changing its positive zeros. For trees we need a different way to cancel the extra terms.

### Adding differences inside trees

Write $[S_1,\ldots,S_r]$ for a root joined to the roots of the indicated child trees. Use $R_T$ for the generating polynomial of connected sets containing the root, and put $F_T=1+R_T$. Then

$$
 R_{[S_1,\ldots,S_r]}=x\prod_j F_{S_j},\qquad
 C_{[S_1,\ldots,S_r]}=R_{[S_1,\ldots,S_r]}+\sum_j C_{S_j}.
$$

A pair $(T,U)$ will have equal orders, identical $R$, at most three children at each vertex and difference $C_T-C_U$. Two such pairs can be added by taking $[T_1,T_2]$ and $[U_1,U_2]$. The new root contributions agree. Swapping a pair negates the difference. The child bound implies maximum degree at most four even after another root is added.

### Two families of matched branches

Put $g_s=1+x+\cdots+x^s=F_{P_s}$ for an end-rooted path. $P_0$ means an omitted branch, so $g_0=1$ and $C_{P_0}=0$. For $j\in\{0,1\}$ and $i\ge0$ let

$$
D=P_j,\quad A=P_{j+1},\quad M=P_{j+2},\quad B=P_i,
$$

and define

$$
 L_{j,i}=[A,[A,[M,D,B]]],\qquad
 H_{j,i}=[M,[D,[A,A,B]]].
$$

Both have $7+4j+i$ vertices. The case $j=i=0$ is [Bartha's seven-vertex pair](https://acta.bibl.u-szeged.hu/64711/1/cybernetica_024_numb_002_249-262.pdf#page=10). Write $r=g_j$, $a=g_{j+1}=1+xr$, $m=g_{j+2}=1+xa$ and $b=g_i$. The two root polynomials are

$$
 xa(1+xa(1+xmrb))=xam+x^3a^2mrb,
$$

$$
 xm(1+xr(1+xa^2b))=xma+x^3mra^2b.
$$

To compute the global difference, all the path branches cancel in pairs. The top roots cancel by the preceding identity. The two remaining root contributions on the left total $xmrb+xa(1+xmrb)$, and those on the right total $xa^2b+xr(1+xa^2b)$. Subtracting gives

$$
 \Delta_{j,i}= C_{L_{j,i}}-C_{H_{j,i}}
             = m-a+xb E_j,\qquad E_j=m^2r-a^3 .
$$

In particular $\Delta_{j,i+1}-\Delta_{j,i}=x^{i+2}E_j$. The key identity is

$$
 E_1-(1+x+x^2+x^3)E_0=x.
$$

For direct verification $E_0=-x+x^3+x^4$ and $E_1=-x^2+x^4+2x^5+2x^6+x^7$. Multiply the identity by $x^{i+2}$. The right side becomes $x^{i+3}$ and the left is the first difference for $j=1$ at index $i$ minus four first differences for $j=0$ at indices $i,i+1,i+2,i+3$. The addition and negation rules realize this monomial with actual trees. Summing signed copies proves sufficiency for every polynomial in $x^3\mathbb Z[x]$.

### From counts to reliability

When each vertex operates independently with probability $p$, success means that the operating set is nonempty and induces a connected graph. Grouping probabilities by the operating set gives, for $0<p<1$,

$$
 \operatorname{NRel}(G,p)=(1-p)^N C_G\!\left(\frac{p}{1-p}\right).
$$

Given $f(p)=\sum_{i=0}^d c_i p^i$, realize $x^3 Q(x)$ for

$$
 Q(x)=\sum_{i=0}^d c_i x^i(1+x)^{d-i}.
$$

If necessary, append identical branches under a new root on both sides to ensure $N\ge d+4$. Substitution yields the formula in the opening paragraph. The identity on the open interval is a polynomial identity, so it also holds at both endpoints.

### Which finite lists of real numbers can occur?

Exactly the lists of real algebraic numbers in $(0,1)$ having constant multiplicity on the real conjugates in this interval of each entry. Indeed a nonzero difference of reliabilities belongs to $\mathbb Z[p]$, so all roots of each irreducible factor over $\mathbb Q$ have the same multiplicity. Conversely choose one primitive integer minimal polynomial per conjugacy class, raise it to the prescribed multiplicity and take their product for $f$. Factors at the endpoints introduce no additional interior roots. This classification is a mathematical corollary of the formalized realization theorem.

### An example with three crossings

At $p=1/3,1/2,2/3$ take $f(p)=(3p-1)(2p-1)(3p-2)$. Then $Q(x)=2x^3-7x^2+7x-2$. The binary addition recipe in [verify.py](verify.py) gives two trees on 2,159 vertices and verifies every coefficient of the difference. The path-and-cone recipe uses only 127 vertices for the same $Q$. Neither count is asserted to be minimal.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
