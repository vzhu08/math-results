# What all the local subtree counts miss

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

## Two questions

For a finite tree $T$ put

$$
U_T(x)=\sum_{S}x^{|S|},\qquad R_{T,v}(x)=\sum_{S\ni v}x^{|S|},
$$

where both sums run over nonempty connected vertex sets. Every subtree of a tree is induced. The coefficient lists of $U_T$ and $R_{T,v}$ are respectively the STF and RSTF vectors of Bartha and Burcsi. We weight by number of vertices, so our local polynomial includes one more factor of $x$ than the version with constant term one.

1. [Bartha and Burcsi (2014), §6, p. 442, fourth question](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/03-bartha-burcsi-final.pdf#page=8) ask whether $U_T$ together with the multiset of the $R_{T,v}$ determines the unlabelled tree. **No.** There are two nonisomorphic trees of maximum degree three with the same data at every order $n\ge30$.
2. [Bartha (2019), p. 261](https://acta.bibl.u-szeged.hu/64711/1/cybernetica_024_numb_002_249-262.pdf#page=13) conjectures that the number of distinct root vectors on rooted unlabelled trees of order $n$, divided by the number of those trees, tends to zero. **The decay is exponential.** We prove the same statement for the entire data set in question 1 on unrooted trees.

The local data alone determine the global counts because $\sum_{v\in T}R_{T,v}=xU'_T$ and $U_T(0)=0$. A vertex bijection preserving the local polynomials suffices.

## The seven-vertex building blocks

Write $[T_1,\ldots,T_s]$ for a new root joined by one edge to the root of each disjoint child tree. Let $P_i$ be a path on $i$ vertices rooted at an endpoint. Put $R_T=R_{T,\mathrm{root}}$. Independent branch choices give

$$
R_{[T_1,\ldots,T_s]}=x\prod_i(1+R_{T_i}).
$$

Our starting pair appears in [Bartha, Figure 3 and the accompanying calculation](https://acta.bibl.u-szeged.hu/64711/1/cybernetica_024_numb_002_249-262.pdf#page=10). In this notation it is

$$
A=[P_1,[P_1,P_3]],\qquad B=[P_2,[[P_1,P_1]]].
$$

The branch sizes at the roots are $\{1,5\}$ and $\{2,4\}$. The recurrence gives

$$
R_A=R_B=q=x+2x^2+3x^3+4x^4+4x^5+3x^6+x^7.
$$

## A counterexample at every order from 30 onward

Take a path on $n-28\ge2$ vertices. At each end attach two seven-vertex branches by their marked roots. Use the following two arrangements.

| Tree | Left end | Right end |
|---|---|---|
| Grouped | $A,A$ | $B,B$ |
| Mixed | $A,B$ | $A,B$ |

Each tree has maximum degree three. The four edges that attach branches are intrinsically identifiable. Their deletion, one edge at a time, isolates a component of order seven. An edge inside a branch cuts off at most six vertices on the side away from the path. A path edge has at least fifteen vertices on each side. Consequently any isomorphism must match the central paths and preserve how the rooted branches are grouped, up to reversal. The two rows of the table cannot match.

For the local data, every path vertex has the same polynomial in both trees. Each available branch multiplies the contribution of a connected path segment by $1+q$ when that segment meets its attachment point. Now fix one branch $D$ with root $d$ and an internal or root vertex $w$. Write $J_{D,w,d}$ for the polynomial counting connected sets of $D$ that contain both $w$ and $d$. Cut the attachment edge and let $E$ be the local polynomial at its endpoint outside $D$ in the remaining tree. Then

$$
R_{T,w}=R_{D,w}+E J_{D,w,d}.
$$

The other three branches all contribute the same $q$. Reflection of the path and interchange of the two slots at either endpoint show that $E$ is the same at all four slots in both trees. For the two-vertex path one can check directly that $E=x(1+q)(1+x(1+q)^2)$. Match each copy of $A$ to a copy of $A$ and each copy of $B$ to a copy of $B$. This preserves every local polynomial, proving the claim.

## A replacement that works inside a larger tree

For the path on three vertices, mark its middle vertex. The two rooted trees now have order 31. Call them $D$ and $D'$ with roots $d,d'$. They are nonisomorphic even without the mark.

The preceding matching continues to work when an arbitrary additional tree is joined by an edge to the marked vertex. Indeed, for a connected path segment containing the middle vertex, the extra branch gives an additional common factor. Reflection still preserves that vertex. Thus the calculation of $E$ for any of the four slots is independent of the grouping. At vertices outside the replacement, only the equal values $R_D=R_{D'}$ matter. This proves that the complete multiset of local polynomials survives this substitution in any such surrounding tree.

## Why the proportions decay exponentially

A **fringe subtree** is a vertex and all its descendants in a rooted tree. A fixed fringe pattern $F$ of order $m$ has the following useful property. If $a_n$ counts all unlabelled rooted trees and $b_n$ counts those avoiding $F$ as a fringe subtree, then

$$
b_n/a_n=O(\theta^n)\qquad\text{for some }0<\theta<1.
$$

We include a proof below. First apply it to $F=A$. In any rooted tree replace every fringe copy of $A$ by $B$. The copies are disjoint because they have the same size. No new occurrence of $A$ appears. A proper descendant in a replacement is too small, an ancestor is too large, and the new root has the different shape $B$. The recurrence shows that the root polynomial does not change. Every attainable root vector therefore has an $A$-avoiding representative. Bartha's $ec(n)$ satisfies $ec(n)\le b_n$, proving his conjecture.

Next apply the same argument to $F=D$, replacing by $D'$ at every occurrence. The preceding context calculation shows that the full local data and hence $U_T$ are unchanged. For an unrooted tree, choose any root first and forget the root after the replacements. Each possible data set therefore occurs on at least one $D$-avoiding rooted tree. If $u_n$ counts unrooted unlabelled trees then $a_n\le n u_n$. The number of data sets divided by $u_n$ is bounded by $n b_n/a_n$, still exponentially small. In particular the proportion of trees uniquely determined by these data decays exponentially.

## Proof of the fringe estimate

Here is an elementary generating-function proof in the tradition of [Otter's enumeration of trees](https://users.math.msu.edu/users/magyarp/Math482/Otter-Trees.pdf). It needs no asymptotic estimate for the coefficients.

Let $T(z)=\sum a_nz^n$ and $B(z)=\sum b_nz^n$, starting at $n=1$. Write $H_C(z)=\sum_{k\ge2}C(z^k)/k$ for either series. A root carries an unordered multiset of child trees. Each type of order $j$ allows the geometric series $(1-z^j)^{-1}$ of multiplicities. Taking the logarithm of this product gives the equations

$$
T=z\exp(T+H_T),\qquad B=z\exp(B+H_B)-z^m.
$$

For the second equation the sole forbidden assembly at the new root is $F$ itself. All its proper child trees are smaller and allowed.

The radius $\rho$ of $T$ is positive since a plane embedding can be encoded by balanced parentheses of length $2n$, so $a_n\le4^n$. Also $\rho\le1/e$ since $T(z)e^{-T(z)}\ge z$ for positive $z<\min(\rho,1)$ and $y e^{-y}\le1/e$ for $y\ge0$. Both tails $H_C$ converge locally uniformly for $|z|<\sqrt{\rho}$ by comparison with a geometric series, using $C(w)=O(w)$ near zero. For $0<z<\rho$ differentiation gives

$$
(1-T)T'=T(1/z+H'_T)>0.
$$

Thus $T(z)<1$ and by nonnegativity $T(\rho)\le1$. At least $F$ and the tree with a new root above $F$ are absent from $B$. Consequently $B(\rho)+\rho^m\le1-\rho^{m+1}<1$.

Set $\Phi_z(y)=z\exp(y+H_B(z))-z^m$. By continuity $\Phi_\rho(B(\rho))=B(\rho)$ and its derivative in $y$ there is $B(\rho)+\rho^m<1$. Choose $y>B(\rho)$ close enough that $\Phi_\rho(y)<y$. Write $B_h$ for the avoiding series limited to height at most $h$, where a singleton has height zero. Each fixed-height series is finite and continuous for $0<z<1$ by induction using the multiset formula, with the tail again converging locally uniformly. Choose $s\in(\rho,\sqrt{\rho})$ so close to $\rho$ that $\Phi_s(y)<y$ and $B_m(s)<y$. For $h\ge m$ the root exception is present and $H_{B_h}(s)\le H_B(s)$. Hence

$$
B_{h+1}(s)\le\Phi_s(B_h(s))\le\Phi_s(y)<y.
$$

Induction and monotone convergence give $B(s)\le y$, so $b_n\le y s^{-n}$.

Finally $a_{i+j+1}\ge a_i a_j/2$ for $i,j\ge1$, by placing two trees below a new root. Thus $c_k=a_{k-1}/2$ for $k\ge2$ is supermultiplicative. For any fixed $\ell\ge2$ write $k=q\ell+r$ with $2\le r\le\ell+1$. The inequality $c_k\ge c_\ell^q c_r$ gives $\liminf c_k^{1/k}\ge c_\ell^{1/\ell}$. Taking the supremum shows the root limit exists. By the radius formula $a_n^{1/n}\to1/\rho$. Choose $1/s<\beta<1/\rho$. Eventually $a_n\ge\beta^n$, proving the estimate with $\theta=(s\beta)^{-1}$.

## Scope

The 30-vertex example has a dedicated Lean formalization. The extension to all larger orders, the 31-vertex replacement in arbitrary contexts and the exponential estimates are mathematical proofs in this note. No minimality or priority claim is needed for any argument.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
