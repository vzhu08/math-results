# A larger lower bound from permutations

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

**Written extension.** The [main note](README.md) proves a binary lower bound with rate $1/2$ in Lean. Here is a proposed improvement, using finite groups. This extension has not been formalized.

For every sufficiently large positive multiple $k$ of four,
$$
A(k+26)\ \ge\ \binom{k}{k/4}.
$$
In particular
$$
\liminf_{q\to\infty}\frac{\log_2 A(q)}q
\ \ge\ H_2(1/4)=0.811278\ldots,
$$
where $H_2(t)=-t\log_2 t-(1-t)\log_2(1-t)$. This follows by Stirling's formula and monotonicity in the state bound. Throughout, $\mathrm{Alt}(X)$ means all even permutations of $X$, fixing everything outside it.

The idea is to replace the two equal cuts in the main argument by an entire family of permutations. A small machine has too few states to constrain the action of these permutations on many letters. We need this assertion for two paths at once, and the permutation group seen by the paths can be an extension of the group on the letters.

## 1. A size estimate for a linear group

Suppose $m$ is sufficiently large, $p$ is prime and
$$
|\mathrm{Alt}(m)|\ \mid\ |\mathrm{GL}_d(\mathbb F_p)|.
$$
Then
$$
d\log_2 p\ \ge\ 0.815\,m. \tag{1}
$$
Here the threshold for $m$ is absolute. To prove this, use
$|\mathrm{GL}_d(\mathbb F_p)|=p^{d(d-1)/2}\prod_{i=1}^d(p^i-1)$.
For fixed $\ell\ne p$, the left group order has $\ell$-adic valuation $m/(\ell-1)+O(\log m)$. For the following three choices the order of $p$ modulo $\ell$ is $b$ and $\ell^2\nmid p^b-1$.

| $p$ | $\ell$ | $b$ |
|---|---|---|
| 2 | 11 | 10 |
| 3 | 5 | 4 |
| 5 | 3 | 2 |

The valuation on the right is $h+v_\ell(h!)\le h\ell/(\ell-1)$ with $h=\lfloor d/b\rfloor$, by lifting the exponent. Consequently $d\ge bm/\ell-O(\log m)$, more than enough after multiplication by $\log_2 p$.

For odd $p\ge7$ let $a=v_2(p-1)$ and $b=v_2(p+1)$. The 2-adic valuation on the right is
$$
da+\lfloor d/2\rfloor b+v_2(\lfloor d/2\rfloor!)\le d(a+(b+1)/2).
$$
The quotient $\log_2 p/(a+(b+1)/2)$ is at least $0.817$. Indeed if $a\ge2$ then $b=1$. For $a=2,3$ use $p\ge4\cdot3+1$ or $p\ge8\cdot3+1$, respectively, since 5 is excluded and 9 is composite. For $a=4$ use $\log_2(17)/5>0.817$. For $a\ge5$ use $a/(a+1)$. If $a=1$, use $p\ge7$ for $b=2,3$ and $\log_2 p>b-1$ for $b\ge4$, giving at least $2(b-1)/(b+3)$ in the latter case. Comparing with $v_2(m!/2)=m-O(\log m)$ proves (1).

## 2. Small actions of a group mapping onto an alternating group

**Lemma 1.** Suppose $P$ is a transitive permutation group on $r$ points with a nilpotent transitive normal subgroup $K$. If $P$ maps onto $\mathrm{Alt}(m)$ for sufficiently large $m$, then $\log_2 r\ge0.815m$.

For $r>1$, take a nontrivial characteristic elementary abelian subgroup $Z$ of the center of $K$, for example its elements of order dividing a prime $p$ dividing the center's order. It is normal in $P$. Its action is free, since an element fixing one point fixes its entire $K$-orbit. Write $|Z|=p^d$. The $Z$-orbits form a block system. The induced group on these blocks again has a nilpotent transitive normal subgroup, the image of $K$.

Let $B$ be the kernel of the action on blocks. Its image in $\mathrm{Alt}(m)$ is trivial or the whole group, by simplicity. In the first case descend to the strictly smaller block action and argue by induction. Degree one cannot occur. In the second case, conjugating $Z$ gives a homomorphism $B\to\mathrm{GL}_d(\mathbb F_p)$ with abelian kernel. Indeed a permutation fixing each block setwise and centralizing the regular action of $Z$ on it is a translation on that block. The kernel therefore has trivial image in the nonabelian simple quotient of $B$, and (1) gives the result since $r\ge p^d$.

**Lemma 2.** Let $k$ be a sufficiently large multiple of four. Let $\pi:G\to\mathrm{Alt}([k])$ be onto. Suppose the finite group $G$ is minimal for this property, meaning no proper subgroup still maps onto $\mathrm{Alt}([k])$ by $\pi$. If $G$ acts on each of two sets of size less than $\binom{k}{k/4}$ and one point is specified in each, the image of their joint stabilizer contains $\mathrm{Alt}(Z)$ for some $|Z|>k/2$.

First $K=\ker\pi$ is nilpotent. For any Sylow subgroup $U$ of $K$, conjugacy of Sylow subgroups in $K$ gives $G=K N_G(U)$. The normalizer still maps onto $\mathrm{Alt}([k])$ so equals $G$. Thus every Sylow subgroup of $K$ is normal.

For a specified point $x$, let $B=Kx$ and $J$ be its setwise stabilizer in $G$. Then $J=KG_x$ and $[G:J]|B|=|Gx|<\binom{k}{k/4}$. Apply the small-index theorem for alternating groups ([Dixon–Mortimer, Theorem 5.2A, in the range proved here by Pokutta](https://lemmata.iol.berlin/small-index-subgroups)) to $\pi(J)$. Here the degree is $k\ge 10$, the subset parameter is $k/4$, and the index is strictly less than $\binom{k}{k/4}$. There is an invariant set of $t<k/4$ letters whose complement $X$ satisfies $\mathrm{Alt}(X)\le\pi(J)$. Invariance gives $[G:J]\ge\binom{k}{t}$. It follows that
$$
\log_2 |B| \le H_2(1/4) k - 2t < 0.815(k-t).
$$
Indeed $\binom{k}{t}\ge(k/t)^t\ge 4^t$ for $t>0$, and the bound also holds at $t=0$.

The preimage $P_X=\pi^{-1}(\mathrm{Alt}(X))$ preserves $B$ and contains $K$. Its kernel on $B$ must map onto $\mathrm{Alt}(X)$. Otherwise its image there is trivial by simplicity, so the induced permutation group on $B$ maps onto $\mathrm{Alt}(X)$, contradicting Lemma 1.

For the two points obtain sets $X,Y$ this way and take $Z=X\cap Y$. Inside $\pi^{-1}(\mathrm{Alt}(Z))$ both kernels on the respective $K$-orbits still map onto $\mathrm{Alt}(Z)$. The subgroup generated by their mutual commutators lies in both kernels by normality and maps onto $\mathrm{Alt}(Z)$ by perfectness. It fixes both points. This proves Lemma 2, including when the two actions coincide.

## 3. Binary implementation of a permutation and two tests

Build a small NFA with $k$ data states labeled $0,\ldots,k-1$, an idle state $I$ and a success state $H$. Only $I$ is initial and accepting. We give exact binary programs using 24 additional states. Each starts and ends in the $k+2$ original states, in the sense that any surviving path from an original state ends in an original state.

On original states the letter 0 acts as the cycle $C=(0,1,\dots,k-1)$ on data and fixes $I,H$. Each of $0$ (the data state), $I,H$ has its own chain of eight new states. The letter 1 advances along that chain, dying after its last state. On the other data states, 1 acts by exchanging 1 and 2 and fixing the rest. Set the 0-transitions out of the $j$-th chain state for input port $x$ to the $C$-images of the desired outputs for $x$ in this table. This implements the following words, since the last $k-1$ zeros undo the extra $C$.

| Command $1^j0^k$ | port 0 | port $I$ | port $H$ |
|---|---|---|---|
| $j=1$ | 0 | $I$ | $H$ |
| $j=2$ | none | $I$ | $H$ |
| $j=4$ | 0 | $I$, 0 | $H$ |
| $j=6$ | $H$ | $I$ | $H$ |
| $j=8$ | none | none | $I$ |

Unspecified auxiliary transitions are empty. On other data states $j=1$ acts by the transposition $(1,2)$ and the even commands act identically. Thus the word 0 and the $j=1$ command generate all permutations of the data while fixing $I,H$, since conjugating by the cycle gives adjacent transpositions. By rotating the port before and after a command, we can delete, add from idle, or test any desired data state.

Fix a half-set $S\subset[k]$. From $I$ load all of $S$ using the add commands, leaving $I$ available too. Next insert a permutation word, then test all states outside $S$ by the $j=6$ commands. Delete all data using the $j=2$ commands and finish with $j=8$. This word sends $I$ exactly to $I$ if the permutation moves $S$ setwise, meaning its image differs from $S$. It kills $I$ if the permutation preserves $S$.

## 4. Applying the two-edge lemma

Put $n=\binom{k}{k/4}-1$. For a word $w$, let $[w]$ be its relation on the same disjoint union of all $n$-state machines as in the main proof. For permutation words formed from the two permutation commands, collect the pairs $([w],\pi_w)$, where $\pi_w$ is their permutation on the data states. We include the empty word. They form a finite monoid $M$ mapping onto the full symmetric group. Multiplication of permutations uses reading order.

Choose an idempotent $e=(E,1)$ minimizing the size of $eMe$ among idempotents, exactly as in the main lemma. Every member of $eMe$ has a positive power equal to $e$, so $eMe$ is a group with identity $e$. It still maps onto the full symmetric group, by sandwiching. Choose a subgroup $G$ minimal among those mapping onto the alternating group with image exactly that group.

For each competing machine consider the family of all unions of rows of its restriction of $E$. The nonempty join-irreducibles, meaning those members not expressible as the union of two proper members, are themselves rows and hence number at most $n$. Indeed every member is a finite union of rows and is also a union of join-irreducibles by induction. An element $(T,\pi)$ of $G$ acts on this family by $A\mapsto AT$, ordinary relational image. This preserves unions. It stays within the family by $TE=T$, and has an inverse there by the group law and $E^2=E$. It thus permutes the join-irreducibles.

An edge $x\to y$ of $E$ can be preserved by requiring one point fixed in that permutation action. Choose a join-irreducible $J$ contained in the row $E(x)$ and containing $y$. If $JT=J$, then $T(x)=E(x)T\supseteq J$. For **any two** edges of $E$, Lemma 2 now gives a common stabilizer mapping onto a group containing $\mathrm{Alt}(Z)$ with $|Z|>k/2$. Such a set meets both $S$ and its complement. Some three-cycle supported on $Z$ moves $S$ setwise. Hence a permutation word simultaneously preserves both edges and moves $S$.

Use a word realizing $e$ as the middle permutation word of the test in §3, and call the resulting complete word $z$. It kills $I$. For any two paths through $z$ in the disjoint union, apply the preceding paragraph to their two middle segments. Replacing just the middle word preserves both paths and gives a good word. Thus $[z]$ meets the hypothesis of the finite relations lemma of the main note, with $P$ the relations of all nonempty words returning $I$ exactly to itself. The lemma and equal-length step apply without change. The resulting pair gives $A(k+26)>n$ as required.

**Scope.** The exact exponential rate remains unknown. It uses the small-index theorem and standard finite group facts in addition to the main argument. The earlier source checks in the main note apply here as well.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
