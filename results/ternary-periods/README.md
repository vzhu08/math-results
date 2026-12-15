# A sharp period bound for ternary Boolean transformations

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#ternary-periods) · [Study index](../../VERIFY.md#december-15-studies)

The ternary case of [the May 2010 question, item 2](https://sites.math.rutgers.edu/~zeilberg/math640_10.html) follows from a packing theorem for faces. The proof uses the earlier [face reduction](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bounty-continuation-2026-11-21/nussbaum/target-and-interpolation.md) and [vertex replication argument](https://github.com/1337isnot1337/solved-conjectures/blob/54e5c55eb18f6d13dbf8c5d60b2d18122140770f/research/bounty-continuation-2026-11-21/nussbaum/prime-power-periods.md) of Cinna Davis.

**Period theorem.** A map of $\{0,\frac12,1\}^n$ given coordinatewise by
formulas in variables, constants, minimum, maximum and $x\mapsto1-x$ has
no cycle longer than $2^n$. This is attained even by Boolean formulas
in disjunctive normal form with literals.

Replace each middle coordinate by a star. The result encodes the face
of the Boolean cube consisting of all ways to fill in the stars by bits.
Faces meet precisely when no coordinate prescribes opposite bits. For
ternary inputs this means that their sup distance is at most $1/2$.
The three operations preserve this relation, and therefore so do formulas.
On a cycle the shift also reflects it, since iterating forward realizes
the inverse. Apply the next theorem to the cyclic group of positions.
For sharpness, identify the binary vertices with the integers modulo
$2^n$ and implement successor by a truth table, as in Kellen Myers'
example on the [course page](https://sites.math.rutgers.edu/~zeilberg/math640_10.html).
For positive $n$ each output bit takes both values. A disjunction of the
complete literal patterns on which it is one needs no constants.
For $n=0$ the unique empty state has period one.

**Packing theorem.** Suppose a finite abelian group $G$ indexes distinct
nonempty faces $F_g$ of the Boolean $n$-cube, and translating both indices
preserves intersection. Then
$$
\left|\bigcup_{g\in G} F_g\right|\ \ge\ |G|.
$$
We allow comparable faces. The translations need only act on the
intersection graph, with no prescribed action on the ambient cube.

## Proof

Write $D$ for the symmetric set of differences $h-g$ with $F_g\cap F_h$
nonempty, including zero. For any $S\subseteq G$ let
$P(S)=\{a:S+a=S\}$, a subgroup. Write $T=P(D)$. Closed neighborhoods
are $g+D$, so they coincide precisely within cosets of $T$. Call these
cosets classes. As $0\in D$, every class is a clique.

We induct on $|D|$ for fixed $G$. First we handle families where $T$
cannot be enlarged to another subgroup contained in $D$. In all other
families we will shrink the faces to distinct faces with fewer intersecting
differences.

### Counting when T is maximal among subgroups in D

Suppose no subgroup $L$ satisfies $T<L\subseteq D$. Take a clique $C$
of maximum size. Since a missing member of a class already represented
in $C$ could be added, $T\le P(C)$. Also $P(C)\subseteq D$, by comparing
one point of $C$ with its translates. Thus $P(C)=T$.

For each $t\in G$ choose a common vertex $y_t$ of the faces indexed by
$t+C$. Pairwise consistency of prescribed bits makes this possible. If
$y_t=y_u$, then the two translated cliques have a union which is a clique.
Maximality implies $t+C=u+C$ and hence $t-u\in T$.

Use all $|G||C|$ records $(t,c)$ with $t\in G$, $c\in C$, allowing
repetitions of a translated clique. Put $g=t+c$. Starting at $y_t$, flip
the coordinates free in $F_g$ but prescribed somewhere in the class
$g+T$. This gives a vertex $x\in F_g$. Within one class, $x$ determines
both $g$ and $y_t$. Indeed the class lies in $t+C$. Thus every bit
prescribed anywhere in the class is known in $y_t$. Comparing with $x$
recovers which of those bits are free in $F_g$. All other bits are
automatically free, so this determines $F_g$ and hence $g$. Undo the
flips to recover $y_t$.

For each value $y$ attained by a chosen vertex, fix $r(y)$ with
$y_{r(y)}=y$. Give the record the label
$$
w=g+t-r(y_t)\ \in g+T.
$$
For equal $x$ and equal label, the two indices $g$ are in the same
class, hence equal by decoding. The common recovered $y_t$ and the
label give $t$, then $c$. Thus no two records give the same pair
$(x,w)$. For fixed $x$, the indices $g$ all lie in a clique and so
do their labels, since replacements within a class preserve adjacency.
Consequently each vertex receives at most $|C|$ records. Division
by $|C|>0$ proves the bound in this case.

### Choosing a subgroup with rigid partial cosets

Now suppose some $L$ satisfies $T<L\subseteq D$. For any subgroup $K$ put
$$
E(K)=\{d:d+K\subseteq D\}.
$$
Choose such an $L$ maximizing $|E(L)|$ and put $H=P(E(L))$. Since $E(L)$
is a union of $L$-cosets containing zero, we have
$T<L\le H\subseteq E(L)\subseteq D$. Moreover $E(H)=E(L)$.
One inclusion follows from $L\le H$, the other from $H$-invariance.
Thus $P(E(H))=H$ and $E(H)$ is a **proper** subset of $D$.

Call the $H$-cosets rows. Each row is a clique. Two rows are complete,
empty or partial according as all, none or some but not all pairs across
them meet. These cases correspond to a coset $d+H$ being contained in,
disjoint from or partly in $D$.

**Rigidity.** In a partial coset $d+H$, if translation by $a\in H$
sends its part in $D$ into itself, then $a\in T$.

Indeed, on a finite set this translation is onto. Put
$B=\{x\in H:d+x\in D\}$ and $M=H\cap P(B)$. Then $T\le M$ and $a\in M$.
If $a\notin T$, we get $T<M\subseteq D$. But $E(M)$ contains $E(H)$
and also $d+x$ for any $x\in B$, an extra element since this coset is
partial. This contradicts maximality.

### Shrinking the faces

Order the coordinates. A row prescribes at most one value on a
coordinate, since its faces meet pairwise. For two partial rows $A,B$ let
$W_{AB}$ be the coordinates on which they prescribe opposite values.
A cross pair meets exactly when at least one of its faces is free on
each coordinate of $W_{AB}$.

Use the original faces for all of the following decisions. In row $A$,
for each $g\in A$ and each partial neighbor $B$, reset a coordinate
$i\in W_{AB}$ to the value prescribed by $A$ if

1. every face indexed by $g+T$ is free at $i$, and
2. $F_g$ is free at every $j\in W_{AB}$ with $j\le i$.

Combine all such prescriptions. They agree whenever they overlap.
Denote the smaller faces by $F'_g$.

Complete pairs stay complete since a conflicting prescription would
already have been witnessed by a pair in those rows. Disjoint faces
stay disjoint. Take a meeting pair $F_g,F_h$ in partial rows $A,B$.
Some coordinate of $W_{AB}$ must be fixed by at least one of the two
faces. Otherwise $F_g$ would meet every member of $B$, forcing
$h-g+H\subseteq D$. At the first such coordinate exactly one is fixed,
say $F_h$. Every face in $g+T$ meets $F_h$, so all are free there.
The reset at $g$ therefore creates a conflict with $F_h$. Thus the new
intersection relation has difference set $E(H)$.

### Why there are no collisions

If $F'_g=F'_{g'}$, equality of their new neighborhoods gives
$a=g'-g\in P(E(H))=H$. In particular the old faces meet. Suppose
$g\ne g'$. Then the sets of free coordinates differ. Take the last
coordinate $i$ on which they differ and orient the pair so $F_g$ is
free and $F_{g'}$ fixed. Equality after shrinking means $g$ reset $i$
for some partial row $B$. This forces $a\notin T$ by condition 1.

Within $W_{AB}$ every coordinate free in $F_{g'}$ is free in $F_g$.
Up to $i$ this follows from condition 2, and after $i$ by choice of $i$.
Consequently every face in $B$ meeting $F_{g'}$ also meets $F_g$.
For $h\in B$ put $d=h-g'$. Then $d+H$ is partial and
$$
x\in H,\quad d+x\in D\quad\Longrightarrow\quad d+x+a\in D,
$$
by considering the face indexed by $h+x$. Rigidity gives $a\in T$,
a contradiction.

The new faces are distinct and their difference set is smaller.
Induction bounds the size of their union below by $|G|$.
Their union is contained in the original one, proving the theorem.

## Verification

[The Lean proof](lean/AstraLive/Solution.lean) covers `period_bound`, `least_period_bound`, `maximum_attained` and `face_packing`. See [the exact declarations](lean/Check.lean) and [replay instructions](../../VERIFY.md#december-15-proof-projects). The upper bound allows constants. The sharpness implementation uses neutral constants for empty folds. Their elimination for positive dimension is the written truth-table argument above.

The [extension to real coordinates](REAL.md) is a partial reduction only.
