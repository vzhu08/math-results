# Finite prime sets and nilpotent transition groups

**Vincent Zhu** · Research direction · Research note v1 · 14 December 2026

[Prime-generated streams](PRIMES.md) · [Companion index](../../COMPANIONS.md) · [Verification](CLOCKS.md)

Codex developed this written proof and the supporting Lean lemmas under
Vincent Zhu’s research direction. The main result is a proposed proof.

We believe the [nilpotent-group restriction](../../PRIOR-WORK.md#prime-stream-clocks)
is new. The argument builds on the [single-switch analysis](FIBERS.md)
and the [clock lemma](CLOCKS.md).

## A larger class of machines

Let $A,B$ be finite nonempty sets of primes and
$x_A(n)=\sum_{p\in A}v_p(n)\bmod 2$ for $n\ge1$. Suppose a deterministic
sequential transducer sends $x_A$ to $x_B$, with arbitrary finite word
outputs. Consider the finite monoid of state maps induced by words.

**Theorem.** If every subgroup of that monoid is nilpotent, then $A=B$.
A subgroup may have an idempotent other than the global identity as its
identity. For permutation machines it suffices that the letter permutations
generate a nilpotent group. This includes abelian groups and finite groups
of prime-power order of arbitrary size.

The proof also gives a criterion using invariable generation. The point
of the group argument is that different switches can act on different
parts of a fiber, and their actions are observed only up to conjugacy.
We first remove every periodic part of the action.

## The base with all residue counters

Let $Y$ consist of pairs $(z,x)$ where $z$ is a profinite integer
(an element of $\prod_{p\text{ prime}}\mathbb Z_p$) and $x$ a two-sided
binary word with $x_j=\sum_{p\in A}v_p(z_p+j)\bmod 2$ except that
the bit is arbitrary if any $z_p+j=0$ for $p\in A$. Advance by $T$,
adding one to $z$ and shifting $x$ left. This is a compact space since
violations are open. Every nonempty cylinder contains all pairs over
a nonempty open congruence class of $z$. Indeed fix the finitely many
nonsingular valuations and prescribe arbitrarily high exact valuations
of suitable parity for the singular ones. Each prime can be singular
at only one position. The CRT allows all these choices, including the
extra congruences in the original cylinder.

In particular $T$ is minimal, since each orbit visits every congruence
class. All input words are legal. The unique invariant probability is
the lift of Haar measure, since on each finite residue group translation
is a cycle and almost every $z$ determines $x$. The full residue
coordinate will let us rule out hidden periodic quotients.

## Labeling the states

Use the recurrent fibers $S(y)$ of [the earlier note](FIBERS.md).
A frame is a bijection $e:[r]\to S(y)$. Advancing the frame by the
input transition is a homeomorphism on the compact space of such
pairs $(y,e)$. Take a nonempty minimal closed invariant subset $M$.
It projects onto $Y$. Relabeling by permutations of $[r]$ on the right
commutes with the dynamics. Let $H$ be the subgroup preserving $M$.
Two frames over the same $y$ in $M$ differ by an element of $H$, since
the corresponding right translate of $M$ meets $M$ and minimal sets
that meet agree. Thus each fiber of $M$ is one right coset $eH$.

The sets of allowed frames are locally constant by compactness and
constant finite cardinality. Choose a locally constant section $e(y)$
of $M$ and write the map in these coordinates as

$$
(y,h)\longmapsto (Ty,g(y)h),\qquad
g(y)=e(Ty)^{-1}\delta_{x_0}e(y)\in H .
$$

Here $\delta$ in this formula is restricted to the recurrent fiber.
For some $R\ge1$ and $m\ge1$, the frame, $g$ and the vector of one-step
lengths in frame coordinates depend only on $x_{[-R,R]}$ and $z\bmod m$.
Choose $R$ strictly larger than the window radius needed for the section.

**Why $H$ is nilpotent under the stated hypothesis.** Fix $y$ and the
frame $e(y)$. By minimality, for every $h\in H$ there is a forward
return to the same frame chart with frame $e(y)h$, where "same" means
the local section has exactly the same value. Restriction of word maps
preserving $S(y)$ and acting on it through $H$ thus gives a surjective
homomorphism of a finite submonoid $P$ onto $H$. Choose an idempotent
$u$ of minimum rank in $P$ by taking a positive power of a minimum rank
map. Each element of $uPu$ permutes the image of $u$ by minimality of
rank, and is determined by that restriction. Thus $uPu$ is a group.
It still maps onto $H$, since $u$ maps to the identity. Quotients of
nilpotent groups are nilpotent.

## The switches normally generate

For each $p\in A$ take $z_p=0$ and prescribe a residue modulo $m$
compatible with this. At all sites $[-2R,2R]$ besides zero, use the
resulting letters with all other prime coordinates nonsingular in
the window. The other coordinates can be fixed on small open cylinders.
Read steps $-R$ through $R$ for each central bit $a$. Write $G_a\in H$
for the product of the $g$'s on these steps in time order (last on the
left). Form the finite list of switches $D=G_1^{-1}G_0$ over all these
local contexts. The list includes every possible local switch even if
other primes are singular. Perturb those coordinates within their residue
classes to prescribe the appropriate parities, leaving the center free
via $p$.

Let $L$ be the normal closure in $H$ of this list. Work modulo $L$.
Replacing a high-valuation contribution does not change the entire
product on the affected $2R+1$ steps, by definition of the switches.
Here “high” means divisible at that site by $p^k$ for $k$ fixed large,
with every $p^k>10R+10$ and $k>v_p(m)$. Indeed in the surrounding
$4R+1$ letters that prime is free at only one site. Even if several
contributions were previously altered, every such local window with
its prescribed residue can still be realized by CRT. This permits
evaluation of each local map throughout the changes.

Put $Q=m\prod_{p\in A}p^k$. At cuts of residue $3R+2\bmod Q$ the
modulo-$L$ product over the next $Q$ steps is constant. All affected
blocks lie wholly inside or wholly outside these steps. Replace the
high contributions by zeros one by one. The remaining decorated word
is periodic with period $Q$ and fixed by the starting residue.
If that constant product has order $d$ in $H/L$, the frame coordinate
modulo $L$ is unchanged after $dQ$ steps at every such cut. A trajectory
beginning there could not be dense in $Y\times H$ if $L\ne H$, since
all visits to its starting residue modulo $dQ$ would have the same
quotient coordinate. This proves $L=H$.

In a finite nilpotent group any selection of one $H$-conjugate of each
switch now generates $H$. Otherwise a maximal proper subgroup containing
the selection would be normal, contradicting normal generation.
This uses the classical maximal-subgroup property, also used in
[Kantor, Lubotzky and Shalev on invariable generation](https://pages.uoregon.edu/kantor/PAPERS/InvariableGeneration.pdf#page=4).
For the remaining argument it is enough to assume this invariable
generation directly.

## Uniformity and clock bounds inside an orbit

The uniform measure over each $H$ fiber, above the base law, is ergodic.
Otherwise a nontrivial invariant set has sections $E(z)\subset H$ of
fixed intermediate size almost everywhere. Their left-translation
class is constant by ergodicity of the base. Write $E(z)=h_z U$ for
a fixed nonempty proper subset $U$ of $H$. Its stabilizer under left
multiplication is a proper subgroup. Invariable generation gives a
switch $D$ none of whose conjugates belongs to that stabilizer.

Compare inputs for $z$ and for $z'$ obtained by adding $p^j$ in just
the coordinate of this switch. For $j$ large the position residues
modulo $m$ agree. As in [the frequency argument](FIBERS.md#the-cycle-condition-forces-uniform-frequencies),
on an event of measure $c/p^j$ the only letter difference in
$(-p^j,p^j)$ is the prescribed switch at zero. Agreement of the
sections at cuts $-R$ and $R+1$ would force $D h_* U=h_* U$ for
some translate $h_* U$ at the incoming cut, impossible. Differences
propagate for at least $p^j/3$ shifts on one side. Disjoint translates
therefore contradict continuity in measure of the sections under
the small translation $z\mapsto z'$. This proves ergodicity. Every
invariant probability is dominated by $|H|$ times this probability,
so time averages of continuous functions converge uniformly.

Fix an $H$-orbit $O$ on the labels. Starting from any frame in $M$,
the average length along each label in $O$ tends uniformly to the
same limit, by applying the preceding fact to the one-step lengths
and averaging over $H$. For each $N=b^j$ with $b\in B$, switches of
each required type occur within $C N$ future steps by CRT as in
[FIBERS.md](FIBERS.md#reading-an-individual-output-position). Prescribe
also the residue modulo $m$, compatible by construction. At an occurrence
the two possible center bits are legal on a long enough window that
the incoming and outgoing output phases mod $N$ coincide for the two
words at their respective cuts $-R,R+1$. At both cuts the section is determined without
the center by the strict choice of $R$. The switch therefore relates phase differences by
bounded residues, exactly as in (1) of the earlier argument.

Transport each switch back to the initial cut by $H$-conjugation.
These transported permutations generate $H$, so every nontrivial cut
of $O$ has a crossing. The drift before the crossing is uniformly
$o(N)$. The [clock lemma](CLOCKS.md) bounds all differences of
lengths within $O$ on arbitrarily long intervals.

Finally the sum of the lengths over $O$ has bounded discrepancy from
a linear function. It is local, and changing one high contribution
has zero total cost over the affected steps. Indeed the incoming and
outgoing phases agree separately for the two words at each endpoint,
and the two paths permute $O$, so the sum difference vanishes modulo
every $b^j$ by realizing the switch on arbitrarily long windows.
The fixed integer difference is zero. The same periodic truncation as
for $H/L$ proves the sum assertion. Thus each trajectory in $O$ has
bounded discrepancy. A late actual state belongs to some such orbit
in the chosen frame, giving $A=B$ by the
[earlier implication](https://github.com/vzhu08/math-results/blob/0703db23b8b26df85476008732b5b489dd2a1fb1/results/stream-extensions/PRIMES.md#4-bounded-discrepancy-excludes-proper-inclusion).

## What remains

This gives a restricted case of
[Conjecture 51 of Endrullis, Hendriks and Klop](https://joerg.endrullis.de/assets/papers/streams-degrees-2011.pdf#page=30).
Normal generation alone cannot finish this proof for arbitrary machines.
In $S_3$ a transposition normally generates, yet every conjugate fixes
one label. Repeated choices of that same
transposition need not move the singleton. The next question is whether
the intervening trajectories force different choices within $O(N)$ steps.
