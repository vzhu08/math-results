# A density bound for ternary distance-three triangles

Vincent Zhu · Research direction

Mathematical development and writing with OpenAI GPT-6.3 Astra · 14 December 2026

Let $T_3(n,3)$ be the maximum size of a subset of the ternary
cube with no three words at pairwise Hamming distance three.

**Theorem (computer-assisted proof).** We have

$$
\frac{T_3(n,3)}{3^n}\le\frac{311}{1944}+O(n^{-1/2}).
$$

In particular the density is below $4/25$ for all sufficiently
large $n$. This improves the asymptotic upper bound $5/27$ in
[Csajbók, Mukkamala and Nagy (CMN), Proposition 2.6](https://arxiv.org/pdf/2610.32789v1#page=7).
We believe this improved constant is new. See the
[dated comparison](../../PRIOR-WORK.md#ternary-triangles).
The question in [their §6](https://arxiv.org/pdf/2610.32789v1#page=18)
of whether the density tends to zero remains open here.

There are three ingredients. Almost all three-coordinate sections
induce matchings. This limits how often two-coordinate changes
can come in disjoint pairs. Finally, small sections close to the
clique bound require distributions of symbols that are hard to
maintain in a long word. We count these configurations by a finite
search, then compare their frequency with independent samples.

## 1. Sections and pair counts

Write $A$ for a nonempty admissible set of density $\delta$.
Let $p_j$ be the probability that a uniform distance-$j$ neighbor
of a uniform $x\in A$ belongs to $A$. A section on a set of
coordinates varies those coordinates and fixes the rest.
Call a section regular for this proof if in every three-coordinate
subsection the distance-three edges on the selected words form a
matching.

For a fixed $x\in A$, consider its distance-three neighbors in
$A$. Two changes with different supports sharing a coordinate pair
must differ on zero or two of the shared positions. If they differ
on just one, they and $x$ form a forbidden triangle. Record the
changes as signs in $\mathbb F_3$. Thus on the shared pair the two
sign vectors agree up to simultaneous negation.

If a triple supports two changes at $x$, their sign vectors cannot
be opposites since that would give a triangle. Consequently some
pair of the triple has different relative signs in the two changes.
No other active triple through $x$ contains this pair. At most
$\binom n2$ triples can therefore support multiple changes.

It follows that for $k=3,4$, the section through a random $x\in A$
on $k$ uniform distinct coordinates is regular with probability
$1-O(1/n)$. Indeed, summed over all choices of the coordinates and
background, the number of witnesses to failure is at most
$|A|\binom n2\binom{n-3}{k-3}$. A bad section can be rooted at
most $3^k$ ways. Divide by $|A|\binom nk$. Conditional on the
unrooted section in this sampling law, the root is uniform among
its selected words. All section statistics per root below are
bounded absolutely, so exceptional sections cost $O(1/n)$.

At $x\in A$ let $t_{ij}$ count the words in $A$ obtained by
changing exactly $i,j$. Regard the choices of the two new symbols
as cells in a two-by-two array. Let $m_{ij}$ be the maximum size
of a matching in this array, taking distinct rows and columns.
In particular $m_{ij}=2$ if there are two disjoint choices. Write

$$
L=\mathbb E_{x,i,j}(t_{ij}-m_{ij})
$$

using a uniform distinct pair. We claim

$$
4p_2\le 1+L+O(n^{-1/2}). \tag{1}
$$

At each root form graphs $H,Z$ on the coordinates with edges
$m_{ij}=2$ and $m_{ij}=0$ respectively. In a regular section on
$i,j,k$, if $ij,ik\in H$, then $jk\in Z$. Indeed select two
disjoint changes of each of the first two kinds. Across these two
pairs the distance-three edges already match the four words, by
disagreement on $i$. A change supported on $j,k$ would disagree on
$j$ with one of the two $i,j$ changes, giving an additional edge
to a matched word.

Here is a useful estimate for this situation. With adjacency matrix
$H$, degrees $d_i=\sum_j H_{ij}$ and $z_i$ in $H$ and $Z$,
respectively, for $c>0$,

$$
c\sum_i(d_i-z_i)-nc^2/4\le
\sum_{ij}H_{ij}(d_i-z_j)_+. \tag{2}
$$

Replace the positive part by $w_j(d_i-z_j)$ where
$w_j=c/\max(c,d_j)$. Symmetry and opposite ordering give
$\sum H_{ij} w_j d_i\ge\sum H_{ij} w_i d_i$ by pairing $ij$
with $ji$. Now use $w_i d_i\le c$ and $w_i d_i^2\ge cd_i-c^2/4$.

The right side of (2) is at most the number of ordered paths
$j,i,k$ in $H$ whose endpoints are not joined in $Z$, allowing
$j=k$. This count averages $O(n^2)$ over the roots by regularity.
Taking $c=\sqrt n$ gives $\mathbb E m_{ij}\le1+O(n^{-1/2})$,
since $m_{ij}=1+H_{ij}-Z_{ij}$ for distinct positions. Finally
$\mathbb E t_{ij}=4p_2$, proving (1).

## 2. An integer certificate in four coordinates

Use a regular section with $k=3$ or 4 coordinates and $N$ selected
words. Let $a$ be the number of ordered pairs of the selected
words at distance one. For each selected word and each triple
of positions within the section count one miss if there is no
selected word differing exactly there. Let $U$ be the total number
of misses. Put $E=\sum_x\sum_{i<j}(t_{ij}-m_{ij})$ within the
section, using selected roots only.

In four coordinates, for each root and each distinguished position
$i$, label the other three positions $j$ by the following rule.

* Use $0$ if $t_{ij}=0$ and $D$ if $t_{ij}=2$.
* Use $+$ or $-$ if $t_{ij}=1$, according to the nonzero change
  at $i$ in the unique word.
* Use a separate symbol for larger values.

Give the resulting unordered triple the following weight, zero
in all unlisted cases. Each sign in the table is arbitrary except
where explicitly specified.

| Labels | Weight |
|---|---:|
| Two zeros and $D$ | 19 |
| Two signs and $D$ | 19 |
| One zero and two opposite signs | 18 |
| One zero, one sign and $D$ | 11 |
| Three $D$ labels | 9 |

Let $W$ be the total over all $4N$ distinguished choices.
The finite inequalities used in the proof are

$$
\begin{aligned}
 2E&\le a+3U && (k=3),\\
 100U+36a-40E+W&\ge70N && (k=4). \tag{3}
\end{aligned}
$$

Here and below triangle-freeness is required in addition to
regularity. The [integer checker](check_sections.py) verifies (3)
as follows.

**Three coordinates.** Translate a selected word to zero. Generate
the other words in increasing lexicographic order. If a new word
has two distance-three neighbors in the set already, omit it.
If it makes an edge, forbid all further neighbors of either end.
This lists all induced matchings through zero. Every candidate is
tested, including the singleton. The empty case is immediate.

**Four coordinates, large deficit.** Sum the first inequality over
all three-coordinate subsections. Each two-coordinate choice occurs
twice and each adjacent pair three times, so $4E\le3a+3U$. Thus
the second left side is at least $70U+6a$. This suffices if $U\ge N$.

**Four coordinates, small deficit.** We have $N\le18$ because
the cosets of the nine-word code $(s,t,s+t,s-t)$ over $\mathbb F_3$
partition the cube into distance-three cliques, as in CMN. Since
$U=4N$ minus twice the number of distance-three edges, $U<N$
implies $U\le16$. Some word has a neighbor on all four supports.
Translate it to zero. On each pair of coordinates the relative
sign of changes using that pair is fixed by the argument in §1.
The three pairwise products on every triple multiply to one, so
these products have the form $v_i v_j$ for a common sign vector
$v$ (fix its first entry and use the pairs through it). Reflect
coordinates using $v$ to make each change have constant sign on
its support. Global negation and coordinate permutation reduce the
four changes to three starts with zero, one or two negative changes.

Keep a selected set and a list of available words. Whenever an
edge is formed, forbid further neighbors on that support at both
ends, and all common distance-three neighbors. Also reject two
neighbors on the same support at any newly selected word. For an
unmet support at a selected word, no available mate means a
permanent miss. Prune only above 16 such misses. Choose an unmet
support having a nonempty list of possible mates. Partition the
extensions by taking a mate in turn, excluding earlier choices,
or by forbidding the whole list. The latter branch can be omitted
if 16 misses are permanent already. If no mate remains anywhere,
test the current set and still allow adding new words by increasing
first choice, so disconnected extensions are covered. Every
extension decreases the available list. These rules exhaust each
required case. The checker tests the second inequality directly
on every resulting set with $U<N$.

## 3. Averaging the weights

Sample a uniform selected root, a distinguished coordinate and
three other distinct coordinates uniformly. Equivalently take a
four-coordinate section in the rooted law from §1 and distinguish
one of its four positions uniformly. Conditional on the root and
the distinguished position, we may sample the other three positions
with replacement at a cost $O(1/n)$ in the expected weight.

Let $a_0,u,v,t$ denote the respective probabilities of the labels
$0,+,-,D$ in one draw. In this paragraph write $a=a_0$, $b=u+v$
and $s=a+b$. The independent mean is

$$
F=57t(a^2+b^2)+9t^3+108auv+66abt\le9(s+t)^3\le9.
$$

Indeed the case $s=0$ is immediate. For $s>0$ expand

$$
\begin{aligned}
108s\big(9(s+t)^3-F\big)
={}&(54st-30s^2+48ab)^2+2916sa(u-v)^2\\
 &+72a^4+3168a^3b+972a^2b^2+252ab^3+72b^4.
\end{aligned}
$$

Return to the section notation and put $d=1-8p_3$.
In the rooted law on four-coordinate sections,
$\mathbb E[U/N]=4d+O(1/n)$ since there is at most one neighbor
per triple in each regular section. Also $\mathbb E[a/N]=8p_1$,
$\mathbb E[E/N]=6L$, and $\mathbb E[W/N]\le36+O(1/n)$.
Divide the second inequality of (3) by $400N$ and average to get

$$
d+0.72p_1-0.6L\ge0.085-O(1/n).
$$

Using (1), this implies

$$
p_3+0.3p_2-0.09p_1\le1.515/8+O(n^{-1/2}). \tag{4}
$$

## 4. A spectral inequality

Let $P$ be the operator averaging over the $2n$ one-coordinate
neighbors. Its eigenvalues are $1-3j/(2n)$, $0\le j\le n$, by
tensoring constants and mean-zero functions on each ternary factor.
Thus $Q(P)$ is positive semidefinite for
$Q(z)=(z+1/2)(z-1/10)^2$. For $f=\mathbf1_A$ use uniform measure.
The constant eigenspace gives
$\langle f,Q(P)f\rangle/\delta\ge Q(1)\delta$.
Up to probability $O(1/n)$, the first $j\le3$ steps of the walk
use distinct coordinates, in which case their endpoint is uniform
at distance $j$. Therefore by (4)

$$
1.215\,\delta\le p_3+0.3p_2-0.09p_1+0.005+O(1/n)
\le1.555/8+O(n^{-1/2}).
$$

Division gives the claimed $311/1944$.

## Verification

Version 1 · 14 December 2026. Vincent Zhu directed the research.
OpenAI GPT-6.3 Astra developed the argument, wrote the search
and Lean proofs, and carried out the checks. There has been no
independent peer review. The main result includes a finite
computer-assisted step. Its proof as a whole has not been
formalized.

Run `python3 -B check_sections.py` here with Python 3.10 or newer.
The [checker](check_sections.py) uses integers and requires assertions.
A small linear program helped choose the weights. Replaying the
proof needs no optimizer. The output should be

```text
Three-coordinate sections through zero: 8196
Four-coordinate leaves by deficit: [(0, 9), (4, 100), (6, 116), (8, 1125), (10, 1958), (12, 2242)]
```

The second line counts search leaves after the stated symmetries,
without claiming a classification up to isomorphism.
[TernaryChecks.lean](TernaryChecks.lean) proves two inequalities.
`TernaryPaths.clipped_bound` proves (2) for any nonnegative
symmetric array and nonnegative comparison vector.
`TernaryStars.mean_bound` proves the polynomial bound in §3.
Given [elan](https://github.com/leanprover/elan), the [toolchain](lean-toolchain)
and [mathlib revision](lakefile.toml) are pinned. Both commands
below should exit successfully. The [script](check-lean.sh)
builds, exports and replays the two lemmas.

```sh
lake exe cache get
sh check-lean.sh
```

A separate [obstruction note](OBSTRUCTIONS.md) explains why
two simple construction tests do not resolve the density question.
