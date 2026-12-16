# How much upward motion can leave a position unvisited?

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the proof, programs and Lean lemmas. A second AI session reviewed the finite argument. [Prior work](../../PRIOR-WORK.md#rise-sums) · [Earlier computation](../../observations/kimberling-walk/README.md) · [Inversions and a stronger limsup bound](ORDER.md) · [Position profiles](PROFILE.md)

[Kimberling 13(1)](https://faculty.evansville.edu/ck6/integer/unsolved.html)
asks about the positive positions of [A131388](https://oeis.org/A131388).
Start at 1 with initial difference 0. Never reuse a position or signed
difference. Take the shortest legal fall to a positive integer whenever
possible, otherwise the shortest legal rise. An unused rise always exists.

## A coverage criterion

At any finite prefix write $R,F$ for the numbers of rises and falls.
Write $B$ for the sum of the upward lengths. For **every** missing
positive integer $s$ and $R>0$,

$$
\frac{B}{R^2} + \frac{3s}{R} \ \ge\ \frac{195}{292}.
$$

Thus a liminf of $B/R^2$ strictly below $195/292$ would prove coverage.
There are infinitely many rises since a decreasing positive tail is
impossible. The estimate alone does not establish that liminf.

We prove the following more precise bound for every integer $0\le k\le F$.
Put $E=\max(F-R,0)$. Then

$$
B+sR+\frac{195}{98}k^2+(2+3s)k+\frac{3s(4k+s)}{13}
\ \ge\ \frac{(R+k)(R+k+1)+E(E+1)}2. \tag{1}
$$

## Counting the blocked moves

Every rise starting at $w>s$ requires the earlier use of fall size $w-s$.
Distinct sources require distinct sizes. In particular $R\le F+s-1$
throughout this prefix. After $m$ moves a new rise can land no higher
than $2m+2$. Every smaller positive integer is among the $m+1$ visited
positions or is the current position plus one of the $m$ old nonzero
differences. Falls decrease height. Hence the source $u_j$ of fall $j$
is at most $4j+2s$, since there are $j-1$ earlier falls and at most
$j+s-2$ rises before it.

Call a fall a peak if the move immediately before it is a rise.
Suppose this rise starts at $x$ after $m=r+j-1$ moves, with $r$ previous
rises. Then $m\le 2j+s-3$. Let $h$ count the unvisited positives below
$x$, let $D$ count previous fall sources below $x$, and let $L,G$ count
earlier rise sources below and above $x$ respectively. We have

$$
h=x-1-L-D,\qquad h\le j-1-G+s-1.
$$

Indeed all $h$ holes need distinct old fall sizes below $x$. At least
$G-(s-1)$ earlier rise sources $w$ satisfy $w\ge x+s$, so their
required old fall sizes are at least $x$. Adding and using $L+G=r$
gives $2h\le x+j+s-3-r-D$. The bound on $u_i$ counts every positive
$i<(x-2s)/4$ in $D$, since $x\le 4j+2s$. Thus
$D\ge (x-2s)/4-1$.

Above $x$ only $m+1-x+h$ visited numbers and $r$ old positive differences
can prevent a shorter rise. This gives the first estimate below. For
the second, $x-1$ is at most $m$ plus the number of earlier falls.

$$
u_j\le m+r+2+h\le 3j+\frac94s+\frac38x,
\qquad x\le 3j+s. \tag{2}
$$

## Runs of either sign

Stop immediately after fall $k$, taking an empty walk for $k=0$.
Write $P$ for the number of peaks, $C=k-P$ and $J$ for the sum of
peak indices. Put $q_j=4j+3s-u_j\ge0$, and denote its two sums over
peaks and other falls by $Q_p,Q_c$.

Each maximal run of rises ends at a peak. In that run let $w,x$ be
the **first and last** rise sources. Write $U,X$ for the sums of $u_j,x$
over peaks. The rise sum to this stop equals $\sum_{\rm peaks}(u_j-w)$.
It dominates the fall sum, which is at least $X-sP$ by the distinct
charges for the last rise in each run. There are at most $k+s-1$ rises,
so at most $C+s$ runs with more than one rise. Thus

$$
2X\le U+sP+\sum_{\rm peaks}(x-w)
\le U+sP+(3k+s)(C+s).
$$

Sum (2) to get $Q_p\ge J+3sP/4-3X/8$. Substitute
$U=4J+3sP-Q_p$ and $2J\ge (k-C)^2$ to obtain

$$
13Q_p\ge 4J-3(3k+s)(C+s)
\ge 2k^2-13kC-3s(4k+s).
$$

Every nonpeak fall follows another fall since the walk starts by rising.
Its $q_j$ exceeds the preceding fall length, as $u_{j-1}-u_j$ is that
length. They are distinct, so $Q_c\ge C^2/2$. When $7C\ge k$ this gives
$Q_c\ge k^2/98$. Otherwise $2k^2-13kC\ge k^2/7$. In either case

$$
\sum_{j=1}^k u_j \le \frac{195}{98}k^2+(2+3s)k+\frac{3s(4k+s)}{13}.
$$

Back in the full prefix, the $R$ rise sources and these $k$ fall
sources are distinct positive integers. The fall lengths charged by
rise sources sum to at least the rise-source sum minus $sR$. At least
$E$ further distinct fall lengths remain. The total fall length is
$B+1$ minus the current position, hence at most $B$. This proves (1).

## Choosing the cutoff

The stated coverage criterion is immediate for $s\ge R/4$. Otherwise
$R>4s\ge8$, so $k=\lfloor49R/146\rfloor\le F$ is available. Completing
the square gives

$$
\tfrac12 R^2+Rk-\tfrac{73}{49}k^2
=\tfrac{195}{292}R^2-\tfrac{73}{49}(k-49R/146)^2.
$$

In (1) the rounding loss and all remaining costs together are at most
$73/49+sR+3sk+3s(4k+s)/13+(3k-R)/2$. This is at most $3sR$ by
$k\le 7R/20$, $s<R/4$, $s\ge2$ and $R\ge9$.

## Verification

Run `python -B rises.py` here with assertions enabled. The bit-set
walk agrees with direct search through index 1,000. All 249,390
admissible cutoff tests at indices 2 through 1,000 passed for the
least missing positive integer. The criterion and local peak bound
were checked through index 100,000. At that index $R=50{,}001$,
$B=1{,}260{,}177{,}772$, $s=68{,}241$ and $B/R^2$ is about 0.50405.
These finite tests do not bound an infinite subsequence.

The [Lean file](lean/AstraLive/Solution.lean) uses
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The pinned Comparator checked three rational inequalities against their
stated hypotheses. They give
(2) from the local counts, (1) from the aggregate run, distinctness
and matching bounds, and the last square completion with its error
bound. The translation of actual moves into these hypotheses and the
liminf argument are written proofs. No full formalization is claimed.

From the [Lean project](lean/Check.lean), run `lake build Check` with
Elan and Git. All three reported axiom lists must be subsets of
`propext`, `Classical.choice` and `Quot.sound`.
