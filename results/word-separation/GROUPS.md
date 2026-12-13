# A single-exponential length bound for the reversal gap

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

A strengthening of the [elementary construction](REVERSAL.md), using an estimate for random words with permutation letters. It builds on [Nicol, Theorem 7 and §7](https://arxiv.org/pdf/2608.30928), who gives a length threshold of $\exp(O(n\log n))$. The unbounded reversal gap was already known. This argument addresses the quantitative threshold.

Let $\operatorname{sep}(u,v)$ be the minimum number of states of a complete DFA accepting exactly one of two different binary words. There are absolute constants $C,c>0$ such that for every sufficiently large $n$ and **every** $L\ge\exp(Cn)$ there are words of length $L$ with
$$
\operatorname{sep}(u,v)>n,\qquad
\operatorname{sep}(u^R,v^R)\le c\log n .
$$
Thus the worst reversal ratio at length $L$ is $\Omega(\log L/\log\log L)$. At $L=\lceil\exp(Cn)\rceil$ the reverse state count is optimal in order for these forward requirements, since the subset construction gives $\operatorname{sep}(u,v)\le 2^{\operatorname{sep}(u^R,v^R)}$. We do not know the best possible ratio as a function of length.

## 1. Random products of permutations and a few fixed maps

Consider a system on $N$ points. Its letters consist of an arbitrary finite permutation group $G$ and two maps $C,D$. At each step independently choose, with equal probabilities, a uniform member of $G$, the letter $C$, or the letter $D$. Rank is the cardinality of the image of all points.

**Lemma.** A product of $\exp(O(N))$ letters has minimum possible rank with probability at least $1/2$. The constant is absolute, independent of $|G|$. The same bound holds when $G$ is sampled from any distribution supported on it whose actions on each ordered pair are within $\exp(-K N)$ in total variation of the uniform group's actions, for a sufficiently large absolute $K$.

We give details because applying a bound for a fixed alphabet directly to this alphabet would lose the advertised exponent. Matrices act on rows from the right. If the actual group has a kernel on the points in question, take its image. A uniform group element still induces the uniform image distribution.

### A short witness of positive probability

Let $v$ be any row and $f$ any column on an invariant system of $s$ points. Suppose $v T_w f\ne0$ for some word $w$, where $T_w$ is its matrix. With the ideal uniform group distribution there is a $j\le 2s+1$ such that a random word of length $j$ gives a nonzero value with probability at least $\exp(-O(s))$.

Let $V_i$ be the span of $T_w f$ for words using at most $i$ occurrences of $C,D$ altogether. These spaces are $G$-invariant, and
$$
V_i=V_{i-1}+\operatorname{span}\{T_g T_X V_{i-1}: g\in G,\ X\in\{C,D\}\}.
$$
Take $V_{-1}=0$ and $\delta_i=\dim V_i-\dim V_{i-1}$. From $V_0$ onwards equality of successive spaces implies stabilization. Let $d$ be the first index where $v$ does not annihilate $V_d$. Then $d<s$ and $\delta_i>0$ for $0\le i\le d$.

If $d>0$, choose $X$ and $y\in V_{d-1}$ such that $vT_gT_X y$ is nonzero for some $g$. As a function of $g$ its left translates span dimension at most $\delta_d$, since it is a matrix coefficient on $V_d/V_{d-1}$. A nonzero function on a finite group whose translates span dimension $r$ is nonzero on at least a $1/r$ fraction of the group. Indeed, the supports of a basis of translates must cover the group. Thus with probability at least $1/(9\delta_d)$ the first two steps are a group sample and this $X$, and $v T_gT_X$ does not annihilate $V_{d-1}$. It does annihilate $V_{d-2}$ by the recurrence. At level zero use just the group sample and the coefficient $v T_g f$, with success probability at least $1/(3\delta_0)$. Iterating gives $j=2d+1$ and the claimed estimate, since $\prod_{i=0}^d\delta_i\le2^s$.

### Stationary masses

In a terminal strongly connected component of size $s$, the ideal average matrix is $T=(A+T_C+T_D)/3$, where $A$ averages within each $G$-orbit. Its stationary probability row $\mu$ has full support and a common denominator at most $\exp(O(s))$. Here is a sparse system for the entries $u_i$ of its transpose and auxiliary unknowns $z_O$ for the orbits. Use
$$
3u_i-\sum_{C(j)=i}u_j-\sum_{D(j)=i}u_j-z_{O(i)}=0,\qquad
|O|z_O-\sum_{j\in O}u_j=0 .
$$
Replace one of the first $s$ equations by normalization. Eliminating the $z$'s gives the usual stationary system, so this is nonsingular. Each $u$ column has norm at most 7 and each $z_O$ column has norm at most $2|O|$. Hadamard and Cramer's rule give the estimate, using $\prod_O|O|\le2^s$.

Prepend independent letters to a current product $w$. For each fiber $S$ of $w$, its new mass after prepending a product $t$ is $\mu T_t\mathbf1_S$. With ideal sampling its conditional mean is $\mu(S)$. Thus the sum of squares of all fiber masses has nonnegative expected increment, the sum of variances. When the rank is above minimum, a minimum-rank prefix can erase a nonempty fiber. Apply the short witness estimate to $v=\mu$, $f=\mathbf1_S-\mu(S)\mathbf1$. With probability $\exp(-O(s))$ the mass changes after $j$ steps by at least the reciprocal of the common denominator. Consequently the expected increment over $2s+1$ steps is at least $\exp(-O(s))$ by monotonicity in expectation.

For the approximate sampling in the lemma, the potential after prepending a block is the probability that two independent points drawn according to $\mu$ have the same image under that block followed by $w$. The expectations for the two sampling rules therefore differ by at most $(2s+1)\exp(-KN)$, by composing the pair transition kernels. For sufficiently large $K$ at least half the indicated drift persists at every nonminimum product. Stop the calculation on first attaining minimum rank. The potential is at most one, so summing the drift on surviving blocks gives expected time $\exp(O(s))$. Rank cannot increase on prepending, and at each fixed time the reversed order of independent identically distributed samples has the same law.

### Getting to terminal components

From any point take a shortest path in the graph of $G$-orbits to a terminal component, with edges given by $C,D$. Within each orbit a uniform group step reaches a specified exit point with probability $1/|O|$. No orbit is repeated, so the path takes at most $2N$ steps and has probability at least $\exp(-O(N))$, also with the stated approximation. Terminal components in this graph correspond exactly to terminal components in the original graph, because every orbit is strongly connected.

By independent blocks and a union bound, a prefix of length $\exp(O(N))$ sends every point into terminal components with probability at least $3/4$. An independent suffix of that same order has minimum rank on all terminal components with probability at least $3/4$, by the expectation bound, Markov's inequality and a union bound over at most $N$ components. The sum of the component minima is an absolute lower bound and is attained on simultaneous success. This proves the lemma.

## 2. Testing permutations backwards

Take an even $k=O(\log n)$ with $k\le n$ and $\binom{k}{k/2}>n^2$, for example the smallest such even integer. Inner letters denote the identity, a cycle of length $k$, and the transposition $(1,2)$ on $[k]$. They generate the symmetric group, multiplying in reading order on the right. There are two additional letters $\#$ and $@$. Fix a half-set $S$ containing 1. A test is an inner word of permutation $\sigma$. It is **good** if $1\in S\sigma$.

A segment between consecutive $@$ signs passes if some pair of consecutive hash signs within it encloses a good test. A reverse-reading DFA with $O(k)$ states checks that all such segments pass. Between hash signs it follows 1 by inverse permutations, testing membership in $S$ at the left hash and starting again there. It records a success flag until the next $@$, with a permanent failure on a failed completed segment. It ignores incomplete segments at the ends and incomplete tests. In particular this works for adjacent hash signs and tests of length zero.

Write $H=\operatorname{Stab}(S)$ for the setwise stabilizer and $J=\operatorname{Stab}(1)$. The permutations of good tests are exactly $HJ$. Indeed a good $\sigma$ has $1\sigma^{-1}\in S$, so one can choose $h\in H$ sending this point to 1, whereupon $h^{-1}\sigma\in J$.

### Preparing the inner alphabet

By the [constant-alphabet minimum-rank lemma](LENGTH.md#1-one-random-word-for-all-transition-systems), choose an inner word of length $\exp(O(n))$ attaining minimum rank on all deterministic systems with at most $n$ states on these letters. Raise it to $M=\operatorname{lcm}(1,\ldots,n)$ to get $E$. This is idempotent on each system, since every cycle length divides $M$ and every transient path has length below $M$. It denotes the identity on $[k]$, and still has length $\exp(O(n))$ since $\log M=O(n)$.

For a particular system let $P$ be the image of $E$. Encode every letter $x$, including punctuation, by $xE$. We start the encoded computation by applying $E$ once. Encoded letters preserve $P$, and encoded inner letters permute it by minimality. In reverse tests the inserted words $E$ have no effect. Until the last step we specify words in the letters **before** encoding, with forward computations on $P$ understood to use these encoded maps.

Let $F$ be the group of pairs of permutations on $P$ and on $[k]$ generated by the inner letters. Every member is represented by a positive word or the empty word since this is a finite group. Write $\widehat H,\widehat J$ for the preimages of $H,J$ under its second projection. Every good inner word has the same action on $P$ as a concatenation of a word in $\widehat H$ and one in $\widehat J$. This follows by lifting the first factor arbitrarily to $F$ and solving for the second there. This step allows the group on $P$ to have a nontrivial kernel over the test permutations.

## 3. A short product minimizing rank among passing segments

A segment with a marked good test, followed by an $@$ sign, is read using four successive modes $0,1,2,3$. In modes 0 and 3 arbitrary inner words and hashes are allowed. In modes 1 and 2 use elements of $\widehat H$ and $\widehat J$ respectively. The mode changes in order are
$$
0\xrightarrow{\#}1\xrightarrow{\varepsilon}2
 \xrightarrow{\#}3\xrightarrow{@}0.
$$
A path from mode 0 back to mode 0 therefore produces a concatenation of passing segments each terminated by $@$, possibly followed by an unfinished prefix while in mode 0. We will end chosen paths exactly at a return via $@$. Conversely a segment with some good test and a trailing $@$ is realizable **in action on $P$** by such a cycle, by marking that test and using the lifting observation.

On $P\times\{0,1,2,3\}$ take the permutation group induced by independent actions of $F,\widehat H,\widehat J,F$ in the respective modes. Take $C$ to be the cyclic mode change displayed above, applying the indicated encoded punctuation or identity. Take $D$ to be the encoded hash in modes 0 and 3 and identity elsewhere, keeping the modes. Every step permutes the modes. A product of minimum rank on this expanded system, extended by one to four $C$ steps until the path from mode 0 just returns via $@$, has minimum rank on the starting copy of $P$ among all mode-0 loops. Otherwise appending a loop of smaller rank there would decrease the whole rank, since the four starting copies end in disjoint modes. Also every mode-0 loop described above can be realized from that copy by the expanded system.

### Sampling without knowing the forward table

We explain why the lemma gives a **single** word of length $\exp(O(n))$ for all tables. The word generator can follow the four modes without knowing $P$. Use the same random choices of step type for every table. At a group step sample an inner word separately for each mode, conditioning its permutation on $[k]$ to be in the required subgroup when applicable. Only the word in the current mode of the path from 0 needs to be printed.

For completeness one can approximate the required pair laws with words of uniformly bounded length. Use the lazy symmetric walk on the inner generators and their inverses, with inverse letters represented by $M-1$ repetitions of the same encoded generator. For any two starting points $p,q\in P$, run this walk on the orbit of $(p,q,1_{\mathrm{Sym}(k)})$ in $P^2\times\mathrm{Sym}(k)$ by the joint action. There are at most $B=n^2 k!$ vertices. The stationary law is uniform on the orbit, exactly the image of the uniform law on $F$.

On any such orbit the lazy walk mixes to total variation $\eta$ in $O(B^2\log(B/\eta))$ steps. Indeed a simple path between the minimum and maximum of a real function has length at most $B$, so the square of its range is at most $B$ times the sum of squared edge differences. Each edge has stationary flow at least a constant times $1/B$. This gives spectral gap $\Omega(B^{-2})$ by the variance bound, and laziness makes all eigenvalues nonnegative. The usual Euclidean norm contraction on mean-zero functions gives the estimate, including the trivial one-point case.

Condition the law of a word of that fixed walk length on the indicated permutation event, which has uniform probability at least $1/k!$ since the projection is onto. Conditioning changes the approximation error to at most $4k!\eta$ when $\eta<1/(2k!)$. Choosing $\eta=\exp(-4Kn)/(100k!)$ suffices for §1 with $N=4|P|$. For a pair in different modes use independence of the samples there. Since $\log(k!)=O(\log n\log\log n)$, one sample still costs at most $\exp(O(n))$ letters, including the coding by $E$. The conditioning defines a finite distribution depending only on $n$ and the mode.

A block of $\exp(O(n))$ expanded steps now succeeds with probability at least $1/2$ on each fixed expanded system, by §1. Use $O(n\log n)$ independent blocks and take a union bound over the at most $n^{5n}$ labeled forward tables on $n$ states. Smaller tables embed by adding unused states. A minimum-rank factor ensures minimum rank of the entire product. Extend by the final mode changes as above. We obtain one word $W$ that ends at a segment boundary, consists entirely of passing segments terminated by $@$, and has minimum rank among loop actions on $P$ for every table. Its encoded length is $\exp(O(n))$.

## 4. A failing segment admitting replacements on any two paths

For each half-set $A$ choose a word $s_A$ with $S\sigma(s_A)=A$. For each point $j$ choose $t_j$ sending $j$ to 1. The words can be chosen of length at most $k!$ by taking shortest paths. A test $s_A t_j$ is good exactly if $j\in A$.

Start with a hash. Repeatedly choose uniformly a pair $(A,j)$ with $j\notin A$ and append $s_A t_j\#$. End with $@$. The resulting segment $b$ always fails. For any particular table and two starting points of $P$, condition on all previous tests. Two different half-sets $A,B$ yield the same ordered pair of endpoints on reading $s_A$ or $s_B$, by the choice of $k$. Choose $j\in B\setminus A$. The probability of selecting this $(A,j)$ is at least $1/(k2^k)$. On this event just replacing $s_A$ by $s_B$ makes the segment pass and preserves both paths, even after the rest of the word. Taking $\lceil k2^k(5n+4)\log n\rceil$ tests and a union bound over tables and starting pairs proves existence of one such $b$ admitting replacements for all of them. These replacements need not have the same length. They are used only to witness actions.

Let $g$ be $b$ with every inner letter replaced by the inner identity symbol, keeping all punctuation. It passes and has the same encoded length. Both $g$ and the passing replacements act as mode-0 loops on $P$.

## 5. Finishing

Fix any table and write $Q=PW$. For every mode-0 loop $h$, the product $hW$ acts bijectively on $Q$. It maps into $Q$ and a collision would make $WhW$ have lower rank. Thus $gW$ acts bijectively there. So does $bW$, since a collision of any two points could be preserved by a passing replacement.

Using $\mathcal E$ for the encoding $x\mapsto xE$, take
$$
U=E\,\mathcal E\big(@W(gW)^M\big),\qquad
V=E\,\mathcal E\big(@W(bW)^M\big).
$$
The initial $E$ puts the computation in $P$. After the first encoded $@W$ it is in $Q$, where both iterated products act as the identity by the choice of $M$. Thus $U,V$ agree on every state of every table. Their lengths are equal and bounded by $\exp(O(n))$. In reverse only $U$ passes the segment check.

Give the five symbols distinct three-bit codes. A binary forward table induces a five-letter table on the same states, and the reverse machine can decode reversed triples with a constant factor in states. For any positive additional length $p$ append $10^{p-1}$ to both binary words. This preserves forward agreement. A new reverse start state skips zeros and enters the former start on seeing the first 1. This proves the bound at every required length. Taking $n=\lfloor c'\log L\rfloor$ with $c'$ sufficiently small proves the ratio assertion.

**Status.** This is a written argument. The Lean project in this folder concerns a different result about the orientation of nondeterministic separation. The random-product estimate builds on the [second-moment argument](LENGTH.md). The stronger version here uses a dimension estimate for random group letters and a four-mode way of specifying passing segments. Searches for quantitative reversal bounds, Nicol follow-ups and random synchronization estimates did not identify this improvement. That is a provisional literature check.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
