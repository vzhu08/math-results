# Shorter witnesses for the deterministic reversal gap

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

We improve the length threshold of [Nicol, Theorem 7 and §7](https://arxiv.org/pdf/2608.30928#page=4). The construction uses his delimiter test and replacement argument. Two changes give a shorter pair. A random list of tests works for every machine simultaneously. Coding the transitions of the reverse machine as words then reduces the alphabet for a common minimum-rank word to logarithmic size.

**Claim.** There are absolute constants $C,c>0$ such that, for every sufficiently large $n$ and every integer $L\ge\exp(Cn\log\log n)$, two binary words $u,v$ of length $L$ satisfy
$$
\operatorname{sep}(u,v)>n,\qquad \operatorname{sep}(u^R,v^R)\le c\log n.
$$
Here $\operatorname{sep}$ uses complete deterministic automata, and $R$ denotes reversal. In particular the worst ratio at length $L$ is at least of order
$$
\frac{\log L}{\log\log L\,\log\log\log L}.
$$
Nicol obtains a threshold $\exp(O(n\log n))$. For the different comparison with nondeterministic separation the [companion proof](LENGTH.md) gives a stronger ratio.

## 1. A polynomial-length list of replacement tests

Take $k$ least with $2^k>n^2$. Over the alphabet $\{0,1,\#\}$ call a word valid if it is a nonempty concatenation of binary strings followed individually by hash signs, each string having a 1 at its $k$-th position from the right. A fourth letter $@$ serves as outer delimiter.

There is a valid word $z$ of polynomial length with the following property for every deterministic transition table on at most $n$ states and any two of its states. Some invalid word of the same length as $z$ agrees with its action on both states.

Indeed, at each trial independently choose a uniform pair $(s,j)$ where $s\in\{0,1\}^k$, $1\le j\le k$ and $s_j=1$, indexing from the left. Append $s0^{j-1}\#$ to the word. For a given table and two starting states, condition on the entire preceding history. Among the $2^k$ strings two distinct ones give the same ordered pair of endpoints when starting at the two current states. At a differing coordinate $j$, call the one with a 1 there $s$, the other $t$. This trial has probability at least $1/(k2^{k-1})$ of choosing such a pair $(s,j)$. Substituting $t$ for $s$ preserves both paths, even through all future trials, and invalidates the chosen block.

After $\lceil k2^{k-1}(3n+3)\log n\rceil$ trials the probability of no success for a fixed table and starting pair is at most $n^{-3n-3}$. The union bound over $n^{3n+2}$ choices proves existence. Smaller systems embed by adjoining unused states.

## 2. The reverse automaton and its transition words

Use a reverse-reading DFA with start state 0 and a permanent rejecting sink. On the three inner letters it runs a DFA for the reversal of the valid language, with 0 its fresh start state. This takes $O(k)$ states. It checks successive blocks beginning with a hash followed by at least $k$ bits, tests bit $k$ for a 1, and then ignores further bits until the next hash. An inner syntax or bit error leads to a temporary failure state. Exactly the states after successfully completing at least $k$ bits of the current block are inner accepting states. On $@$ the machine goes to the permanent sink from an inner accepting state and returns to 0 from every other inner state, including temporary failure. Only 0 is accepting for the full test.

Thus reading $@z@$ backwards from 0 gives the permanent sink. Replacing $z$ by any invalid word returns the machine to 0. A nonempty run of outer delimiters also returns it to 0.

Number the nonsink states $0,\dots,r-1$, so $r=O(k)$. Add a new letter $a$ acting cyclically by $i\mapsto i+1\bmod r$ on these states and fixing the sink. Put
$$
E(x_1\cdots x_m)=a^r x_1 a^r x_2\cdots a^r x_m a^r.
$$
The reverse machine ignores the inserted full cycles. Introduce an auxiliary alphabet $D$ whose letters stand for the following words over the five-letter alphabet.
* One letter stands for $a^r$.
* For each nonsink transition $j\xrightarrow{x} i$ of the reverse machine on one of the four original letters, include the word $a^{r-i}x a^j$.

Every such word, read backwards, takes 0 to 0. Conversely, if reading $w$ backwards from 0 returns to 0, then $E(w)$ is a concatenation of transition words. Use the actual transitions in their forward spatial order. At adjacent positions the matching state $j$ gives facing powers $a^j a^{r-j}=a^r$. On the left the initial run is $a^r$ because the final state of the backwards run is 0. On the right append the single extra word $a^r$ because the backwards run starts at 0. The empty word also satisfies this assertion.

Put $b=E(@z@)$ and $g=E(@^{|z|+2})$. They have the same length, and $g$ is a concatenation of words in $D$. For every five-letter table and every pair of states, $b$ agrees on both states with some concatenation of words in $D$. To see this, first act by $a^r @$ on the two states. Apply §1 to the three-letter table whose letter $x$ acts by $a^r x$. The common trailing $a^r @a^r$ preserves equality. The replacement is the encoding of an invalid gap between the delimiters and so factors as just shown.

## 3. A short common minimum-rank word

For an alphabet of $d\ge2$ letters the [minimum-rank lemma](LENGTH.md#1-one-random-word-for-all-transition-systems) gives a word of length $\exp(O(n\log d))$ simultaneously attaining minimum rank for all $n$-state systems. The implied constant is absolute even for varying $d$. Indeed the strongly connected estimate there uses at most $2n^3(2d)^{2n}d^n$ letters for success probability $1/2$. Entry into terminal components takes $n\lceil d^n\log(8n)\rceil$ letters with failure probability at most $1/8$. Repeating the strongly connected block $\lceil\log_2(8n)\rceil$ times gives total failure probability at most $1/4$ for a given system. Finally $O(dn\log n)$ repetitions handle all $n^{dn}$ systems.

Here $d=|D|\le4r+1=O(\log n)$. Expand a common minimum-rank word for this auxiliary alphabet into a five-letter word $W$. Each auxiliary letter expands to at most $2r+1$ symbols, so $|W|\le\exp(O(n\log\log n))$.

## 4. Finishing the pair

Fix any five-letter deterministic system with at most $n$ states. Let $P$ be the image of its state set under $W$. By minimality, for every concatenation $h$ of auxiliary words, $hW$ permutes $P$. Also $bW$ permutes $P$. Indeed it maps into $P$, and for any two distinct points of $P$ we may replace $b$ by an $h$ agreeing on those two points, proving injectivity.

For $M=\operatorname{lcm}(1,\ldots,n)$, take
$$
U=W(gW)^M,\qquad V=W(bW)^M.
$$
They induce identical maps, since the permutations have orders dividing $M$. Their lengths are equal and at most $\exp(O(n\log\log n))$, since $\log M=O(n)$. Read backwards, $U$ returns to 0 while $V$ enters the permanent sink at its first reversed $b$.

Encode all five symbols by distinct three-bit strings. Any binary table induces a five-letter table by reading the encodings. The reverse machine can decode the reversed triples using only a constant factor more states. Finally, if $p>0$ extra bits are needed, append $10^{p-1}$ to both words. Equality of forward actions persists. The reverse machine uses one additional initial state to skip zeros and enter its original start state upon seeing the first 1. This gives the claim at every length beyond the threshold. For the ratio take $n=\lfloor c'\log L/\log\log\log L\rfloor$ with a sufficiently small positive constant $c'$.

**Status.** The argument is on paper. It does not determine an optimal threshold. The [reversal question](https://arxiv.org/abs/1605.04835) and the [earlier work on separating words](https://erikdemaine.org/papers/WordSep_DFCS2011/paper.pdf) predate Nicol's unbounded-ratio result. No first solution of the unbounded-ratio problem is claimed here.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
