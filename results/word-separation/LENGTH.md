# A length-dependent separation bound from common minimum-rank words

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This is a separate result from the [formalized orientation theorem](README.md).

For distinct binary words define $\operatorname{sep}(u,v)$ as the minimum number of states of a complete DFA accepting exactly one of them. Let $\operatorname{nsep}(u,v)$ use an NFA accepting $u$ and rejecting $v$. For all sufficiently large $L$ we obtain
$$
H(L)=\max_{u\ne v\in\{0,1\}^L}
 \frac{\operatorname{sep}(u,v)}{\operatorname{nsep}(u,v)}
 =\Omega\!\left(\frac{\log L}{\log\log L}\right).
$$

This improves the lower bound of [Nicol, §4.2](https://arxiv.org/pdf/2608.30928#page=4) by a factor of order $\log\log L$. More specifically, for every $n$ there are words of equal length $\exp(O(n))$ needing more than $n$ states deterministically but only $O(\log(n+2))$ nondeterministically. The length in Nicol's reversal construction is $n^{O(n)}$. Here the construction uses a nondeterministic separator and gives no comparable deterministic bound for the reverse words. The result is partial progress on [Shallit's problem 4](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=24) and [Demaine et al., Open Problem 3](https://erikdemaine.org/papers/WordSep_DFCS2011/paper.pdf). We make no claim to a prize or a matching upper bound.

## 1. One random word for all transition systems

The rank of a word is the size of the image of the full state set under it. The minimum rank is taken over all words, including the empty word. A word containing a minimum-rank factor also has minimum rank.

**Lemma.** Fix an alphabet of constant size $d\ge2$. A uniform random word of length $\lceil C_d^n\rceil$ has minimum rank simultaneously on every complete deterministic transition system with at most $n$ states, with probability tending to one. The constant $C_d$ is independent of $n$.

### A strongly connected system

Let the state set have size $s\le n$ and let $T_a$ be the zero-one row transition matrix of letter $a$. Use the stationary row probability vector $\mu$ for $T=d^{-1}\sum_a T_a$. It has full support and a common denominator $D\le s(2d)^{s-1}$. Indeed replace one redundant row of the stationary equations $(dI-\sum_a T_a^\top)\mu^\top=0$ by the normalization equation. The system is nonsingular by irreducibility and the dependence with all coefficients one. Expand the determinant along the normalization row. Each minor has columns of Euclidean norm at most $2d$, so Cramer's rule and Hadamard give the sufficient bound $D\le s(2d)^{s-1}$.

For a set $S$ of states call its mass stable if $\mu(u^{-1}S)=\mu(S)$ for every word $u$. Here $u^{-1}S$ means preimage under the transformation of $u$. If it is unstable, a witnessing $u$ has length at most $s-1$. The spans of the rows $\mu T_u$ for $|u|\le j$ stabilize as soon as two consecutive spans coincide, by closure under right multiplication by the $T_a$. They start in dimension one and have stabilized by $j=s-1$. Test them against the column $\mathbf1_S-\mu(S)\mathbf1$.

Starting with the empty word, prepend independent random letters. For the current word $w$ let $S_y=w^{-1}\{y\}$. Prepending a random letter preserves the conditional mean of each $\mu(S_y)$ by stationarity. Thus
$$
\Phi(w)=\sum_y\mu(S_y)^2\in[0,1]
$$
is nondecreasing in conditional expectation, with expected increment equal to the sum of the conditional variances. This holds also for a block of steps.

If the rank is still too large, some $S_y$ has unstable mass. Otherwise all nonempty fibers would stay nonempty under every prepended word, contradicting the result of prepending a minimum-rank word. Use a witness of length $j\le s-1$ for one unstable mass. After $j$ letters its change has absolute value at least $1/D$ with probability at least $d^{-j}$. The conditional variance is therefore at least $d^{-s}/D^2$. Monotonicity in expectation carries the same lower bound on the expected increase of $\Phi$ over the next $s$ letters.

Sum over successive blocks of $s$ letters. Since $\Phi\le1$, the sum of the probabilities of nonminimum rank at the block starts is at most $D^2d^s$. The rank cannot increase when prepending. Thus the expected length until minimum rank is at most $sD^2d^s$. A uniform random block of length $2sD^2d^s$ succeeds with probability at least $1/2$. Rounding the length up, or taking a longer block, preserves this bound.

### Arbitrary systems and simultaneous success

A random prefix sends every state into some terminal strongly connected component with high probability. Each state has a path there of length at most $n$, so after $b$ independent $n$-letter blocks the failure probability is at most $n(1-d^{-n})^b$. Take $b=\lceil d^n\log(8n)\rceil$.

On each terminal component a subsequent uniform suffix of length $\exp(O_d(n))$ separately has probability at least $1/2$ of minimum rank by the previous paragraph. Use $\lceil\log_2(8n)\rceil$ such independent suffix blocks and a union bound over the components. On success the overall rank is the sum of the individual minima, since terminal components are disjoint and preserved, and every state entered one in the prefix. This sum is also a lower bound on every word's rank.

We have thus obtained a block of length $\exp(O_d(n))$ with failure probability at most $1/4$ for each fixed system. Concatenate $O_d(n\log(n+1))$ independent blocks, with a sufficiently large constant. There are at most $n^{dn}$ labeled systems on $n$ states. Smaller systems can also be included by a union bound. This proves the lemma.

The same estimate gives a single-exponential upper bound on the expected time to minimum rank for each fixed alphabet size. For synchronizing systems a single-exponential lower bound is known from [Gusev's random-input examples](https://arxiv.org/abs/1404.6731). We use the estimate as a tool and make no independent priority claim for the expected-time bound.

## 2. A rare forbidden gap recognized by a small NFA

Use the alphabet $\{0,1,\#,\$\}$. A gap is the substring between two consecutive dollar signs. For $k\ge1$ let $Z_k$ list the $2^k$ consecutive $k$-bit integers from zero to $2^k-1$, least significant bit first, separated by single hash signs. Its length is $(k+1)2^k-1$.

An NFA of $O(k)$ states on the three nondollar letters accepts every word **except** $Z_k$. It guesses one of the following errors.

* The syntax is not a nonempty sequence of $k$-bit blocks separated by one hash each. A deterministic counter of $O(k)$ states detects this.
* The first block contains a one, the final block contains a zero, or a nonfinal block consists entirely of ones. These tests use a constant number of states given correct syntax, by guessing the start of a block at the beginning or after a hash and checking the appropriate endpoint.
* A bit in a block following another block disagrees with the increment rule. While scanning the earlier block, keep a carry initialized to one at each block start. At a guessed position store the expected bit, the current bit XOR the carry. The next block's corresponding bit lies $k+1$ positions later, so skip $k$ letters and verify disagreement on a bit. The carry before guessing is updated by AND with each bit. This uses $O(k)$ states.

The extra error branches can behave arbitrarily on syntax errors. On syntactically correct words the absence of all errors forces the unique nonwrapping count from zero to the all-ones block. No branch accepts $Z_k$.

An $O(k)$-state NFA accepts words starting and ending with a dollar sign whose every gap differs from $Z_k$. A transition on the initial dollar starts the gap machine. Thereafter only a successful gap test allows crossing the next dollar and restarting. Use a separate accepting boundary state for the end of input. Empty gaps are valid. Nondeterministic choices and restarts can equivalently be implemented with epsilon transitions, eliminated by closure without increasing state count.

## 3. Producing the pair

Let $w$ be a random word of length $B=\lceil C_4^n\rceil$ as in the lemma. Choose $k=\lceil 2\log_2(n+2)\rceil$. The chance that $w$ contains $Z_k$ is at most $B4^{-|Z_k|}=o(1)$. Fix a realization avoiding $Z_k$ and having minimum rank on all systems. Set $W=\$w\$$. It still has minimum rank, starts and ends with the delimiter and has no forbidden gap.

Take words $g=\$^{|Z_k|+2}$ and $b=\$ Z_k\$$ of equal length. Put $M=\operatorname{lcm}(1,\ldots,n)$, which satisfies $\log M=O(n)$ by Chebyshev's estimate. Define

$$
u=W(gW)^M,\qquad v=W(bW)^M.
$$

In every system of at most $n$ states let $P$ be the image of $W$. Both $gW$ and $bW$ take $P$ into itself and neither can reduce its size, by minimality. They thus act as permutations on $P$, so their $M$-th powers act identically there. The two words have the same action on every state. Meanwhile the gap NFA accepts $u$ and rejects $v$. Their common length is $\exp(O(n))$.

Encode the four letters by the four binary pairs. Any binary DFA acts on those pairs as a four-letter DFA of the same size. The NFA simulates the code using at most a constant multiple of its state count. To pad to larger even lengths, append as many encoded dollar signs as needed. For an odd length append one extra zero and modify the NFA to guess and verify this final single bit after a successful decoding. No wrong alignment is possible because complete encodings have even length. A common suffix preserves equality of deterministic actions. Choosing $n=\lfloor c\log L\rfloor$ for small enough fixed $c>0$ proves the claim.

**Limits.** The proof gives an existence statement. The asymptotically optimal worst-case deterministic separator size is unknown. Neither the lower bound here nor its proof uses the group-theoretic extension in the companion note.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
