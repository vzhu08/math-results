# Exponential asymmetry in nondeterministic word separation

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Priority correction, 15 December 2026.** [Vadim Borisov, Theorem 8](https://github.com/numaro-tech/nsep-word-separation/blob/5470f1d029ea1d76501f06275f6de7b55ac8552c/paper/main.tex#L353-L370) already gives the exponential order on equal-length binary words. His December 2 manuscript uses pair preservation as well. The contribution here is a stronger exponent with a Lean proof. See the [comparison](../../PRIOR-WORK.md#separating-words).

**Lean.** The exponential lower bound for nondeterministic automata is formalized. Stronger rates, word lengths and deterministic reversal are separate written arguments.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [A single-exponential length bound for the reversal gap](GROUPS.md) · [A length-dependent separation bound from common minimum-rank words](LENGTH.md) · [A larger lower bound from permutations](PERMUTATIONS.md) · [Shorter witnesses for the deterministic reversal gap](REVERSAL.md) · [Grammar separation for shared substitutions](GRAMMARS.md)

The lower bound, including a binary alphabet and equal word lengths, has a Lean proof. The upper bound is the standard subset construction.

## Result

Write $\operatorname{nsep}(u,v)$ for the fewest states of a nondeterministic finite automaton accepting $u$ and rejecting $v$. It has one initial state, a transition relation for each letter and an arbitrary set of accepting states. Let

$$
A(q)=\max\{\operatorname{nsep}(v,u): |u|=|v|,\ u\ne v,\ \operatorname{nsep}(u,v)\le q\}.
$$

[Demaine, Eisenstat, Shallit and Wilson](https://erikdemaine.org/papers/WordSep_DFCS2011/paper.pdf) raised the question of an unbounded difference. [John W. Nicol, §4.1 and §7](https://arxiv.org/pdf/2608.30928) proved an unbounded ratio and asked about the growth of $A(q)$, giving $(q-1)^2+1\le A(q)\le2^q$ for $q\ge3$.

**Theorem.** For $k,n\ge0$ with $n^2<2^k$ there are distinct binary words $u,v$ of equal length such that
$$
\operatorname{nsep}(u,v)\le k+4,\qquad \operatorname{nsep}(v,u)>n.
$$
In particular for $q\ge4$,
$$
\left\lceil 2^{(q-4)/2}\right\rceil\le A(q)\le2^q .
$$
Indeed take $k=q-4$ and $n=\lceil 2^{k/2}\rceil-1$. For the upper bound, determinize a $q$-state separator using subsets and complement it. Thus $\log_2 A(q)=\Theta(q)$, already on two letters. The optimal exponential rate is open.

The proof uses the idea of preserving two computations from Nicol's reversal construction. We work with nondeterministic paths and only need containment of relations. The key point is that local preservation of **any two edges at once** suffices for global containment after taking suitable products and powers.

Three further arguments are available for review. [Permutation groups](PERMUTATIONS.md) raises the lower exponential rate to $H_2(1/4)=0.811278\ldots$ on paper. [A length-dependent bound](LENGTH.md) gives $\operatorname{sep}/\operatorname{nsep}=\Omega(\log L/\log\log L)$ in the worst case at every sufficiently large length $L$. For the deterministic reversal gap an [elementary construction](REVERSAL.md) reduces the sufficient length to $\exp(O(n\log\log n))$, and a [group argument](GROUPS.md) brings it to $\exp(O(n))$. These arguments await independent review.

## 1. A lemma on finite relations

Multiply relations on a finite set $V$ in reading order, so $xy$ means first $x$, then $y$. Let $P$ be a nonempty family closed under multiplication. Suppose that for each two edges of a relation $z$ (even the same edge twice), some member of $P$ contains both.

**Lemma.** There is an idempotent $e\in P$ and a positive integer $m$ such that
$$
f=(eze)^m,\qquad f^2=f,\qquad f\subseteq e.
$$

Every relation has an idempotent positive power, by eventual periodicity. Among the idempotents in $P$ choose $e$ minimizing the size of
$$
C_e=\{t\in P:et=te=t\}.
$$
Every $t\in C_e$ has a positive power equal to $e$. Indeed an idempotent power $d$ lies in $C_e$, so $C_d\subseteq C_e$. Minimality gives equality, whence $e\in C_d$ and $d=de=e$.

Choose $m$ making $f$ idempotent. Every two edges of $f$ occur together in some member of $C_e$. To see this, take two witnessing paths through $(eze)^m$ and replace each occurrence of $z$ by a member of $P$ realizing those two steps. The resulting product begins and ends with $e$.

Let $x\to y$ be an edge of $f$. It factors through a loop $a$ of $f$. Indeed, repeatedly factor the last edge on the way to $y$ into two edges using $f=f^2$. A vertex repeats and transitivity gives $x\to a$, $a\to a$, $a\to y$. Choose $s\in C_e$ containing $x\to a$ and $a\to a$, and $t\in C_e$ containing $a\to a$ and $a\to y$. Then $st$ contains **all four** of $x\to a$, $a\to a$, $a\to y$, $x\to y$. Every positive power of $st$ contains $x\to y$, and one such power is $e$. This proves the lemma.

## 2. A small binary detector

The $k+4$ states are $I,W,H,D$ and clocks $C_i$ for $0\le i<k$. The unique initial and accepting state is $I$. Empty cells below mean no transition.

| From | Input 0 | Input 1 |
|---|---|---|
| $I$ | $I$ | $W$ |
| $W$ | $I$ and, if $k>0$, $C_{k-1}$ | |
| $H$ | $H$ | $D$ |
| $D$ | $H$ | $I$ |
| $C_i$ | $C_{i-1}$ if $i>0$ | $C_i$ and, if $i=0$, $H$ |

Encode a data bit 0 by the word 0 and 1 by the word 10. For a $k$-bit vector $X$, let $L_X$ denote its encoding and $R_X$ the encoding of its bitwise complement followed by $k$ literal zeros.

Starting in $I$, after reading $L_X$ the possible states are $I$ and exactly the $C_i$ with $X_i=1$, indexing from zero. A branch starting the second half in $C_i$ reaches $H$ exactly when the data bit at position $i$ there is 1. Otherwise it dies. The final $k$ zeros remove any new clocks. Every data bit preserves $H$. Consequently

* $L_X R_X$ sends $I$ exactly to $I$ and $H$ exactly to $H$. Call any word with these two properties **quiet**.
* $L_X R_Y$ sends $I$ into $\{I,H\}$ and can reach $H$ if $X_i=1$ and $Y_i=0$ for some $i$.
* The marker 11 kills $I$ and sends $H$ exactly to $I$.

Call a nonempty word **good** if it sends $I$ exactly to $I$. These words are closed under concatenation and include 0.

## 3. Two paths and one simultaneous splice

Let $Z$ be a concatenation of $L_XR_X$ over all $2^k$ vectors, in any order. Set $z=Z11$, using 11 as a suffix. Since $Z$ is quiet, $z$ kills every path from $I$.

Consider the disjoint union of all binary transition systems on $n$ labeled states, with one copy for each choice of the two transition relations. A word $w$ induces a relation $[w]$ on this finite union. Let $P$ consist of the relations of all good words.

Choose any two edges of $[z]$ and fix a path witnessing each. At the cut between $L_X$ and $R_X$ record the two current states. Even when the paths lie in different systems, the pair has at most $n^2$ possibilities because each path stays in its own system. Two distinct vectors $X,Y$ therefore give the same pair of states. Interchange them if needed to have $X_i=1$, $Y_i=0$ somewhere.

Join the prefix through $L_X$ to the suffix starting with $R_Y$. The cuts need not be in chronological order. Both paths still work, since each pair of endpoints at its cut agrees. The new word has a quiet prefix, $L_XR_Y$, a quiet suffix and the marker. It is good. Thus $[z]$ satisfies the lemma.

## 4. Equal lengths

Take $e=[w]$ from the lemma for a good word $w$ and let $s=wzw$. With $m$ from the lemma, put
$$
u=w^{m|s|},\qquad v=s^{m|w|}.
$$
Both lengths equal $m|w||s|$. The small detector accepts $u$ and has no path on $v$ from $I$, so they are distinct. On the disjoint union,
$$
[v]=f^{|w|}=f\subseteq e=[u].
$$
Consequently every $n$-state NFA accepting $v$ accepts $u$, whatever its initial state and final set. Smaller machines embed by adding unused states. This proves the theorem.

## Verification and scope

[Gap/Theorem.lean](Gap/Theorem.lean) contains the main theorem `Gap.exponential`. It quantifies over actual lists of Boolean letters, a finite $k+4$ state set, and every competing finite state set of cardinality at most $n$. The finite relations lemma is [Gap/Absorb.lean](Gap/Absorb.lean). The transition table is in [Gap/Binary.lean](Gap/Binary.lean).

~~~sh
lake exe cache get
lake build Gap
lake env leanexport Gap -- Gap.exponential > gap.export
lake env leanchecker --from-export gap.export
~~~

The local build and kernel replay succeeded with only propositional extensionality, classical choice and quotient soundness. The formal proof establishes the two word witnesses existentially. It makes no useful claim about their length. This answers the polynomial versus exponential growth question in Nicol's paper. It leaves the precise order up to multiplicative constants, the length-dependent ratios and [Shallit's prize questions 3 and 4](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=24) unresolved.

**Priority check.** Searches for nondeterministic separation, exchanging the two words, $A(q)$, ordered identities in relation semigroups, AI proof claims and the [Davis repository](https://github.com/1337isnot1337/solved-conjectures) on December 12 did not locate this lower bound. The [December paper on deterministic word separation](https://arxiv.org/abs/2612.13417) concerns a different length-dependent upper bound. The literature check does not establish priority.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
