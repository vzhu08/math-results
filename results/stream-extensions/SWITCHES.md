# Missing primes, output positions and three-state machines

**Vincent Zhu** · Research direction · Research note v1 · 14 December 2026

[Prime-generated streams](PRIMES.md) · [Companion index](../../COMPANIONS.md) · [Verification](CLOCKS.md)

Codex developed this written proof and the supporting Lean lemmas under
Vincent Zhu’s research direction. The main result is a proposed proof.

We believe the [extension to three states and a power threshold via
missing primes](../../PRIOR-WORK.md#prime-stream-clocks) is new.
The [formal walk bound](CLOCKS.md) covers the finite counting step.

Use [Definition 49 and Conjecture 51](https://joerg.endrullis.de/assets/papers/streams-degrees-2011.pdf#page=30)
of Endrullis, Hendriks and Klop (2011), with finite nonempty prime sets.
Write $x_A(n)=\sum_{p\in A}v_p(n)\bmod 2$ for $n\ge1$. Suppose a
deterministic sequential finite-state machine on this input writes
$x_B$. Transitions may emit any finite word, including the empty word.

**Theorem.** Each of the following hypotheses implies $A=B$.

1. The machine has at most three states.
2. The recurrent fiber is the whole state set and the two letter
   permutations differ by a transposition.
3. For some real $\lambda$, lengths on all input intervals of size $n$
   are $\lambda n+o(n^{1/|A|})$ uniformly in the starting position.

We also give a test by linear equations on transition weights.
In (1) it matters that we count physical states. A machine with many
states can have three recurrent states at each cut and lie outside (1).

## Inputs and output phases

We use the [December 12 argument, §§1–4](https://github.com/vzhu08/math-results/blob/0703db23b8b26df85476008732b5b489dd2a1fb1/results/stream-extensions/PRIMES.md).
It gives $B\subseteq A$ and equality if the actual prefix lengths are
within bounded distance of a line. The recurrent fiber $S_i$ before
letter $i$ depends on the preceding $R$ letters and has a fixed size $r$.
Each step maps one fiber bijectively onto the next. After a finite prefix,
the actual run lies in the fibers. Every member at a cut occurs with any
legal finite past extension and continuation. Output waits are uniformly
bounded, and total length across the fiber over $n$ steps is $\rho n+O(1)$
for rational $\rho>0$. These facts apply on the two-sided hull, the words
whose finite factors occur in the input.

At each cut and for each state in its fiber, the next output position
has residues modulo all $N=b^k$ with $b\in B$. For fixed $b$ these
residues form a $b$-adic integer called the phase. It increases by the
length written. As in [the fiber argument](FIBERS.md#reading-an-individual-output-position),
the residue modulo $N$ can be read from the state and $K N$ letters of
past alone, or the state and $K N$ letters of future alone, for a fixed
$K$. The reason is that the CRT window distinguishing shifts with
$b$-valuation $j<k$ uses modulus at most a constant times $b^{j+2}$.
The common past can be read backwards by the fiber bijections.

## Small uniform errors are bounded

Let $a=|A|$ and suppose (3) holds. Realization of all fiber states
on the actual trajectory and the total length formula give
$\lambda=\rho/r$. Fix $b\in B$ and a large $N=b^k$. For each $p\in A$
choose the first power exceeding $2 K N+2R+10$. Let $Q$ be the product
of these powers times a denominator of $\lambda$. Thus $Q\asymp N^a$
and $N\mid\lambda Q$ since $b\in A$. Take a late starting cut at
a position congruent to 1 modulo $Q$. At it and at every $Q$ steps
thereafter the next $K N$ letters are identical, since all valuations
there are determined by the offsets $1,\ldots,KN$.

Let $e_j$ be the actual length on the first $jQ$ steps from that cut
minus $j\lambda Q$. This is an integer walk starting at zero. Its
residues modulo $N$ take at most as many values as there are machine
states, say $s$, by the future phase rule. Each step has size at most
$D=o(N)$ by uniformity. Fix $N$ with $sD<N$. The walk cannot exceed
$sD$. Otherwise the first crossings strictly above $iD$ for
$i=0,\ldots,s-1$ give $s$ different positive values at most $sD$,
hence $s$ different residues besides zero. Apply the same reasoning
to the negative walk. Since $Q$ is now fixed, the intervals between
these cuts introduce only bounded error. This proves (3).

## A dropped prime cannot make an output phase singular with positive probability

For each $p\in A$ give the input a $p$-adic coordinate $z_p$. Letter
$j\in\mathbb Z$ uses $v_p(z_p+j)$ in place of $v_p(j)$, with the
letter arbitrary at any site having a zero argument. CRT gives legal
words. Off a null set the product Haar law of the coordinates determines
all letters. Advancing one step adds 1 to every coordinate, an ergodic
rotation because the finite residue factors are cycles.

**Lemma.** Fix $p\in A$, $b\in B$ with $p\ne b$. Set $z_p=0$ and
take independent Haar coordinates at the other primes. At cut 0,
for any fixed $u\in\mathbb Z_b$, the probability that some incoming
state has $b$-phase $u$ is zero. The incoming phases do not depend
on the choice of central bit, by the past rule.

First work with all coordinates Haar distributed and adjoin a uniform
fiber state. The measure is invariant by bijectivity. By the pointwise
ergodic theorem the limiting output speeds exist almost surely,
simultaneously for the finitely many trajectories. Their multiset is
invariant on the base and hence almost surely constant. Write $\Lambda$
for the finite set of possible speeds. They are positive by bounded
waiting. No ergodicity of the state extension is required.

Put $P=p^h$. Even conditioned on $z_p=0\bmod P$, lengths over $mP$
steps divided by $mP$ approach $\Lambda$ in probability, simultaneously
over states, for each fixed positive integer $m$. To see this, if a
speed is more than $\epsilon$ from $\Lambda$, advance the starting
point by any $0\le j<c_\epsilon P$ and follow that trajectory.
The two endpoint changes cost at most $2j$ times the maximum step
length. For sufficiently small $0<c_\epsilon<1$ the new speed is still
more than $\epsilon/2$ from $\Lambda$. The translates of the bad set
are disjoint by their $p$-residues. Its conditional probability is
therefore bounded by a fixed multiple of the unconditional bad
probability at threshold $\epsilon/2$, which tends to zero.

Choose $N=b^k$ the largest power with $K N<P$. Pass to a subsequence
with $P/N\to\tau$ such that $m\lambda\tau$ is never an integer for
$\lambda\in\Lambda$ and any positive integer $m$. This is possible
by density of the irrational rotation with step $\log_b p$.

Suppose the probability in the lemma is $\eta>0$. Conditional on
$z_p=0\bmod P$, the past rule gives probability at least $\eta$ that
some incoming phase equals $u\bmod N$. Indeed the previous $KN$ letters
are unchanged from $z_p=0$ with the same other coordinates. The same
bound holds at each of $0,P,\ldots,(L-1)P$ by invariance of the
conditional distribution under shifting by $P$. Fix $L$ with
$L\eta>r$. The expected number of hits exceeds $r$, so with probability
bounded below some one of the $r$ trajectories has two hits (assign
each hit to one trajectory). Its length between them is a multiple
of $N$. But on an event of probability tending to one, every such
length divided by $N$ is arbitrarily close to some $m\lambda\tau$
with $1\le m<L$, by the conditional speed estimate and a finite
union bound. All these numbers have positive distance from the
integers. This contradiction proves the lemma.

## The two statistics at a switch

Assume now $p\in A\setminus B$. Take $z_p=0$ and change the central
bit only. Almost surely no incoming phase at any target prime is an
ordinary integer, by the lemma and countability. A phase vector of this
kind fixes the whole aligned output word: at every integer offset all
valuations are finite, so their parities are forced by sufficiently
large finite residues, using realization on the actual run. Thus a
common incoming state gives identical infinite outputs under either
bit. This last equality extends to every such pair of inputs by
finite-window continuity and CRT, including prescribed bits at other
singular sites. At a collision at zero use the free $p$-contribution
to choose the central bit.

Read a common block containing the changed site, with the same incoming
and outgoing fibers for both readings, and with endpoints where the
phases agree state by state (past at the start, future at the end).
For example use steps $0,\ldots,R$. Let $P_i$ be its state bijections
and let $D=P_1^{-1}P_0$. On every cycle of $D$, the two readings have
equal sums of lengths **and equal sums of numbers of ones**.

Indeed, join each incoming state to the two corresponding outgoing
states by edges of the given lengths. On a cycle, the alternating
sum of lengths is zero since it vanishes modulo every power of $b$.
We may therefore assign ordinary integer positions to the vertices
so each edge advances by its length. In a nonsingular realization
all words on these edges are segments of one common two-sided output
word at the assigned positions. Both readings use the same multiset
of starts and the same multiset of ends. Subtracting prefix counts
proves the second equality. The identity depends only on the finite
context, each such context having a positive-measure set of realizations
in the other coordinates. For a full fiber the single step at zero
itself suffices.

## A dimension test

Consider real transition weights $w(s,i)$ satisfying the cycle-sum
equalities for switches of the dropped prime $p$ in each of the finitely
many contexts above, using the total weights over the indicated block.
Take the quotient by constants and gradients $g(\delta_i s)-g(s)$,
which satisfy all these linear equations. If this quotient has dimension
at most one, dropping $p$ is impossible.

To see this, let $\ell$ be the output length weight, $v$ the number
of ones and $\mu$ the density of ones of $x_B$. Both $\ell$ and
$w=v-\mu\ell$ satisfy the equations. On every interval of $n$ steps
the sum of $w$ is $O((1+\log n)^{|B|})$, but its prefix sums on the
actual run are unbounded. We verify the elementary facts behind this
assertion below. Thus $w$ cannot be a constant plus a gradient.
Consequently $\ell$ is a multiple of $w$ plus a constant and a gradient.
The uniform polylogarithmic error meets (3). This is a contradiction.

For the discrepancy facts, replace the bits by signs
$u_B(t)=\prod_{q\in B}(-1)^{v_q(t)}$. Expand each factor as
$1+2\sum_{j\ge1}(-1)^j{\bf1}_{q^j\mid t}$. In an interval of length
$n$ truncate each at the first power exceeding $n$, changing at most
one site per prime. Each expanded divisor contributes a bounded
counting error. The product of the truncated means differs by $O(1/n)$
from $\prod_{q\in B}(q-1)/(q+1)=1-2\mu$. This proves the uniform bound.
If centered prefix sums were bounded, all interval sums after centering
would be bounded. Fix the phase at one $b\in B$ to read $1,\ldots,n$,
and average over the remaining coordinates. By CRT all these finite
words occur. This gives bounded centered sums $D(n)$ for the single
prime $b$, since the other mean factors are positive. But
$D(bm+r)=-D(m)+2r/(b+1)$ for $0\le r<b$, so $D(b^2m+1)=D(m)+2/(b+1)$.
Output cuts have bounded gaps and thus cannot avoid unbounded deviations.

## Three states

If the fiber is the entire state set, both letters are permutations
$P_0,P_1$. For a transposition $D=P_1^{-1}P_0$ the single-step
cycle equations give $s-1$ independent constraints on $2s$ weights,
one per disjoint cycle. The state action is transitive since all
states recur in one run. Gradients have dimension $s-1$ and nonzero
constants cannot be gradients. Thus the quotient has dimension one,
proving (2). In applying the test here use the single-step equations
instead of the longer blocks.

With at most three states, fibers of size one or two are covered by
[the earlier criterion](FIBERS.md). Otherwise the fiber contains all
three states. If $D$ is the identity the
letter permutations agree. If $D$ is a three-cycle the cycle condition
holds (the common suffix cancels). Both cases follow from the earlier
criterion. The remaining transposition is (2). This proves (1).

## Boundary and prior work

The unbounded sign discrepancy itself follows more generally from
[Klurman, Mangerel, Pohoata and Teräväinen](https://arxiv.org/abs/1911.06265).
The [October note, Theorem 8.3](https://joerg.endrullis.de/assets/research/transducer-degrees-note.pdf#page=14)
also settles several cases with morphic inputs. The proof above
does not require morphicity. A four-state permutation action with a
three-cycle and a fixed point at each switch can have two independent
weight directions. The dimension test alone then gives no contradiction.
The arbitrary-machine question remains open here.
