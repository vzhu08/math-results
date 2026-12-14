# Output lengths for prime-generated streams with few recurrent states

**Vincent Zhu** · Research direction · Research note v1 · 14 December 2026

[Prime-generated streams](PRIMES.md) · [Companion index](../../COMPANIONS.md) · [Verification](CLOCKS.md)

Codex developed this written proof and the supporting Lean lemmas under
Vincent Zhu’s research direction. The main result is a proposed proof.

We believe the [switch criterion](../../PRIOR-WORK.md#prime-stream-clocks)
is new. It also leads to a [group criterion](NILPOTENT.md) and helps
settle the [three-state case](SWITCHES.md).

Use [Definition 49 and Conjecture 51](https://joerg.endrullis.de/assets/papers/streams-degrees-2011.pdf#page=30)
of Endrullis, Hendriks and Klop (2011), with the
[nonempty-set convention](https://joerg.endrullis.de/research/finite-state-transducers/).
For finite nonempty sets of primes $A,B$, put
$x_A(i)=\sum_{p\in A}v_p(i)\bmod 2$ for $i\ge1$. Suppose a deterministic
sequential machine sends $x_A$ to $x_B$. A transition may emit any finite
word, including the empty word.

**Result.** If the recurrent fiber has size at most two then $A=B$.
This includes every two-state machine, without a speed hypothesis.
A cycle condition below also works for arbitrarily large fibers.

We use [the December 12 prime-set result, §§1–4](https://github.com/vzhu08/math-results/blob/0703db23b8b26df85476008732b5b489dd2a1fb1/results/stream-extensions/PRIMES.md).
For a factor $u$ let $S(u)$ be the states reached immediately after
infinitely many occurrences. Put $r=\min_u|S(u)|$. Choose $R\ge1$ so
every length-$R$ factor contains a minimizer. Before letter $i$ use
the fiber $S_i$ determined by the previous $R$ letters. On every legal
word, one step bijects successive fibers of size $r$. Every member occurs
with any prescribed legal enlargement of the past and future. There is
a uniform bound on waiting for output. The sum of lengths from all $r$
states over $n$ steps is $\rho n+O(1)$ uniformly for a rational $\rho>0$.
If the actual run has length $\lambda n+O(1)$ for any $\lambda$, the
earlier result gives $A=B$. Thus we need only prove bounded discrepancy.

## Permutations from a change of one bit

Fix a prime $p\in A$. In a window $[-R,R]$ put the contribution of $p$
at nonzero $j$ equal to $v_p(j)\bmod 2$. For each other prime $q$ use
$v_q(z_q+j)\bmod 2$ for a $q$-adic integer $z_q$ avoiding the finitely
many zeros. Sum modulo two off the center, leaving the center free.
Each resulting context occurs with either central bit, by the Chinese
remainder theorem (CRT). For each bit $a$, reading positions $0$ through
$R$ gives a bijection $P_a$ between the same two fibers, with lengths
$w_a(s)$ from the common incoming states. Call $D=P_1^{-1}P_0$ the
permutation of this context.

**Cycle condition.** For each $0<d<r$, some context of some prime has
a permutation with no invariant $d$-element subset. Equivalently, $d$
cannot be written as a sum of a selection of that permutation's cycle
lengths. The contexts need not share a state labeling.

We prove bounded discrepancy if this condition holds, or if all the
permutations are identities. These alternatives exhaust $r\le2$.

## Reading an individual output position

Fix $b\in B$ and $N=b^k$. An output word of length $C N$ determines its
starting position modulo $N$, with $C$ independent of $k$. In §1 of the
earlier proof the distinguishing residue for a shift of valuation $j<k$
uses modulus $b^{j+2}$ times a constant from the other primes.
Consequently a state and the next $K N$ input letters determine the
next output position $f_i(s)$ modulo $N$. The state and the last
$K N$ input letters also determine it, by inverting the fiber bijections
and reading the last $C N$ output letters. Increase $K$ to cover $R$
extra past letters. Both descriptions agree by realization in the
actual run. These statements apply on any two-sided word all of whose
factors are legal. Along a trajectory, $f$ increases by the output length.

At a position $i$ divisible by $p^h>2KN+2R$ the $p$-contribution can
be switched at the center alone on this entire window by CRT. Indeed one
can choose an arbitrarily high valuation of either parity at the center,
retaining all other prime contributions. The incoming phases for the two
words agree by the past description. The outgoing phases after $R+1$
steps agree by the future description. Hence

$$
 f_i(s)-f_i(Ds)\equiv w_1(Ds)-w_0(s)\pmod N. \tag{1}
$$

For any fixed context of $p$ these locations occur with gaps $O(N)$.
Take the least such $h$ and prescribe the other primes by fixed finite
congruences yielding the context, then apply CRT. All estimates used
on the positive run can start arbitrarily far from its left endpoint.

## Identity case

If $D$ is always the identity, (1) for arbitrarily large $N$ gives
$w_1(s)=w_0(s)$ for each context. Truncate each prime's contribution to
zero at multiples of $p^H$ for a fixed $H$ with $p^H>4R+4$ for all $p$.
On changing the contributions one at a time the windows of length
$2R+1$ stay legal. Each prime has at most one free site there, whose
valuation parity one can prescribe independently. In particular each
change has one of the stated contexts. It preserves the ending state
and total length through the next $R$ letters for any incoming state
in the fiber. Subsequent states are therefore unchanged.

Start at a late cut in the recurrent run, with no free site in its
preceding $R$ letters. End at a cut with the same property. Such cuts
occur periodically, for example just before multiples of $\prod p^H$.
All changes in the interval have their whole affected block inside.
Thus lengths between these cuts are the same on the periodic truncation.
That run is eventually periodic in states and letters. Bounded gaps
between the cuts give the required linear schedule with bounded error.

## The cycle condition forces uniform frequencies

On the shift space of legal two-sided inputs the base invariant
probability is unique. It is given by independent uniform $p$-adic
coordinates $z_p$ with letters $\sum v_p(z_p+j)\bmod2$ at $j\in\mathbb Z$.
Zeros have probability zero. Indeed every finite factor has uniform
frequency by periodic truncation, whose error in length-$m$ factor
frequencies is at most $m\sum_{p\in A}p^{-H}$ in the limit. Bounds on
all long intervals of the original word pass to all legal words.
Finite coordinate congruences also show that translation by 1 on this
product of $p$-adic integers is ergodic.

Adjoin the current fiber state, advancing by the machine. This compact
extension has an invariant probability given by uniform fiber weights.
If it is not ergodic, pull a nontrivial invariant set back to the
$p$-adic product. Its sections $E(z)$ are transported by the machine
bijections and have constant size $0<d<r$ almost everywhere. Choose a
context ruling out $d$ by the cycle condition. Adding $p^h$ to just
$z_p$ gives $z'$. The probability that $E(z)\ne E(z')$ tends to zero,
since measurable finite-valued functions can be approximated in
probability by functions of finitely many residues.

In fact this probability stays bounded below. Require
$v_p(z_p)=h+1$ and the other coordinates in fixed cylinders giving the
chosen context. This has probability $c/p^h$ for a constant $c>0$.
The two words differ at zero and agree at all other positions of
absolute value less than $p^h$. The sections must differ at cut 0 or
at cut $R+1$, since agreement at both would give a $D$-invariant
$d$-set. The first difference propagates backwards and the second
forwards by the common bijections. Thus on this event there are at
least $p^h/3$ differing sections at shifts $|j|\le p^h/2$ for large $h$.
The translates of the event for $|j|<p^h/2$ are disjoint, since the
$p$-coordinate must be zero modulo $p^h$ at its center. Summing the
mismatch probabilities on these disjoint translates gives at least
$c/3$ (using the open interval throughout). This is a contradiction.

Every invariant probability projects to the unique base law and is
bounded by $r$ times the uniform-fiber law. Ergodicity therefore gives
uniqueness. The continuous one-step length has uniformly convergent
time averages, since any weak limit of growing interval averages of
point masses is invariant. For each fixed $L$, the difference in
lengths between any two trajectories on the same interval of at most
$LN$ steps is consequently $o(N)$, uniformly.

## From congruences to a real bound

At a sufficiently late cut take the next $LN$ steps, with $L$ large
enough to include an occurrence as in (1) of every required context.
Transport the permutations back to this cut by the intervening state
bijections. Their edges connect the whole fiber, since otherwise the
size of one component would be invariant for all the permutations.
By (1) and uniform sublinear differences, the initial phase differences
along each edge have integer representatives of size $o(N)$ modulo $N$.
Paths of length at most $r-1$ give the same conclusion for every pair.

Fix one large $N$ so these representatives have absolute value below
$N/4$ at every sufficiently late cut, and every single output has
length below $N/4$. Along any two trajectories the representatives
now change by exactly the difference of step lengths. The congruence
cannot hide a nonzero multiple of $N$. Telescoping gives bounded
differences on all intervals. The sum estimate from the earlier note
gives the actual rate $\rho/r$ with bounded error, as required.

## Boundary

The first cycle type left out is a three-state fiber with a transposition
and no three-cycle. A singleton is available in every permutation but
the singletons need not agree after transport. For a machine with three physical states,
[an additional argument](SWITCHES.md) handles this case. No assertion
about infinite sets or the unrestricted conjecture follows.
