# A prime-set obstruction to finite-state transduction

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

Partial results on [Endrullis, Hendriks and Klop, *Degrees of Streams*, Conjecture 51](https://joerg.endrullis.de/assets/papers/streams-degrees-2011.pdf#page=30). See also the [authors' list of open problems](https://joerg.endrullis.de/research/finite-state-transducers/).

For a finite nonempty set $A$ of primes put $x_A(t)=\sum_{p\in A}v_p(t)\bmod2$ for $t=1,2,\ldots$. Suppose a deterministic sequential transducer $M$ sends $x_A$ to $x_B$, for $B$ another finite nonempty set of primes. Each transition can write any finite binary word, including the empty word.

**Claims.**

* Necessarily $B\subseteq A$. Thus incomparable finite sets give incomparable degrees, and two finite sets give the same degree only if they are equal.
* Suppose the output length after $t$ inputs is $\lambda t+O(1)$, with any fixed real $\lambda$. Then $B=A$. This includes synchronous machines. It also includes machines with a synchronizing word occurring in the input, as proved below.

**Follow-up, 14 December 2026.** The [cycle test](FIBERS.md), [group argument](NILPOTENT.md) and [three-state proof](SWITCHES.md) exclude further machines. The [power threshold](SWITCHES.md#small-uniform-errors-are-bounded) weakens the discrepancy assumption. Strict inclusion with large discrepancy remains unresolved here for arbitrary machines. These results concern finite sets.

## 1. Finite windows and positions

Every finite factor of $x_A$ recurs with bounded gaps. For any occurrence, choose a power of each $p\in A$ exceeding every $p$-part of the integers in the occurrence. Translating by the product of the powers preserves the entire word.

For each $p\in A$ a sufficiently long window determines its starting position modulo $p^k$, for every fixed $k$. Indeed, take two starting positions at positive distance $s$ with $v_p(s)=j<k$. In the first window choose an integer $t$ with $v_p(t)=j+1$, so $v_p(t+s)=j$. For every other odd prime $q\in A$ avoid $0,-s$ modulo $q$ at $t$. If $2\in A$ is one of the other primes, take $t$ odd when $s$ is even and $t=4\bmod8$ when $s$ is odd. Then the two 2-adic valuations have equal parity. By the Chinese remainder theorem there is such a $t$ within a distance bounded in terms of $A,k$, independently of $s$. The corresponding symbols differ. We may use this observation for $B$ as well.

## 2. The recurrent machine states

Number cuts just before input letters. The actual state at each cut is determined by the initial state and the preceding input. All windows below are taken far enough into the word that they exist.

For a factor $u$, let $S(u)$ be the set of states seen immediately after infinitely many occurrences of $u$. Choose a factor $w$ minimizing $|S(w)|=r$. If $uv$ occurs, then $S(uv)\subseteq\delta_v(S(u))$, where $\delta_v$ is the state map of $v$. Prepending a word to a factor can only shrink its state set. Consequently every factor containing $w$ has precisely $r$ states. The state map across any continuation of such a factor is bijective on these sets. Moreover **each of its ending states occurs infinitely often with any prescribed admissible finite continuation**. This follows because all $r$ states at the far end must have a preimage among the $r$ states before the continuation.

Take $R$ so large that every factor of length $R$ contains $w$. At cut $i$ put $S_i=S(x_A[i-R,i))$. Enlarging the past leaves this set unchanged. The next input letter maps $S_i$ bijectively to $S_{i+1}$. After finitely many exceptions the actual state lies in $S_i$, since there are only finitely many length-$R$ factors and states. The same reasoning applies to an enlarged machine, for instance one carrying a residue counter.

There is a uniform bound on how many input letters any state in $S_i$ can read along this input before writing something. To see it, start with the factor $w$ and choose a state after it. There is a finite continuation on which that state writes something, by recurrence of the state in the actual run and infinitude of the output. Extend this factor further to make another of the original states write something, if needed. The state still occurs at the end of the extended factor by bijectivity, so the process finishes after at most $r$ choices. This one factor recurs with bounded gaps. Every finite continuation from any recurrent state also occurs in the actual run, so the output produced is a factor of $x_B$.

## 3. An integer-valued function of a window

For a cut $i$ let $L_i$ be the sum of the lengths written on the next input letter over all states in $S_i$. This is a nonnegative integer function of a fixed window about $i$.

For any $b\in B$ and any $k\ge1$, there is a function $\Phi_k$ of another finite window, with values modulo $b^k$, satisfying on the tail
$$
L_i=\Phi_k(i+1)-\Phi_k(i)\pmod{b^k}. \tag{1}
$$
For each state in $S_i$ look at enough future output to determine the starting position in $x_B$ modulo $b^k$ by §1. The input window needed is uniformly bounded for fixed $k$ by §2. Sum these residues over the states to get $\Phi_k(i)$. Across one step each output position advances by the number of letters written from its state. Bijectivity at the next cut gives (1). All this uses only identities on finite factors.

### Local changes have zero total cost

Choose $r_0\ge1$ such that $L_i$ uses only $[i-r_0,i+r_0]$. Take $H$ so large that $p^H>4r_0+1$ for every $p\in A$. Replace the contribution of prime $p$ to the bit at $i$ by 0 whenever $p^H\mid i$, otherwise leaving it untouched. The resulting truncated input has period $P=\prod_{p\in A}p^H$. Any intermediate choice of the replaced contributions, even independent bits at every such site, gives only legal input windows of length at most $4r_0+1$. In a given window each prime has at most one undetermined site. For that prime choose the shift modulo $p^{H+2}$ to give that site valuation exactly $H$ or $H+1$ as needed, keeping all other valuations unchanged. The choices combine by the Chinese remainder theorem.

Change just one such contribution, at a site $j$ for prime $p$. The total change in $\sum_{i=j-r_0}^{j+r_0}L_i$ is zero. Here is the reason that legality of short windows suffices, even though the radius of $\Phi_k$ may be much larger. Realize the two local configurations on $[j-2r_0,j+2r_0]$ as two **arbitrarily long** legal words differing only at the center. For prime $p$ put the center at an exact valuation so large that the modulus exceeds the entire long window. Use opposite parities for the two realizations. The other sites then have identical $p$-valuations in both words. For each other prime choose a common congruence realizing its prescribed short configuration, refining it so that every valuation throughout the long window is fixed. These finitely many choices are compatible by the Chinese remainder theorem and give arbitrarily late occurrences.

Take the long window large enough that the endpoint windows of $\Phi_k$ used in summing (1) lie entirely outside the changed site. The sums of $L_i$ on these long intervals agree modulo $b^k$. Only $i$ within $r_0$ of the center contribute any change. The integer difference, depending just on the prescribed short windows, is therefore divisible by every $b^k$ and is zero.

### Consequences of truncating

Let $\bar L_i$ denote the same local function evaluated on the periodic truncation. On any long interval the sums of $L_i$ and $\bar L_i$ differ by $O(1)$, uniformly in its length. Make the changes one at a time in the interval and its $r_0$-neighborhood. Every change whose entire affected set lies inside the interval costs zero by the preceding argument. There are only boundedly many other changes. It follows that
$$
\sum_{i=m}^{m+n-1} L_i=\rho n+O(1),\qquad
\rho=P^{-1}\sum_{i=1}^P\bar L_i>0 . \tag{2}
$$
Positivity follows from the bounded waiting time in §2.

In fact for any $k$ we can arrange an **exact** sum over a return interval of length $Q$, where $P\mid Q$ and all prime factors of $Q$ are in $A$. Fix a sufficiently late starting cut $m$. Choose $Q$ a product of powers of $p\in A$ so large that all individual valuations in a neighborhood of $m$ are preserved by translation by $Q$. The neighborhood includes the window for $\Phi_k$ and at least $2r_0$ sites on both sides.

The local changes in passing to the truncation have identical boundary data at the two ends. More explicitly, change sites in increasing order and primes at the same site in a fixed order. The cost of a change at $j$ is supported within $r_0$ of $j$ and depends on the original contributions within $2r_0$ of $j$. For the boundary changes within $r_0$ of $m$ and $m+Q$ we choose the preserved neighborhood of radius at least $3r_0+2$. Their effects on corresponding translates match, and the two portions inside the interval are complementary parts of the zero total cost. Equivalently one can do the changes on a circle of length $Q$ by identifying the matching end neighborhoods. Thus the sum on $[m,m+Q)$ is exactly $\rho Q$.

Equation (1) now shows that $b^k$ divides $\rho Q$. If $b\notin A$, the $b$-adic valuation of this nonzero integer is fixed by the rational $\rho$, contradicting arbitrarily large $k$. This proves $B\subseteq A$.

## 4. Bounded discrepancy excludes proper inclusion

Suppose the number of output letters after $t$ input symbols is $\lambda t+O(1)$. The rate is positive by bounded waiting. For any recurrent state and any factor of length $n$ starting there, the amount written is $\lambda n+O(1)$ uniformly, by realizing it in the actual run and subtracting two prefix bounds. By bijectivity the sum over $r$ states is the left side of (2). Hence $\lambda=\rho/r$ is rational. In particular if $r=1$, equation (2) already gives bounded discrepancy. An occurring synchronizing word implies $r=1$.

Write $\lambda=a/d$ with positive integers $a,d$. Enlarge the machine state by the cut position modulo $d$ and by the bounded integer
$$
d\cdot(\text{output already written})-a\cdot(\text{input already read}).
$$
Transitions off the actual trajectory can be completed arbitrarily. By §2 the set of possible enlarged states stabilizes on fixed past windows. At the cut immediately before input $dn$, the output symbol at position $an$ is within bounded distance of the current output position. Include a sufficiently long fixed suffix of the past output in the enlarged state as well. Then a fixed input neighborhood and the enlarged state determine $x_B(an)$, using bounded waiting to read ahead.

Assume $B\subsetneq A$. Take $p\in A\setminus B$ and $b\in B$. Choose two arbitrarily large integers $n,n'$ with high valuations at all primes in $A$. Increase the valuations at exactly $p,b$ by one from $n$ to $n'$ while keeping the others unchanged. For example take $n=(\prod_{q\in A}q)^j$ and $n'=pbn$ for large $j$. The input neighborhoods at $dn,dn'$ agree to any prescribed fixed radius for large $j$. At the center two parities change, and at nonzero offsets all valuations are fixed by the offsets themselves.

Consequently the same enlarged state can be realized with either neighborhood, even if we now extend those neighborhoods separately to much longer legal windows. Choose those extensions from the actual positions so long that the center residue modulo $d$ and the valuations of $an$ at all $q\in B$ are forced in the first one, and similarly for $an'$ in the second. Indeed §1 fixes the center modulo arbitrarily high powers of $q\in A$. The residue modulo $d$ follows from the enlarged state, and at a center $i=dm$ we have $v_q(am)=v_q(i)+v_q(a)-v_q(d)$. Thus any late realization of the first extension with that state must give $x_B(an)$, and of the second must give $x_B(an')$. These two bits differ. The bounded-neighborhood rule gives the same bit in both, a contradiction.

**Limit.** Equation (2) controls a sum over states. With more than one recurrent state it does not by itself control the output schedule on the actual run. No argument for that last step is assumed.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
