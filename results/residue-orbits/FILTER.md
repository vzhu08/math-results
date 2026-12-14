# Residue sets at squares and at prime multiples of squares

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed these deductions and the finite checks.

Use $A(n)$ and $U_j(P)=U_j(P,1)$ as in [the descent](SHIFTS.md).
The following are additional cases of
[Cherukupally, Conjecture 3.3](https://arxiv.org/pdf/2603.17434v2#page=5).
Take $n>2$.

**Squares.** For $n=x^2$, the only cases with a companion
besides $1,n-1$ are $n=12^2$ and $6214^2$. Their additional
companions are 55 and 114243 respectively. Indeed these are
the predecessors at $(P,j)=(3,6),(338,4)$ in the
[known square list](INDICES.md). The index 3 gives $P^2-1$,
which cannot be a square.

**Prime times a square.** Suppose $n=p y^2$ for a prime $p$.
Write $s$ for the least prime divisor of $n$. If $|A(n)|>3$
then all of the following hold.

1. $n\equiv3\bmod4$ and $s\ge47$.
2. If $n\equiv3\bmod8$ then $s\ge383$.
3. Define $J$ to consist of the primes $j\ge19$ with
   $j\equiv n\bmod32$ such that for every prime $q\mid n$
   either $j=q=p$ or $q\equiv\pm1\bmod 2j$. Then $|J|\ge2$
   unless $n=r^2(r^4-2)$ for some odd $r\ge3$. In the latter
   case $J$ must contain an index prime to $n$.

## Proof

A violation needs at least two different indices $j\ge3$ with
$n=U_j(P)$, since the parameter at a given index is unique by
[strict monotonicity](COUNTING.md). Index 3 is disjoint from
all later indices by the shift theorem. At least one index
is therefore at least 5.

By [Tzanakis and Voutier, Theorem 2.2](https://arxiv.org/pdf/2106.04523v4#page=4),
every such index requires $P\equiv2\bmod4$, and either
$(j,P,p)=(7,6,239)$ or $j\ge19$ is prime, $j\equiv3\bmod4$.
Only their unconditional implications are used. The value
$U_7(6)=40391$ is strictly between $U_4(34)$ and $U_4(35)$
and smaller than $U_{19}(3)$.

For the remaining primes $j$, $U_j$ is a polynomial in $P^2$.
Since $P^2\equiv4\bmod32$, we obtain $n\equiv U_j(2)=j\bmod32$.
In particular $n$ is odd. For any prime $q\mid n$ the rank of
$q$ is $j$. Thus either $j\mid q\pm1$, in which case
$2j\mid q\pm1$, or $j=q$ is a repeated-root prime. In the
latter case $v_q(n)=1$ by the [binomial calculation](INDICES.md),
so $q=p$. This proves the test defining $J$.

If index 4 occurs, then $n=R(R^2-2)$ for odd $R\ge3$. The two
factors are coprime and the second is nonsquare. Thus $R=r^2$,
so $n\equiv7\bmod8$. If $j\mid n$ for the other index then
$j\nmid r$ since $v_j(n)=1$. Every prime of $r$ is therefore
$\pm1\bmod j$, giving $r^4-2\equiv-1\bmod j$, a contradiction.
Hence $s\ge2j-1$ with $j\ge19$ and $j\equiv7\bmod8$, giving
$s\ge47$ by primality.

If index 4 is absent, at least two different primes in $J$ divide
$s(s^2-1)$ and are congruent modulo 32. For primes $s<383$
no two prime divisors of $s(s^2-1)$ that are at least 19 and
$3\bmod4$ agree modulo 32. This small check is included in
[check_filter.py](check_filter.py). At 383 the local obstruction
alone ends, since 191 and 383 agree. This proves all assertions.

These tests are necessary conditions. Passing them does not
give a collision. Even at fixed $p$, the effective finiteness
in [the index bound](INDICES.md) need not give a practical search.
