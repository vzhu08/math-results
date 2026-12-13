# Iannucci's bound for weird numbers of the form $2^k p q$

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Lean.** The formal result is a corollary of earlier work by Yi Yu with further arguments. The counting and sieve notes are separate contributions.

[Results index](../../README.md) · [Verification](VERIFICATION.md) · [Counting weird numbers of the form $2^k p q$](COUNTING.md) · [Upper bounds for the count](SIEVE.md)

This concerns [Iannucci's 2015 conjecture (6), §3](https://arxiv.org/pdf/1504.02761#page=3). The two questions in [Erdős #470](https://www.erdosproblems.com/470) remain outside the conclusion. We neither exhibit an odd weird number nor prove infinitude of primitive weird numbers.

## Result

A number is *weird* if the sum of its proper positive divisors exceeds the number but no subset of those divisors has sum equal to it. Suppose $k\ge1$, $p<q$ are odd primes and $n=2^k p q$ is weird. Write

$$
M=2^{k+1}-1,\qquad a=\sigma(n)-2n,\qquad
d=p-M,\quad J=\lfloor a/q\rfloor .
$$

**Theorem.** We have

$$
M<a,\qquad 3a<M(M+3)<(M+1)(M+2).
$$

The last expression gives the conjectured upper bound after division by three. The intermediate integer inequality $(J+1)^2<d$ is implicit in [Yi Yu's AI-assisted December 2026 quadratic bound](https://zenodo.org/records/24721868), specifically (1), (4)–(6) and the case of negative $D$ there. The proof below gives a direct version of that step, then eliminates $q$ to reach Iannucci's conjecture.

## Proof

**Step 1.** Multiplicativity gives

$$
a=M(1+p+q)-pq=M(M+1)-(p-M)(q-M).
$$

If $p\le M$, the divisors $2^ip$ for $0\le i<k$ sum to $(2^k-1)p$, and the binary expansion of $p$ supplies the missing $p$ from $1,2,\ldots,2^k$ using powers of two. Multiplication by $q$ contradicts weirdness. Thus $p>M$. The excess $a$ cannot be a sum of distinct proper divisors, since its complement would sum to $n$. This gives $a>M$ by binary expansion. The displayed identity now implies $d<M$, while parity gives $d\ge2$.

For $0\le i\le J$ let $M+y_i$ be the least nonnegative residue of $a-iq$ modulo $p$. Then $0<y_i<d$. Indeed, a residue $\le M$ gives $a=iq+up+r$ with $0\le r\le M$ and $0\le i,u<M$ because $a<M(M+1)\le Mp$. Expand all three coefficients in binary, using the disjoint divisor lists with odd parts $q,p,1$. This contradicts the complement argument.

**Step 2.** We show $(J+1)^2<d$. For $J=0$ this follows from $d\ge2$. For $J\ge1$, the differences $y_i-y_{i+1}$ are congruent to $q$ modulo $p$ and lie in $[-(d-2),d-2]$. Since $p>2d$, they coincide. Denote their value by $s$, write $q=mp+s$, and put $K=\lfloor a/p\rfloor$. Then $m\ge1$ and

$$
y_i=y_0-is,\qquad J|s|\le d-2,\qquad
a-Jq=(K-mJ)p+M+y_J .
$$

Here $0\le a-Jq<q$ and $s<M+y_J<p$, so $b=K-mJ$ satisfies $0\le b<m$. Set $z=M-md-K$. Direct substitution yields

$$
p=(m+1)d+mJ+b+z,\qquad y_0=zp-ds.
$$

We prove $|s|\ge J+2$.

- If $s>0$, then $z\ge1$ and $p\ge(m+1)d$. As $y_0<d$, we get $s\ge(m+1)z$. As $y_J>0$, we get $zp>(d+J)s\ge(d+J)(m+1)z$. Thus $b+z>J$, giving $s\ge m+z\ge J+2$.
- If $s\le0$, then $z<0$ by $0<y_0<d$. Write $v=-z\ge1$, $c=-s$. Now $dc>vp>2dv$. If $c\le(m+1)v$ then $p<(m+1)d$ and $v>mJ+b\ge J$, hence $c\ge J+2$. Otherwise $c\ge(m+1)v+1$. The inequality $y_J=c(d+J)-vp<d$ forces $p>(m+1)(d+J)$, so $b-v>J$. Again $c\ge J+2$.

It follows that $d\ge J(J+2)+2=(J+1)^2+1$.

**Step 3.** Put $r=J+1$. Since $a<rq$ and $a+dq=M(M+d+1)$,

$$
(d+r)a<rM(M+d+1).
$$

To conclude $3a<M(M+3)$, it suffices to show

$$
M(d-2r)\ge3d(r-1).
$$

For $r=1$ this is immediate. For $r\ge4$, we have $d\ge r^2+1\ge5r-3$, and $M>d$ suffices. For $r=2,3$, the corresponding lower bounds on $d$ are $5,10$, and $M\ge15$ suffices in both cases. The remaining case has $M\le7$ since $M$ is one less than a power of two. With $d\ge5$ and $q\ge M+d+2$, we get $3a\le3M(M+1)-3d(d+2)<M(M+3)$ directly. ∎

## Prior work and scope

[Iannucci](https://www.iosrjournals.org/iosr-jm/papers/Vol11-issue3/Version-3/K0113386130.pdf#page=2) supplies the elementary criterion and states (6) as a conjecture. [Melfi](https://libra.unine.ch/server/api/core/bitstreams/9084975d-4950-470b-aa6e-4f3e564c2f4b/content#page=2) gives a conditional infinitude argument involving small prime gaps. The [first](https://zenodo.org/records/24701773) and [second](https://zenodo.org/records/24721868) recent AI-assisted papers both use the arithmetic progression of residues. The second proves $(J+1)(2J+3)\le M$ and attributes the research to a pipeline including Claude and GPT models. Both full sources were inspected. Their stated conclusions concern $a/q$ and relative abundance. Their arguments already provide the key input to Step 3. The present result should be described as a short corollary with a full formal proof. It is possible someone else has drawn that corollary.

The [AI-assisted OEIS proof](https://github.com/lefttosolve2/open-math-agents/pull/213233) concerns a finite comparison of counts for specific smaller primes. It does not prove this inequality. Additional searches by author, formula, prime pattern, and keywords in public web, arXiv, GitHub and AI indexes found no explicit earlier resolution of (6). This search cannot establish priority.

## Formal verification

The [main file](Iannucci.lean) uses Mathlib's own definition of `Nat.Weird`. [Divisors](Iannucci/Divisors.lean) handles Step 1, [Step](Iannucci/Step.lean) and [Residues](Iannucci/Residues.lean) handle Step 2, and [Bound](Iannucci/Bound.lean) handles Step 3. To reproduce the build with the pinned versions, run

```sh
lake exe cache get
lake build Iannucci
lake env leanexport Iannucci -- Iannucci.reduction Iannucci.quotient_sq Iannucci.strong Iannucci.conjecture_six > .lake/w.export
lake env leanchecker --from-export .lake/w.export
```

A fresh build succeeded and Lean's default kernel accepted the exported declarations. The axiom checks for the main claims list only `propext`, `Classical.choice` and `Quot.sound`.

The [counting note](COUNTING.md) develops a separate enumeration method using the same residues. The counting results are outside the Lean verification.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks and formalization. Prior results are credited where used.
