# Upper bounds and odd barriers for prime factor counts

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Source ZIP](paper-source.zip)

A positive integer $n$ is a barrier for a prime factor count $f$ if $m+f(m)\le n$ for each positive $m<n$. [Erdős 413](https://www.erdosproblems.com/413) asks whether barriers are infinite for the distinct count $\omega$ and the multiplicity count $\Omega$. Both infinitude questions remain open here.

## A secondary term for interval counts

[Prior work](../../PRIOR-WORK.md#413-interval-count-with-a-secondary-term)

For either prime factor count, on any interval of $Y$ consecutive positive integers the fraction of barriers is at most $\exp(-L^2/4-(L/2)\log\log L+O(L))$ as $Y$ grows, with $L=\log\log Y$ and a uniform error.

## The eight odd barriers

[Prior work](../../PRIOR-WORK.md#413-exact-odd-list)

The odd barriers for the distinct count are exactly $1,3,5,9,17,33,65,129$.

## A proper power at the first predecessor

[Prior work](../../PRIOR-WORK.md#413-first-predecessor-restriction)

If a distinct-count barrier $n>290$ has $n-1=p^e$ with $p$ prime and $e>1$, then $e$ is an odd prime and $p$ is a Fermat prime.

## A square at the second predecessor

[Prior work](../../PRIOR-WORK.md#413-square-predecessor-lemma)

If $x>5$ is even and coprime to $15$, $x^2+1$ is prime, and $\omega(x^2-1)\le3$, then at least one of $x-1$ and $x+1$ is $3^u5^v$ for nonnegative integers $u,v$.

## An upper bound for nonordinary barriers

[Prior work](../../PRIOR-WORK.md#413-nonordinary-barrier-bound)

Call a barrier ordinary if $n-1=p$ and $n-2=2^a q$ for primes $p,q$, $q>2$, and $a\ge1$. For $L=\log\log X$, at most $X^{1/3}\exp(-L^2/4+O(L\log L))$ distinct-count barriers up to $X$ fail this condition.

## Counting late failures

[Prior work](../../PRIOR-WORK.md#413-late-failure-rate)

For $X=(100k)^k$, the number $D_k$ of later multiplicity failures in the paper's small-prime classes in $[X,2X]$ satisfies $D_k^{1/k}\to100$. Its definition leaves early primality unrestricted.

## A conditional route to infinitude

[Prior work](../../PRIOR-WORK.md#413-growing-prime-tuple-criterion)

If the count $T_k$ for the specified growing prime tuple satisfies $\limsup T_k^{1/k}>100$, barriers are infinite for both counts. The lower-bound hypothesis remains open.

## Verification

The [finite diagnostic](check.py) reproduces the listed checks. Independent AI reviewers assessed the written arguments. Lean verifies the odd list for the distinct count. Vincent Zhu directed the research. OpenAI Codex developed, tested and wrote the arguments and formalized the odd classification.
