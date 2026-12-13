# Counting weird numbers of the form $2^k p q$

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This note uses the residue calculation from the [formalized bound](README.md). The enumeration, estimates and code here have not been formally verified. See [SIEVE.md](SIEVE.md) for the additional analytic arguments.

## An enumeration with $O(M\log M)$ candidates

Write $M=2^{k+1}-1$, as before. For fixed $k\ge1$, seek odd primes $p<q$ for which $2^k p q$ is weird. Use

$$
d=p-M,\quad a=M(p+1)-dq,\quad K=\lfloor a/p\rfloor,\quad J=\lfloor a/q\rfloor.
$$

Necessarily $2\le d<M$, and $a>M$. For each $0\le i\le J$ let $M+y_i$ be the residue of $a-iq$ modulo $p$, in $[0,p)$. All $y_i$ must lie in $(0,d)$. These conditions suffice as well. Indeed $a\le M(M+1)<pq$, so a representation of the excess by proper divisors can use no multiple of $pq$ and must have the form $iq+up+r$ with $0\le i,u,r\le M$. Such a representation contradicts the residue conditions.

For every admissible $d,K$ there is **only one possible $q$**, since

$$
y_0=(M-K)p-dq,\qquad 0<y_0<d.
$$

Consequently $q=\lfloor (M-K)p/d\rfloor$ and $y_0$ is the remainder. The following two branches suffice.

**When $J=0$.** We have $K<q/p<(M+1)/d$. Loop over $d$ and all nonnegative $K$ satisfying $Kd<M+1$. Test the candidate $q$ and the inequalities above, including $a<q$. This takes $O(M\log M)$ candidates by the harmonic sum.

**When $J\ge1$.** The progression from [Step 2](README.md) gives $q=mp+s$, $m\ge1$, with $J|s|\le d-2$, $y_i=y_0-is$, and

$$
b=K-mJ\in[0,m),\qquad z=M-md-K,\qquad zp=ds+y_0 .
$$

The last identity shows $z\ne0$, since $y_0$ is strictly between $0$ and $d$. Moreover

$$
M+d=p\le|z|p<d(|s|+1),
\qquad J M<d^2,\qquad
|z|<\frac{d^2/J+d}{M+d}.
$$

Also $m<M/d+1$. Indeed $mp=q-s<M(p+1)/d+d$ and $M/d+d<M+d=p$ for $d\ge2$. Hence $(m-1)^2J<M$. By the bound in the main proof, $J^2<M$. Define $D=M$ for $m=1$ and $D=\lfloor M/(m-1)\rfloor$ otherwise. Then $d\le D$. As the bound for $|z|$ increases with $d$, we may enumerate triples in the ranges

$$
1\le J<\sqrt M,\qquad 1\le m<1+\sqrt{M/J},\qquad
0< |z|\le\left\lfloor\frac{D^2/J+D}{M+D}\right\rfloor .
$$

In particular the bound for $|z|$ is at most $(M+1)/2<M$, so the numerator $M-z$ is positive. Integer division in the code implements the floor, including when the $D^2/J$ term is rounded down first.

Recover $d=\lfloor(M-z)/m\rfloor-J$ using $0\le b<m$, then $K=M-z-md$, then $p$ and $q$. Check primality and all defining ranges. To test the residues, it suffices to check $0<y_0,y_0-Js<d$ with $s=q-mp$. The intermediate values lie on the joining segment. A pair cannot be counted twice, since the residue difference $s$ and thus $m,z$ are uniquely determined.

For an accepted pair we have the useful sharper range

$$
|z|< \frac{2d^2}{MJ}\le \frac{8M}{m^2J},
$$

using $J<d$ and $d<2M/m$. The enumeration itself also has this order of magnitude, since $D\le2M/m$ and the loop on $m$ gives $J\le D$. Thus summing over $m,J$ gives $O(M\log M)$ candidate triples. This counts arithmetic tests before primality costs. It improves on enumerating the full two-dimensional region of excesses and factor pairs.

## Reproduction and results

[Count.cpp](Count.cpp) runs the two branches. For $k\le10$ it additionally scans the direct prime-pair region and checks every residue separately, then compares the full sorted lists. The program detects duplicate outputs and checks the stronger Iannucci bound on each accepted pair. It uses an ordinary sieve at small arguments. For larger ones the first seven prime bases in the strong probable-prime test are deterministic [below $341550071728321$](https://mathworld.wolfram.com/Rabin-MillerStrongPseudoprimeTest.html). The supported range $1\le k\le23$ has $q<M(M+3)/2$ below that cutoff.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Wconversion Count.cpp -o count
./count 1 23 > reproduced.csv
diff -u counts.csv reproduced.csv
```

All 16 counts visible in [OEIS A258333](https://oeis.org/A258333) agreed. The [full output](counts.csv) includes the number with $J=0$, maximum $J$, maximum excess, and one pair attaining that excess. The seven subsequent counts from this run are

| $k$ | Count | $J=0$ | Largest $J$ |
| ---: | ---: | ---: | ---: |
| 17 | 20,993 | 14,377 | 357 |
| 18 | 33,608 | 21,358 | 503 |
| 19 | 73,165 | 49,176 | 705 |
| 20 | 124,323 | 79,571 | 1,009 |
| 21 | 252,523 | 164,027 | 1,438 |
| 22 | 519,382 | 352,626 | 2,010 |
| 23 | 877,903 | 550,323 | 2,852 |

Searches for the joint values found no earlier online table containing them. This comparison is limited to the public listings located. These are finite computations and do not establish the infinitude conjecture.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
