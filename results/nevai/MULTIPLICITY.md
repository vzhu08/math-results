# Two families of shooting intervals

**Vincent Zhu** (research direction) · Version 1 · 16 December 2026 · AI-assisted proof

We believe this multiplicity bound is new, with moderate confidence.
See the [comparison](../../PRIOR-WORK.md#the-quartic-freud-recurrence).

This proves (2) of the [main theorem](README.md) for
$n=x_n(x_{n-1}+x_n+x_{n+1}-T)$ with $x_0=A>0$ and $x_n>0$ for $n\ge1$.
Write $N(A,-T)$ for the number of successful choices of $x_1$.

**Explicit bound.** Given an integer $m\ge1$, set

$$
 H=5A+\frac{m+1}{A},\qquad B=36(m+1)H\,3^{3m/2}.
$$

Whenever $T\ge128(m+1)^2B$ there are at least $2m+1$ positive solutions.

## The two trials for each index

For $j=0,\ldots,m$ let $p=j+1/2$ and $c=p/A$.

* In family $r=0$, take $x_1=c$. Its first exit will be at $3j+3$.
* In family $r=2$, prescribe $x_2=c$. This means choosing $x_1=b$
  as the positive root of $b-1/b=T-A-c$. Its first exit will be at
  $3j+5$.

To see the mechanism, for $n=r+3k$ put
$u_k=x_n,\ v_k=x_{n+1},\ L_k=x_{n+2}$. While the required denominators
are positive the recurrence gives

$$
 \begin{aligned}
 L_k&=T-u_k-v_k+(n+1)/v_k,\\
 u_{k+1}&=u_k-(n+1)/v_k+(n+2)/L_k,\\
 v_{k+1}&=v_k-(n+2)/L_k+(n+3)/u_{k+1}.
 \end{aligned}                                                \tag{1}
$$

Put $q_k=u_kv_k=p+r+2k+e_k$. Thus

$$
 \begin{aligned}
 u_{k+1}v_k &= j-k-1/2+e_k+(n+2)v_k/L_k,\\
 e_{k+1} &= e_k+(n+2)(v_k-u_{k+1})/L_k.                       \tag{2}
 \end{aligned}
$$

The first line decides when the next entry changes sign. In the
large-$T$ limit for fixed $j$, the product $q_k$ increases by two
each step until the exit. The following estimates allow $j$ to grow.

## Uniform estimates through the exit

Initially, for $r=0$ the pair is $A,c$ with $e_0=0$. For $r=2$
one has $T/2<b<T$, since $A+c\le H$, $T$ is large and $1/T<A+c$.
Here $u_0=c$, $v_0=A+2/c-1/b$ and $e_0=-c/b$.
In both families $0<u_0,v_0\le H$ and $|e_0|\le 2B/T$.

For $0\le k\le j$ we show

$$
 0<u_k\le H,\quad
 0<v_k\le H\prod_{i=1}^{k}\frac{j+2i+3}{j-i+1/4}\le B,\quad
 |e_k|\le(2+2k(3m+4))B/T<1/8.                               \tag{3}
$$

Here is the product bound. For $j\ge1$ each factor is greater than
one, so extend the product to $j$. The denominator is at least
$(j-1)!/4$. The numerator is at most nine times
$\prod_{i=1}^j(j+2i-1)$, since the ratio telescopes to
$(3j+1)(3j+3)/((j+1)(j+3))$. Pairing each factor $j+2i-1$
with $j+2i$ shows that their product over the smaller members is at
most $\sqrt{(3j)!/j!}$. Hence the full quotient is at most

$$
 36j\sqrt{\frac{(3j)!}{(j!)^3}}\le36j\,3^{3j/2},
$$

by the multinomial theorem. The empty product for $j=0$ also fits (3).

Suppose (3) holds at $k$. Then $L_k\ge T-2B\ge T/2>2B$ and
$(n+2)v_k/L_k\le 2(3m+4)B/T<1/8$. If $k=j$, the first line of
(2) is strictly negative, proving the promised exit.
If $k<j$ that same line is at least $j-k-3/4>0$. We have
$0<u_{k+1}\le u_k$ by (1), since $L_k>2v_k$. The second
line of (2) yields the stated bound on $|e_{k+1}|$.
In particular $q_{k+1}>0$ and

$$
 0<\frac{v_{k+1}}{v_k}
 =\frac{q_{k+1}}{u_{k+1}v_k}
 \le\frac{j+2(k+1)+3}{j-k-3/4}.
$$

This advances the product estimate and proves (3).

## Counting the solutions

As $j$ increases, the first family's $x_1$ increases strictly below
$T/2$ and the second family's $x_1$ decreases strictly above $T/2$.
Successive trials in either family have opposite exit parity, giving
$m$ disjoint open intervals in each family. One final interval lies
between the second family's $j=0$ trial and $x_1=T+1$, which exits
at 2. The parity lemma gives $2m+1$ distinct solutions.

For fixed $A$, the logarithm of the sufficient threshold is
$\frac32 m\log 3+O_A(\log(m+1))$. Take the largest $m$ whose
threshold does not exceed $T$. Bounding $\log T$ by the logarithm
of the next threshold gives (2). No sharp growth rate is asserted.
