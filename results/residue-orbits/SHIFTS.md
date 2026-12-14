# Two shifted-square exclusions in the simultaneous residue problem

**Vincent Zhu** · Research direction · 14 December 2026

AI assistance from GPT-6.3 Astra for discovery, source checks, proof,
finite tests and formalization.

For $n>1$ let

$$
A(n)=\{1\le a<n:\ n\mid a^2-1,\ a\mid n^2-1\}.
$$

Cherukupally's [Conjecture 3.3](https://arxiv.org/pdf/2603.17434v2#page=5)
asks whether $|A(n)|\le3$. Section 5 gives the twin-prime case
$n=p(p+2)$ and separates polynomials of degrees 2 and 3.
Here we separate degree 2 from **all** higher degrees. For all
integers $x\ge3$,

$$
A(x^2-1)=\{1,x,x^2-2\},\qquad A(x^2+1)=\{1,x^2\}.
$$

This gives infinitely many three-element sets without any prime
hypothesis. The general conjecture remains open.

## Recurrences and reduction

Write $U_0=0$, $U_1=1$, $U_{m+2}=P U_{m+1}-U_m$ for $P\ge3$,
and put $V_m=2U_{m+1}-P U_m$. We write the parameter when needed.
Thus $G_i(P)=U_{i+1}(P)$ in the source's notation.

For $n>2$ its nontrivial companions $a$ correspond bijectively to
representations $n=U_m(P)$, $P\ge3$, $m\ge3$, with $a=U_{m-1}(P)$.
Indeed, $\gcd(a,n)=1$, so

$$
n^2+a^2-Pna=1
$$

for an integer $P$, which exceeds 2 since $n-a\ge2$. For $a>1$
the replacement $(n,a)\mapsto(a,Pa-n)$ preserves this equation
with $0<Pa-n=(a^2-1)/n<a$. It ends at $(P,1)$. Conversely, the
recurrence preserves the equation, grows strictly with successive
ratios greater than $P-1$ starting from $U_1$, and recovers both
divisibilities. This is the descent of Lemma 3.1.

**Shift theorem.** For $P\ge3$ and $m\ge4$, neither $U_m+1$ nor
$U_m-1$ is a square. Since $U_3=P^2-1$, and $P^2-2$ lies strictly
between consecutive squares, this proves both formulas.

## Two inputs

We record the exact consequences needed, including the exceptional
coefficients.

1. If $(P+2)d^2-(P-2)y^4=4$ for integers $d,y$, then $y^2\le P+1$.
2. For $Q=P^2-2$, if $a^2+b^2-Qab=1$ for integers $a,b$ and $a$
   is a square, then $a\le1$.

For the first, take absolute values. A zero coordinate is impossible.
The quadratic equation obtained by replacing $y^4$ by $z^2$ has
least positive solution $(1,1)$. All coefficient products below
are nonsquares because $P^2-4$ lies strictly between $(P-1)^2$
and $P^2$.

- For odd $P$, [Luo and Yuan, Theorem 1.1(ii)](https://www.impan.pl/shop/en/publication/transaction/download/product/82139#page=3)
  applies to the odd coprime coefficients $P+2,P-2$. The exceptional
  second-power option requires first coefficient 1. Cubing
  $(\sqrt{P+2}+\sqrt{P-2})/2$ gives the third pair $(P-1,P+1)$
  in their normalization, hence only $y^2=1$ or $P+1$.
- If $4\mid P$, divide by 2. The coefficients are odd. By
  [Ljunggren, Theorems I and II as given in Appendix B of Tzanakis and Voutier](https://arxiv.org/pdf/2106.04523v4#page=25),
  there are at most two positive solutions, and at most one if
  $2(P-2)/2+3=P+1$ is nonsquare. When $P+1$ is a square,
  $(d,y)=(P-1,\sqrt{P+1})$ supplies the second.
- If $P\equiv2\bmod4$, divide by 4 to obtain
  $Ad^2-(A-1)y^4=1$, $A=(P+2)/4>1$. For nonsquare $A$ use
  Ljunggren's Theorem I. If $A=c^2$, set $D=c^2-1$. The fundamental
  positive unit for $X^2-DZ^2=1$ has coordinates $(c,1)$. By
  [Tzanakis and Voutier, Lemma 4.5](https://arxiv.org/pdf/2106.04523v4#page=9),
  any second positive solution with $Z=y^2$ comes from its second or
  fourth power. Those have first coordinates $2c^2-1$ and
  $8c^4-8c^2+1$, neither divisible by $c$, whereas $X=cd$.

For the second input suppose $a>1$. Necessarily $b>0$ and $a\ne b$.
The same descent after ordering the pair shows $a=U_j(Q)$ with
$j\ge2$. Here $Q\ge7$. Both $Q$ and $Q^2-1$ are nonsquares.
[Mignotte and Pethő, main theorem](https://www.numdam.org/item/JTNB_1993__5_2_333_0.pdf#page=2)
excludes a square for $j>3$ except at $(Q,j)=(338,4)$, which would
require $P^2=340$.

## Proof of the shift theorem

Use $U_i^2+U_{i+1}^2-PU_iU_{i+1}=1$. Consecutive terms are
coprime and, modulo $P$, the even terms vanish and the odd ones
alternate $1,-1$. The doubling rules

$$
U_{2k}=U_kV_k,\quad U_{2k+1}=U_{k+1}^2-U_k^2,\quad
V_{2k}=V_k^2-2
$$

follow from the recurrence by induction. Also $V_k\ge3$ for $k\ge1$.

**Even index $m=2k$, $k\ge2$.** Put $F_i=U_{i+1}+U_i$ and
$D_i=U_{i+1}-U_i$. Then

$$
U_{2k}+1=F_kD_{k-1},\qquad U_{2k}-1=F_{k-1}D_k.
$$

Each displayed product is coprime. The two factors add or subtract
to $P U_k$, and the sum factor is coprime to both $P$ and $U_k$.
But $(P+2)D_i^2-(P-2)F_i^2=4$, so the first input rules out a
square $F_i$ for $i\ge2$, since $F_i>P+1$. In the remaining
minus case $k=2$, the factor $D_2=P^2-P-1$ lies strictly between
$(P-1)^2$ and $P^2$.

**Odd index $m=2k+1$, $k\ge2$.** Now

$$
U_{2k+1}+1=U_{k+1}V_k,\qquad U_{2k+1}-1=U_k V_{k+1}.
$$

Write the product as $U_i V_j$ with $|i-j|=1$. Since
$V_j=\pm(2U_i-P U_j)$, the gcd is $\gcd(U_i,P)$.

- If $i$ is odd the gcd is 1, and $V_j=V_{j/2}^2-2$ is nonsquare.
- If $i$ is even the gcd is $P$. Put $U_i=Pa$, $U_j=b$. After
  removing $P^2$ the two factors are coprime. The invariant gives
  $a^2+(b-a)^2-(P^2-2)a(b-a)=1$. The second input rules out a
  square $a$ for $i>2$. For $i=2$ one has $j=3$, and
  $V_3/P=P^2-3$ lies strictly between $(P-1)^2$ and $P^2$.

In each case a square product would force a nonsquare factor to
be a square. This completes the proof.

## Source and test notes

The positive quartic is also treated in
[He, Pink, Pintér and Togbé, §3.2](https://web.math.pmf.unizg.hr/glasnik/48.2/48%282%29-05.pdf#page=6).
We invoke the ingredients above directly. In a different case,
$\mu=1$, their printed Lemma 2.1 and Theorem 1.2 lists miss
$(c,X,Y)=(3,55,12),(3,377,12)$. Both are primitive and satisfy
$X^2-3XY^2+Y^4=1$. These are the neighbors of $U_6(3)=144$.
No part of our argument assumes that broader list.

Run `python3 check_shifts.py` with Python 3.8 or newer. It checks
50,000 terms, 597 whole residue sets by direct divisibility, both
exceptional square terms and the two omitted triples. These are
finite tests separate from the proof.

We believe the exclusion of both shifts at all indices from four
on, for this parameter family, is new. See the [prior work](../../PRIOR-WORK.md#shifted-lucas-terms)
and the [formal checks](README.md#verification).
