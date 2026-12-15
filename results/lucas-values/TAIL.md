# A square sieve for the fifth-term tail

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed the argument, comparison and checks.

Write $L_5(N;H)$ for the [Lucas values](COUNT.md) at index five
restricted to $1\le A\le H$. The second parameter is unrestricted.
For $N^{1/3}\le H\le \exp(N^{1/6})$ we obtain

$$
|L_5(N;H)|=\tfrac12 V_5 N^{3/4}
+O_\epsilon\left(N^{2/3+\epsilon}+
N^{1/2}(\log(2H))^{3/2}\sqrt{\log N}\right).
\tag{1}
$$

Thus for any fixed $\eta<1/6$, $\eta>0$, the asymptotic holds
with a power saving up to $H=\exp(N^\eta)$. Adding **all**
higher Lucas terms costs $O(N^{3/5})$ by [the union theorem](COUNT.md).
The last paragraph explains how the [external abc estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60)
would remove the cutoff. The sieve alone uses the stated height restriction.

## A linear square sieve with large coefficients

**Lemma.** Let $K$ be sufficiently large, $\log K\le M\le K^{2/5}$.
Let $C,D$ be coprime integers and $K<\max(|C|,|D|)\le e^M$.
Then

$$
\#\{(a,b)\in[-K,K]^2\cap\mathbb Z^2:
  Ca+Db\text{ is a positive square}\}\ll K\sqrt{M\log K}.
\tag{2}
$$

Use [Heath-Brown's square sieve](https://ora.ox.ac.uk/objects/uuid%3A4d2b6b75-64f4-4c6a-ad4d-b931628aa2d7).
We include the argument, as the dependence on the logarithmic
coefficient height is important here. Put

$$
P=\frac{K}{10}\sqrt{\frac{\log K}{M}},\qquad
R=\frac{2P^2}{K}<P,
$$

and take the primes $\mathcal P$ in $(P,2P]$. Their number
$J$ is comparable to $P/\log K$ by the prime number theorem.
At a positive square value $L=Ca+Db$ in the box, at most
$O(M/\log K)=o(J)$ of these primes divide $L$, by its size.
Thus $\sum_{p\in\mathcal P}(\frac{L}{p})\ge J/2$ for large $K$.

Use the weight
$w(x)=(\sin(\pi x/(2K))/(\pi x/(2K)))^2$, continued at zero.
It is bounded below by $4/\pi^2$ on $[-K,K]$, and

$$
\sum_{a\in\mathbb Z}w(a)e^{2\pi i a t}
=2K(1-2K\|t\|)_+,
$$

where $\|t\|$ is distance to the nearest integer. This follows
by convolving the indicator of the centered interval of length
$1/(2K)$ on the circle with itself and scaling by $(2K)^2$.
Bound the desired count by a constant times

$$
J^{-2}\sum_{a,b\in\mathbb Z}w(a)w(b)
 \left(\sum_{p\in\mathcal P}\left(\frac{Ca+Db}{p}\right)\right)^2.
\tag{3}
$$

The diagonal terms cost $O(K^2/J)$. For distinct primes $p,r$
put $q=pr$. The product character is primitive modulo $q$.
In its additive Fourier expansion only unit frequencies $j$
occur, each with coefficient of modulus $q^{-1/2}$ by the
quadratic Gauss sum at the two primes. For each surviving
frequency, both coordinates of $(jC,jD)$ modulo $q$ must have
representatives in $[-q/(2K),q/(2K)]$. Write $h=(h_1,h_2)$
for these representatives. They determine $j$ since $C,D$
are coprime. In particular $h\ne0$ and

$$
\|h\|_\infty\le R,\qquad q\mid C h_2-D h_1.
$$

For each nonzero $h$ in this box let $r(h)$ count the primes
of $\mathcal P$ dividing this determinant. The off-diagonal
part of (3) is bounded in absolute value by a constant times

$$
\frac{K^2}{P J^2}\sum_{0<\|h\|_\infty\le R} r(h)^2.
\tag{4}
$$

We claim the sum is $O(MR^2/(\log K)^2)$. Write $h=\ell v$
with $\ell\ge1$ and $v$ primitive. Then $r(h)=r(v)$ since
$\ell<P$. The determinant is nonzero because a parallel
primitive vector would have norm greater than $K$. Its size
gives $r(v)\ll M/\log K$. In the range
$L/2<\|v\|_\infty\le L$ we also have

$$
\sum_v r(v)\ll (L^2+P)/\log K.
$$

Indeed for a given prime any two relevant vectors have determinant
divisible by the prime, since $(C,D)$ is nonzero modulo it.
Modulo opposite directions, two distinct primitive vectors
therefore have angular separation at least a constant times
$P/L^2$. Count both signs to get $O(1+L^2/P)$ per prime.

Combining the two estimates and allowing $R/L$ times a constant
for the possible multiples, this range contributes at most

$$
\ll\frac{R}{L(\log K)^2}
  \min\{M^2 L^2,\ M(L^2+P)\}.
$$

Sum dyadically, switching bounds at $L=\sqrt{P/M}$. We obtain

$$
\ll\frac{MR^2+R M^{3/2}\sqrt P}{(\log K)^2}
\ll\frac{MR^2}{(\log K)^2},
$$

since $\sqrt{MP}/R\ll M^{5/4}/(K^{1/2}(\log K)^{3/4})\ll1$.
Now (4) costs $O(MP)$, and (3) is
$O(K^2(\log K)/P+MP)$ as required.

## Normalizing the Pell equation

More generally fix a binary quadratic form

$$
G(X,Y)=a_0 X^2+b_0 XY+c_0Y^2,\qquad
c_0\ne0,\quad \Delta=b_0^2-4a_0c_0\ne0
$$

with integer coefficients. For $N^{1/3}<A\le H$, consider

$$
0< |G(A^2,B)|\le N,\qquad
x=|2c_0 B+b_0 A^2|,\qquad
0<|x^2-\Delta A^4|\le4|c_0| N .
\tag{5}
$$

We bound the number of such input pairs by the error in (1),
allowing dependence on the form. If $\Delta<0$ this range is
empty for large $N$. If $\Delta>0$ is square then (5) forces
$A\ll\sqrt N$ by factoring the nonzero difference. For each
$A$, the length bound around $\sqrt\Delta A^2$ gives
$O(1+N/A^2)$ choices, sufficient on summing.

Otherwise take a fixed unit $\varepsilon>1$ of norm one in
$\mathbb Z[\sqrt\Delta]$. Since $x+\sqrt\Delta A^2\asymp A^2$,
there is a unique integer $m\ge0$ for which

$$
a+b\sqrt\Delta=\varepsilon^{-m}(x+\sqrt\Delta A^2)
  \in[\sqrt N,\varepsilon\sqrt N).
$$

The conjugate has absolute value at most $4|c_0|\sqrt N$.
Thus $a,b$ are integers bounded in modulus by $K=C_G\sqrt N$
for a fixed sufficiently large $C_G$. Put
$\varepsilon^m=D_m+C_m\sqrt\Delta$, giving

$$
C_m a+D_m b=A^2,\qquad
\gcd(C_m,D_m)=1,\qquad
W=\max(C_m,D_m)\asymp A^2/\sqrt N\gg N^{1/6}.
$$

The assignment at a given $m$ is at most two-to-one, from the
sign inside the absolute value defining $x$.

When $W\le K$ there are $O(\sqrt{KW})$ possible positive
squares and $O(1+K/W)$ pairs per square, since the integral
solutions for each square progress by $(D_m,-C_m)$.
This costs $O(N^{2/3})$ at each of $O(\log N)$ exponents.
When $W>K$ use (2) with $M=C'_G\log(2H)$ large enough, which
is at most $K^{2/5}$ for large $N$ in our range. There are
$O_G(\log(2H))$ exponents. This gives the remaining error
term in (1).

For the Lucas application take $G(X,Y)=X^2-3XY+Y^2$.
Combining (5) with the range $A\le N^{1/3}$ counted in
[the main argument](COUNT.md) proves (1).

## General form and a conditional extension

For the general fixed form above, count distinct nonzero
$|G(A^2,B)|\le N$ with $1\le A\le H$ and $B$ integral.
In (1) replace $\tfrac12 V_5$ by

$$
\left(1-\frac1{2s}\right)
\frac13\int_{\mathbb R} |G(1,t)|^{-3/4}\,dt ,
$$

where $s$ is the least positive integer with $c_0\mid b_0s^2$.
Indeed $c_0\mid b_0 A^2$ holds precisely at multiples of $s$
by prime valuations. These are exactly the rows admitting the
integral reflection $B\mapsto-b_0A^2/c_0-B$. At $A\le N^{1/3}$
the same area argument applies, with the finitely many simple
real roots, if any, controlling the tails of the integral.
A row has $O(1)$ zero values and fixed points. Across different
rows or opposite signs, completing the square in (5) gives
$x^2\pm y^2=\Delta(A^4\pm R^4)$ with nonzero right side. The
[quadratic count](ROWS.md) gives $O_\epsilon(N^{2/3+\epsilon})$
other coincidences. The bound just proved handles the rest.

For the unrestricted extension, use the abc estimate
over $\mathbb Q$ in the form
$\max(|r|,|s|,|t|)\ll_\delta\operatorname{rad}(rst)^{1+\delta}$
for coprime nonzero $r+s=t$, for any $\delta>0$. In the only
remaining case $\Delta>0$ nonsquare and $A>N^{1/3}$, put
$g=\gcd(x,A^2)$. Divide the three terms of the difference
in (5) by $g^2$. Their remaining common divisor divides
$|\Delta|$. The radical after reduction is at most

$$
\ll_G (A^2/g) A (N/g^2),
$$

since every prime of $A^2/g$ divides $A$. Thus
$A^4/g^2\ll_{G,\delta}(A^3 N/g^3)^{1+\delta}$.
With $\delta=1/6$, taking sixth powers gives $A^3g^9\ll_G N^7$.
Since $g\ge1$, the sieve with this polynomial cutoff would
give an error $O_{G,\epsilon}(N^{2/3+\epsilon})$ for the unrestricted count.

**Source check, 15 December 2026.** OpenAI's [explicit abc bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60)
uses positive summands. In a nonzero signed triple, rearrange the absolute
values with the largest as the sum of the other two. This preserves
coprimality and the radical. The unrestricted extension relies on the
external result, which we have not replayed. The estimate (1) uses no abc input.

We believe the exponential-height asymptotic for the indefinite
nonsplit case is new. See the [dated comparison](../../PRIOR-WORK.md#square-coordinate-tail)
and [finite checks](check_tail.py).
