# A weak abc criterion for the nonreal growth conjecture

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the proof and checks. See the
[main note](README.md) for the source and scope.
[Novelty assessment](../../PRIOR-WORK.md#an-abc-criterion-for-growth).

Use the [nonreal recurrence and notation](GROWTH.md) and
put $h=\max(|P|,|Q|)$ for the reduced initial pair.
The following single instance of abc suffices. With one
absolute $K\ge1$, ask that all positive coprime $a,b$ satisfy

$$
(a+b)^6\le K\,\mathrm{rad}(ab(a+b))^7.
$$

**External input, 15 December 2026.** OpenAI's [explicit abc theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60) states that $a+b\le C_\delta\,\mathrm{rad}(ab(a+b))^{1+\delta}$ for every $\delta>0$ under the hypotheses above. Set $\delta=1/6$, raise to the sixth power and take $K=\max(1,\lceil C_{1/6}^6\rceil)$. When $ab(a+b)$ divides $L^m$ for positive $L$, its radical divides $L$, giving precisely the input of [the norm estimate](NormBound.lean). We checked the statement and this specialization. We have not replayed the external proof or formalized the combined argument.

In fact, for a nonzero exception $0<|u_n|\le B^{n/3}$ at $n>3$
we get the necessary bound

$$
B^n\le K^6 D^{78} B^{42} H^{27},\qquad
D=4B-A^2,\qquad H=4(Q^2-APQ+BP^2).
$$

It only uses the abc inequality for a single triple defined
below. Since $B\ge2$, $D\le4B$ and $0<H\le16Bh^2$, it gives
$n\le C(K)+54\log_B h$. Zero terms already have a uniform
logarithmic bound in [Hajdu and Tijdeman, Theorem 2.1](https://link.springer.com/article/10.1007/s11139-025-01269-2).
Thus the growth conjecture follows conditionally. In particular,
any infinite family violating every bound of the form
$n\le C\log(2h)$ would give unbounded abc ratios at exponent $7/6$.

## Descent

Let $U=|u_n|$, $X=|2u_{n+1}-A u_n|$. Expanding the recurrence
shows the quadratic norm $X^2+D U^2$ is multiplied by $B$ each
step. It starts at $H$, so

$$
X^2+D U^2=H B^n=T.
$$

The case $X=0$ is impossible since $H\ge4$ and
$D U^2\le4B^{1+2n/3}<4B^n$. Write $X=e x,\ U=e u$ with
$x,u$ coprime and $e>0$. Take $g=\gcd(x^2,D u^2)$, so $g\mid D$.
Use $a=x^2/g,\ b=D u^2/g$. Then $a+b=T/(e^2 g)$ and
$ab(a+b)$ divides $(xuDBH)^{n+2}$. The product of its
distinct prime factors is at most $xuDBH$. Thus

$$
T^6\le K(xuDBH)^7g^6 e^{12}
\le K(XUDBH)^7D^6.
$$

Raise to the sixth power and insert $X^2\le T,\ U^3\le B^n$.
Cancel $T^{21}B^{14n}H^{15}$ to get the stated bound.
No coprimality between $A$ and $B$ was imposed.
