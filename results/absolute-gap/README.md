# The absolute two-step permutation recurrence

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#absolute-gap-permutations) · [Study index](../../VERIFY.md#december-15-studies)

**Alternative proof and additional results.** [Mapika's earlier manuscript](https://github.com/Mapika/open-math-agents/blob/93a2a9d0201ab94e5f5265dd0b4cba918f9d3863/Kauers.pdf) proves the challenged recurrence. We give another derivation, then investigate [minimal order](MINIMAL.md) and [the full order–degree trade-off](CURVE.md). See [reproduction](#verification) for the inputs and checks.

Let $b_n$ count permutations $\pi$ of $1,\ldots,n$ satisfying
$|\pi(i+2)-\pi(i)|\ne2$ for all $1\le i\le n-2$. Include $b_0=1$.
Write $P_j$ for the coefficient of the forward shift by $j$ in
[Kauers's operator](https://oeis.org/A110128/a110128_1.txt), the first
entry of Ope22KKv in [the authors' Maple file](https://sites.math.rutgers.edu/~zeilberg/tokhniot/ResPermsRM.txt).
The actual files agree, with maximum degree 64 despite the degree 40
reported in the postscript. We prove the recurrence in
[Spahn and Zeilberger's Challenge 2′](https://ecajournal.haifa.ac.il/Volume2023/ECA2023_S2A10.pdf#page=8),

$$
\sum_{j=0}^{24}P_j(n)b_{n+j}=0\qquad(n\ge0).
$$

Our method takes two independent arcsine averages. The product of
their transforms requires only the square root of a quadratic.
This leads to a six-component differential system and a short
[exact polynomial check](check.py) for the large operator.

## 1. Two chains and two constant terms

Let $\langle f\rangle$ apply $a^i\mapsto i!$ coefficientwise to a
Laurent series in $t$ with polynomial coefficients in $a$. Thus
$\langle\partial_a f\rangle=\langle f\rangle-f|_{a=0}$.
We use no convergence of the ordinary generating function
$B(t)=\sum_{n\ge0} b_n t^n$.

Do inclusion-exclusion on the forbidden edges of the two position
chains, odd and even. A connected block of $k$ positions must traverse
a consecutive segment of one value chain monotonically, since a
reversal repeats a value. Its weight is $1$ for $k=1$, and
$2(-1)^{k-1}$ otherwise. Thus put
$$
W(z)=z(1-z)/(1+z),\qquad
(A_1,A_2,A_3,A_4)=(W(tz),W(t/w),W(tw),W(t/z)).
$$
The two rows $(A_1,A_2),(A_3,A_4)$ index position parity, the columns
value parity. For independent uniform $z,w$ on the unit circle, put
$$
C=\mathbb E (1+z^{-1})\int_0^1
\frac{a\,d\lambda}
{(1-a(\lambda A_1+(1-\lambda)A_2))
 (1-a(\lambda A_3+(1-\lambda)A_4))}.
$$
Then $B=\langle C\rangle$. Indeed the two geometric series order
the blocks on the position chains. If their four total lengths are
$n_i$, the circle averages require $n_2=n_3$ and $n_1-n_4=0$ or $1$,
exactly the required parity margins. The $p$ blocks in the first
column and $q$ in the second can be ordered on their respective
value chains in $p!q!$ ways. Each order fixes the segments. This is
precisely $(p+q+1)!\int_0^1\lambda^p(1-\lambda)^q d\lambda$.

## 2. Evaluation before taking factorials

Write
$$
r=t^2,\quad c=1+r,\quad g=1-r,\quad
l=(1-t)^2,\quad h=(1+t)^2,\quad
m=2rc,\quad d=2g+ma,\quad s=\sqrt d.
$$
For the integral calculation take $0<t,a<1/10$. Then $s>h$.
The variables $x=c+t(z+1/z)$ and $y=c+t(w+1/w)$ have independent
arcsine laws on $[l,h]$. Put $j(x)=x+d/x$ and $q_0=3+r+ar-1/a$.
Multiplication gives
$$
F(x)=(1-aA_1)(1-aA_4)=a(j(x)-q_0),
\qquad F(y)=(1-aA_2)(1-aA_3).
$$
Integrating in $\lambda$ gives the divided difference of
$\log F(x),\log F(y)$ over $j(x)-j(y)$, interpreted continuously.
Indeed differentiating the log ratio of the two denominator factors
gives $(F(x)-F(y))$ divided by their product.
Symmetrizing in $z,1/z$ replaces $2t(1+1/z)$ by $x-l$.
Consequently $2t C=K(q_0)$ where, for $q\le q_0<-2s$,
$$
K(q)=\mathbb E (x-l)
\frac{\log(j(x)-q)-\log(j(y)-q)}{j(x)-j(y)}.
$$

Hold $d$ fixed. Let $X,Y$ be the two negative roots of $u^2-qu+d$,
and $S(X)=-\sqrt{(X-l)(X-h)}$. The arcsine average of $(X-x)^{-1}$
is $1/S(X)$, by substituting $x=c+2t\cos\theta$ and then
$\tan(\theta/2)$. By partial fractions,
$$
G=\mathbb E\frac1{q-j(x)}
=\frac{X/S(X)-Y/S(Y)}{X-Y},\qquad
H=\mathbb E\frac{x}{q-j(x)}
=\frac{X^2/S(X)-Y^2/S(Y)}{X-Y}-1 .
$$
Differentiation on this compact support gives $K'=G(H-lG)$.
Set $Q_u=d-uq+u^2$, $P=S(X)S(Y)=\sqrt{Q_l Q_h}$,
$\beta=h+d/h$, $b_*=h^2/(h^2-d)$.
For $v=\pm s$ put $b_v=v/(2(v-h))$ and $P_v=(v-l)(v-h)$.
Then
$$
\begin{aligned}
K'+G
&=\frac{X^2/(X-h)+Y^2/(Y-h)-d(q-2l)/P}{q^2-4d}\\
&=\frac{b_*}{q-\beta}+
\sum_{v=\pm s}\frac{b_v}{q-2v}\left(1-\frac{P_v}{P}\right).
\end{aligned}
$$
For the second equality the sum of the first two numerator terms
is $q+2h+h^2(q-2h)/Q_h$.

Define
$$
U_v(q)=\frac{(v-h)\sqrt{Q_l}+(v-l)\sqrt{Q_h}}{2(v-g)}.
$$
Both $U_v$ are positive. Using $lh=g^2$ gives
$U_v/\sqrt{-q}\to1$ as $q\to-\infty$ and
$$
\frac{d}{dq}\log U_v^2=\frac{1-P_v/P}{q-2v}.
$$
For instance, logarithmically differentiate the numerator using
$Q_u=(v-u)^2-u(q-2v)$. Since $K(-\infty)=0$ and
$b_*+\sum b_v=1$, we have
$$
K(q)=b_*\log(\beta-q)+2\sum b_v\log U_v(q)
-\mathbb E\log(j(x)-q).
$$
At $q_0$ the square roots $\sqrt{aQ_l},\sqrt{aQ_h}$ are
$(1-t)(1-aW(-t)),(1+t)(1-aW(t))$, respectively.
Thus $a(\beta-q_0)=(1-aW(t))^2$ and
$$
\sqrt a\,U_v(q_0)=1+ar\frac{v-3-r}{v-g}
=\frac{(v-2)^2(v+g)}{2c(v-g)}=:R(v).
$$
The last equality uses $v^2=d$. The average of $\log F(x)$ is zero,
since the logs of its factors have only strictly positive or strictly
negative powers of $z$. Put
$$
L=\log(1-aW(t)),\qquad M=\log(1-ar),\qquad
N=\frac{\log R(s)-\log R(-s)}{2s}.
$$
The logs of $a$ cancel. Since $R(s)R(-s)=(1-ar)^2$, this proves
$$
t C=b_*L+\sum b_v\log R(v)
=M+hN+\frac{h^2}{d-h^2}(M+hN-L). \tag{1}
$$
Both sides extend analytically to $t=0$ for small positive $a$.
In the right side $s(0)=\sqrt2$, the logarithm arguments have constant
term one and the displayed denominators are units. Both Taylor series
have polynomial coefficients in $a$, so (1) holds formally.
In particular $N|_{a=0}=0$ by the first expression for $R(v)$ above.

## 3. Six functions suffice

Define
$$
u=\frac{1+t}{t(1-t)},\quad v=\frac1r,\quad w=-\frac{g}{2r},
\quad b=-\frac{2g}{m},\quad A=\frac{h^2-2g}{m}.
$$
Now $v$ is a pole location, independent of the earlier summation.
For $p=u,v,w$ let $E_p=\langle1/(a-p)\rangle$, and put
$$
T=M+hN-L,\quad I=\langle T/(a-A)\rangle,\quad J=\langle N\rangle.
$$
All five pole locations tend to infinity as $t\to0$, so the expansions
used here have polynomial coefficients in $a$. Since
$\partial_a M=1/(a-v)$ we get
$$
tB=E_v+hJ+(h^2/m) I.
$$
Use primes for $t$-derivatives. The factorial identity in section 1
applied to $1/(a-p)$ yields $E_p'=-p'(E_p+1/p)$.
Direct differentiation of the two logs in $N$ gives
$$
P=\frac4{d-4}-\frac{2g}{d-g^2},\qquad
\partial_a N=\frac{m}{2d}(P-N),\qquad
\partial_t N=\frac{m'}{2m}(P-N)-b'\partial_a N+\frac{2g'}{d-g^2}.
$$
Here $d=m(a-b)$, $d-4=m(a-v)$ and $d-g^2=m(a-w)$. Hence
$$
J'=-\left(\frac{m'}{2m}+b'\right)J+
\frac{2m'}{m^2}E_v+\left(\frac{2g'}m-\frac{gm'}{m^2}\right)E_w .
$$

Finally put $\delta=\partial_t+A'\partial_a$ and
$k=h(m'/m-2h'/h)$. Since $T|_{a=0}=0$ and $\delta(a-A)=0$,
$$
I'=-A'I+\left\langle\frac{\delta T}{a-A}\right\rangle.
$$
Using $d=m(a-A)+h^2$ gives
$$
\delta T=k(a-A)\partial_a N+\frac{u'}u-\frac{v'}v+
\sum_{p=u,v,w}\frac{c_p}{a-p},
\quad (c_u,c_v,c_w)=
\left(u'-A',A'-v'+\frac{4h'}m,\frac{2hg'-2gh'}m\right).
$$
The rational part on the right vanishes at $a=A$. One can multiply
out, or use $R(h)=1-A/u$ and $R(h)R(-h)=(1-A/v)^2$ at $a=A$,
taking logarithmic derivatives of these rational identities.
Splitting into simple fractions therefore gives
$$
I'=-A'I+kJ-\sum_{p=u,v,w}\frac{c_p}{A-p}E_p .
$$

## 4. Verification over the integers

Let $Y=(I,J,E_u,E_v,E_w,1)^{\mathsf T}$, $\theta=t\,d/dt$.
Use the common denominator
$$
D=2t^3(t-1)^2(t+1)(t^2+1)^2(t^2+2t-1)
$$
to write $\theta Y=(H/D)Y$, $B=(V_0/D)Y$. Here $H$ and $V_0$
are the polynomial matrix and row given by section 3. Then
$\theta^i B=V_iY/D^{i+1}$ with
$$
V_{i+1}=tD V_i'-(i+1)tD' V_i+V_i H .
$$
Define $Q_i(t)$ by expanding $\sum_{j=0}^{24} t^{24-j} P_j(X-j)$
in the commuting variable $X$. Start with the zero row and update
$Z\gets DZ+Q_i V_i$ in increasing order $i=0,\ldots,64$.
The exact arithmetic result is
$$
Z=(0,0,0,0,0,D^{65}p(t)),\qquad \deg p=22 .
$$
Thus $\sum_j t^{24-j}P_j(\theta-j)B=p(t)$, with the monomials
multiplying on the left. Equating coefficients of $t^{n+24}$
proves the stated recurrence, including $n=0$.

To reproduce, save the two linked input files in one directory as
`op110128.txt` and `ResPermsRM.txt`. From this directory run

```sh
python -B check.py path/to/directory
```

The [checker](check.py) uses SymPy 1.14 and python-flint 0.8.
It checks the SHA256 of the OEIS file, the agreement of the two
operators up to whitespace, clearing of denominators, zero polynomial
components, exact division and the degree bound. It reads no sequence
values. The proof depends on the displayed derivation and this finite
polynomial computation. It has no end-to-end Lean certificate.

As a separate test, [compare.py](compare.py) regenerates the sequence
from the triangular differential system alone. It agrees with [Matsuo's
data](https://oeis.org/A110128/b110128.txt) at $0\le n\le600$ and
with all permutations at $0\le n\le9$. Run

```sh
python -B compare.py path/to/b110128.txt
```

## Verification

The proof uses exact polynomial arithmetic. [Lean](lean/AstraLive/Solution.lean) proves `AbsoluteGap.certified_recurrence`, the transfer from specified formal identities to a recurrence. It assumes the required identities. It does not check the counting derivation, the specific operator reduction, minimality or the order–degree curve. See the [Lean instructions](../../VERIFY.md#december-15-proof-projects).

Save the public files linked above in a directory called `data`. The hashes below refer to the original download bytes.

| Input | SHA-256 |
|---|---|
| `op110128.txt` | `d07d3c7576d3749b31a56250408400f094ef5dfe7e5192558a42d436656074dc` |
| `ResPermsRM.txt` | `cdb7f3518a375848ba3e1b4e148556aec689a99cd5bb7cead46d4d88e6be29f5` |
| `b110128.txt` | `1ab61b146a54543bbb665708c7c618e24179bf8f4bf861280d69dbd638884956` |

~~~sh
python -B algebra.py
python -B check.py data
python -B audit.py data/op110128.txt
python -B compare.py data/b110128.txt
python -B degree.py
python -B minimal.py data
python -B curve.py data
~~~

Use Python 3.12, SymPy 1.14.0 and python-flint 0.8.0 with assertions enabled.
[Algebra](algebra.py) checks the transform identities. Run `check.py` separately even when checking minimality or the curve. The latter scripts parse the operator but do not prove that it annihilates the sequence. The [independent reduction](audit.py) also gives five zeros and a degree-22 scalar polynomial. The [finite degree test](degree.py) gives 12092 modulo 65521. The last two checks give a nonzero cyclicity determinant, gcd one and 27 nonzero modular minors. The written proofs specify how finite computations imply the claimed bounds.
