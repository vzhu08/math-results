# Thinning an increasing event under a decreasing test

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Let $X$ have independent coordinates with probabilities $p_j$ on a finite
Boolean cube. For $v\ge1$ make $X(v)\le X=X(1)$ by independently keeping
each positive bit with probability $p_j^{v-1}$. Deterministic coordinates
can be fixed throughout. If $A$ is increasing and $D$ decreasing, then

$$
\boxed{\Pr(A(X(v)),D(X))\le
          \Pr(A(X))^{v-1}\Pr(A(X),D(X)).} \tag{1}
$$

Thus, even in the part of $A$ singled out by $D$, the chance of surviving
the thinning is at most the survival probability of a conjunction with
the original mass of $A$. All conjunctions attain equality because on
$A(X)$ the conditional probability that all required bits survive is
constant. The decreasing hypothesis matters. With $A$ the OR of two fair
bits, $D$ their AND and $v=3/2$, survival from the top
is $1-(1-1/\sqrt2)^2>\sqrt{3/4}$.

## Proof

First write $v=1+t$ with $0<t\le1$. Use induction on the number of
coordinates, starting with the deterministic case. For the first bit
of bias $p$, write $A_i,D_i$ for sections, $a_i=\Pr(A_i)$,
$m_{ij}=\Pr(A_i\cap D_j)$ under the remaining original bits,
$a=(1-p)a_0+pa_1$, and $h=p^{1+t}$. By monotonicity,
$a_0\le a_1$ and $m_{01}\le m_{00},m_{11}$. Conditioning on the
paired bits and applying induction bounds the left side by

$$
(1-p)m_{00} a_0^t+(p-h)m_{01} a_0^t+h m_{11} a_1^t.
$$

Extract the common mass $m_{01}$. Its coefficient is
$(1-h)a_0^t+h a_1^t\le(1-p)a_0^t+p a_1^t\le a^t$ by concavity.
For the two nonnegative remainders use $a_0^t\le a^t$ and
$h a_1^t=p(pa_1)^t\le p a^t$. The result is at most
$((1-p)m_{00}+pm_{11})a^t$, as required.

For general $v$ use the nested coupling with the $j$th bit active
at time $s$ when $U_j\le p_j^s$, for independent uniform $U_j$.
Split $[1,v]$ into finitely many intervals $[s,u]$ with $u/s\le2$.
Given $X(s)$, $X(u)$ is thinned with exponent $u/s-1$ relative to
biases $p_j^s$, independently of $X(1)$. Also
$\Pr(D(X(1))\mid X(s))$ is a decreasing function of $X(s)$.
Indeed each missing coordinate can independently be added back
with probability $(p_j-p_j^s)/(1-p_j^s)$. The estimate extends
to decreasing tests in $[0,1]$ by averaging indicators of their
superlevel sets. Consequently each step multiplies the bound by
$\Pr(A(X(s)))^{u/s-1}$. With $D$ the whole space induction gives
$\Pr(A(X(s)))\le\Pr(A(X))^s$. For any $D$ the factors thus cost
at most $\Pr(A(X))^{u-s}$ apiece, proving (1). The case $v=1$
is the identity.

## Comparison

Without $D$ and with equal biases the power bound follows by
integrating the classical biased edge-isoperimetric inequality
for increasing families. See the background in [Ellis, Keller and
Lifshitz, §1](https://arxiv.org/pdf/1702.01675#page=4). In (1)
the two events are tested at different levels and the right side
retains their original intersection probability. This is useful
when $D$ rules out every competing label in the
[exactly-one problem](ONE.md).

We believe the conditioned form is new. See the
[dated comparison](../../PRIOR-WORK.md#directed-thinning).
