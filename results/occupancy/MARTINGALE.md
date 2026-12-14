# A quantitative martingale bound for read-$k$ sums

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Let centered bounded real scores $f_i$ depend on sets $S_i$ of
independent inputs with each input used at most $k$ times. Write
$|f_i|\le b$, $F=\sum_i f_i$, $\sigma^2=\operatorname{Var} F>0$
and $M=\sum_i\mathbb E f_i^2$. For finite families on finite
products we have, with an absolute constant,

$$
 \sup_x|\Pr(F/\sigma\le x)-\Phi(x)|
 \le C\left(\frac{k^2 b^2}{\sigma^2}
          +\frac{k^3 b^2 M}{\sigma^4}\right)^{1/5}. \tag{1}
$$

There is no degree bound on the dependency graph. This gives a rate
under bounded scores in the setting of the read-$k$ central limit
theorem reported in [Evidence Press, Theorem 8](https://www.evidencepress.org/releases/when-discoveries-come-in-groups/).
With $M=O(\sigma^2)$ the error is $O((k^3 b^2/\sigma^2)^{1/5})$.
For increasing functions of independent real inputs $M\le\sigma^2$
by Harris. This note makes no claim of optimal rate. It gives a
separate argument from the [stronger bound for occupancy](RATE.md).

## A predictable covariance estimate

Reveal the inputs in any order. Write $\Delta_j$ for a Doob
difference and $\mathbb E_{j-1}$ for conditional expectation
before step $j$. Put
$Q(g,h)=\sum_j\mathbb E_{j-1}[\Delta_j g\,\Delta_j h]$.
If $g$ is bounded by $b$ and uses the input set $S$, then

$$
 \mathbb E Q(g,h)^2 \le 4b^2\sum_{j\in S}\mathbb E(\Delta_j h)^2.
 \tag{2}
$$

Indeed test against any square-integrable $Z$. By Cauchy–Schwarz,
$|\mathbb E ZQ(g,h)|^2$ is at most

$$
 \left(\sum_j\mathbb E[(\mathbb E_{j-1}Z)^2(\Delta_j g)^2]\right)
 \sum_{j\in S}\mathbb E(\Delta_j h)^2.
$$

For any $t>0$ stop at the first time $|\mathbb E_\ell Z|>t$.
The conditional expectation of the remaining sum of squared
differences of $g$ is then its conditional variance, at most $b^2$.
Thus the sum of the expected squared differences with
$|\mathbb E_{j-1}Z|>t$ is at most $b^2\Pr(\max_\ell|\mathbb E_\ell Z|>t)$.
Integrate against $2t\,dt$ and use Doob's $L^2$ maximal inequality
to bound the first parenthesis by $4 b^2\mathbb E Z^2$. This gives (2).

## Deleting the users of an input

Put $Q=Q(F,F)$, $Q_i=Q(f_i,F)$, $Q_{ih}=Q(f_i,f_h)$. For a
coordinate $j$ let $K_j$ consist of the labels using $j$. Then

$$
 Q-2\sum_{i\in K_j}Q_i+\sum_{i,h\in K_j}Q_{ih}
$$

is the predictable quadratic variation for the sum of scores
ignoring that coordinate. It is independent of the coordinate
as a function on the product. Its Doob difference at step $j$
vanishes. Apply Cauchy–Schwarz to the remaining differences and
sum in $j$. Using orthogonality for each fixed score or pair gives

$$
 \operatorname{Var} Q\le
 8k\sum_i\mathbb E Q_i^2+2k^2\sum_{i,h}\mathbb E Q_{ih}^2
 \le 32k^2 b^2\sigma^2+8k^3 b^2 M. \tag{3}
$$

For the second inequality apply (2) and count each input at most
$k$ times in the sums over $i$. The deletion identity is useful
because the array of pairs itself can have unbounded input multiplicity.

Finally $|\Delta_j F|\le2kb$ and
$\sum_j\mathbb E(\Delta_j F)^4\le4k^2b^2\sigma^2$.
[Haeusler's martingale inequality, as stated by Mourrat,
Theorem 1.1](https://arxiv.org/pdf/1103.5050#page=2) with $p=2$
bounds the Kolmogorov distance by a constant times

$$
 \left(\frac{\operatorname{Var} Q+\sum_j\mathbb E(\Delta_j F)^4}
             {\sigma^4}\right)^{1/5}.
$$

Substitution proves (1).

We believe the quantitative read bound is new. See the
[dated comparison](../../PRIOR-WORK.md#predictable-variation-under-limited-reuse).
