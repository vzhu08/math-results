# Part III. A finite test for a nonzero corner contribution

Vincent Zhu (research direction) · 15 December 2026 · Version 2

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#restricted-tableau-runs) · [Study index](../../VERIFY.md#december-15-studies)

Keep the notation of [Part I](README.md) and [Part II](RESOLVENT.md).
In particular $e=L_*P$, $u=P-R_0e$ and $L_*u=0$ pointwise. The
polynomial growth of $P$ and exponential summability of the kernel
justify this last assertion. All sequences here are real, since the
inverse preserves reality by the symmetry $\theta\mapsto-\theta$
with a radial cutoff.

## 7. The energy estimate

For $G$ take $w=(\mathbf1_{(0,0)}+\mathbf1_{(0,1)})/2$ where each
indicator denotes a unit vector. For $H$ take $w=0$. Write
$$
p=P-w,\qquad z=e-L_* w,\qquad h=R_0 z .
$$
Since $L_*$ is injective on $\ell^2$ by (2) and $R_0$ is a right
inverse on rapidly decreasing inputs, $u=p-h$. Moreover
$(Ju)^T e=(Ju)^T z$ since $L_*^T Ju=0$ and $w$ has finite support.

Define
$$
B^2=\sum_{i,j\ge0}\left(\sum_{a\ge i}z(a,j)\right)^2,\qquad
D(h)^2=\sum_b\|\nabla_b h\|_2^2,\qquad
g=(Jp)^T z.
$$
Summation by parts in the first coordinate gives
$|z^T f|\le B D(f)$ for every $f\in\ell^2$. Indeed the inner sums
pair with $f(i,j)-f(i-1,j)$ with zero boundary values.
By (2), $D(h)^2\le C h^T z\le C B D(h)$, so $D(h)\le C B$.
Also $D(Jh)=D(h)$ and $2|h(o)|^2\le D(h)^2$ by the two coordinate
boundary edges. Consequently
$$
|u(o)-p(o)|\le C B/\sqrt2,\qquad
|(Ju)^T e-g|\le C B^2.\tag{9}
$$

The following strict bounds suffice. They are exact comparisons.

| model | $C$ | $p(o)$ | $g$ | $B^2$ |
| --- | --- | --- | --- | --- |
| $G$ | 21 | $(7.7,7.8)$ | $(9.1,9.2)$ | $(0.147,0.148)$ |
| $H$ | 12 | $(2.9,3.0)$ | $(0.146,0.147)$ | $(0.009,0.010)$ |

In each case $p(o)^2>C^2 B^2/2$ and $g>C B^2$. For instance the coupling margin for $H$ is greater than $0.146-12(0.010)=0.026$. Thus (9) proves (8) once we verify the table.

With $v=\alpha Ju$ from [Part II](RESOLVENT.md), the origin entry at the first appearance of each logarithmic power is
$$
D_m(o,o)=\kappa\alpha\,u(o)^2
\bigl(-\kappa\alpha\,(Ju)^T e\bigr)^{m-1},\qquad m\ge1.
$$
The first test ensures that the logarithm at order three survives. The second ensures that every subsequent multiplication produces a nonzero leading log power.

## 8. Computing the table with truncated polynomials

Run the following from this directory with Python 3.12 and
SymPy 1.14. The [script](corner.py) has no data inputs.

```sh
python -B corner.py
```

Take coefficients modulo $s^4$ in
$\mathbb Q(\sqrt{105},\sqrt{-3})$ for $G$ and
$\mathbb Q(\sqrt{2},\sqrt{5})$ for $H$. The exterior root $b$ with
constant specified in Part I is found by two Newton steps, checked by
substitution. The pole pairs are $(1\pm\sqrt{-3})/2$ and
$(1\pm\sqrt5)/2$. Each row in Part I, including (4), is a sum
of terms $c(s)X(s)^iY(s)^j$. Extract the cubic coefficient after
substitution at $(1+s,1,(1+s)^{-1})$.

For $G$ include one extra term
$-s^2(1+s)0^i s^j/2$ in the field, with $0^0=1$. This subtracts $w$.
Since $[z]r(z)=0$, only the third direction contributes to
$(I-L_*)w$. Hence $-L_*w$ is supported at $i=0$ with generating
function in $j$ equal to $-(1+v)(1-r(t_*v))/2$.
Using $\sum_\rho c_\rho=-1$ gives its coefficient at $j$ as
$$
\tfrac12\sum_{\rho} c_\rho
\left((1+1/a_\rho)a_\rho^j -0^j/a_\rho\right),\qquad a_\rho=t_*/\rho.
$$
The script multiplies by $s^3$ to include it in the error.

To sum over $a\ge i$ in $B^2$ replace each amplitude $c$ of the error
by $c/(1-X)$. To apply $J$ to a field interchange $X,Y$.
For two terms with independent variables $s,h$, their pairing is
$$
[s^3 h^3]\frac{c(s)d(h)}
{(1-X(s)U(h))(1-Y(s)V(h))}.
$$
This sums all lattice points exactly. The constant ratios in the
error terms have modulus less than one and those in the field have
modulus at most one, so the operations are justified also by absolute
convergence after differentiation. In the first denominator expand
in $X(s)-X(0)$, giving coefficients
$U(h)^k/(1-X(0)U(h))^{k+1}$ for $k\le3$, and likewise in the second.
This is the loop in `paired`. After exact field arithmetic the remaining
real square roots are enclosed by integer square roots at scale $10^{12}$.
The [two complete Lean proofs](VERIFICATION.md) establish the corner estimates internally. The Python script is an independent arithmetic check of the written argument.
