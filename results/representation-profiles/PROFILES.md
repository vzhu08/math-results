# Which varying representation counts can be prescribed?

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This note adds a quantitative bound and an inverse theorem to the [digit argument](README.md). Only the rounding of weights at and below logarithmic order uses the finite digit construction there. The limiting measure criterion and its sufficiency for larger scales are independent of that construction. No Lean verification or external review is claimed.

Let $r_A(n)$ count ordered pairs from $A\subseteq\{1,2,\ldots\}$ summing to $n$. Use $\log_i$ for iterated natural logarithms. Two statements are of interest.

**Quantitative approximation.** For every $c>0$ and $0\le a<1$, put $g(x)=c\log x/(\log_3 x)^a$ on the tail. Some $A$ has
$$
          r_A(n)=g(n)+O_{a,c}\!\left(\sqrt{g(n)\frac{\log n}{\log_3 n}}\right) .
          \tag{1}
$$
In particular at $a=0$ the relative error is $O(1/\sqrt{\log_3 n})$.

**Inverse theorem.** Let $F:\mathbb R\to[0,\infty)$ be bounded and uniformly continuous. Let $g$ be a positive measurable regularly varying function of index $0\le \rho<1$ in one of the following two ranges.
* $\log n/\log_3 n=o(g(n))$ and $g(n)=O(\log n)$, in which case $\rho=0$.
* $\log n=o(g(n))$.

Write $\Omega$ for all locally uniform limits on $\mathbb R$ of $u\mapsto F(t_j+u)$ with $t_j\to+\infty$. Then the following conditions are equivalent.

1. Some $A$ satisfies $r_A(n)=g(n)(F(\log n)+o(1))$ through all integers.
2. For every $f\in\Omega$, let $\nu_f$ have density $x^\rho f(\log x)$ on $(0,\infty)$ and $\nu_f(\{0\})=0$. There is a nonnegative locally finite measure $\mu_f$ on $[0,\infty)$ with $\mu_f * \mu_f=\nu_f$ on **all of** $[0,\infty)$. In particular $\mu_f(\{0\})=0$.
3. For every $f\in\Omega$ the nonnegative square root
$$
        s\longmapsto\left(\int_0^\infty e^{-sx}x^\rho f(\log x)\,dx\right)^{1/2}
$$
is completely monotone on $s>0$, meaning its $k$th derivative multiplied by $(-1)^k$ is nonnegative for every $k\ge0$.

The [endpoint example](ORIGIN.md) shows why condition 2 includes zero. Allowing the root to charge zero while testing its square only on $(0,\infty)$ gives false positives for every $0\le\rho<1$.

For periodic $F$ only $F$ itself needs to be tested, by scaling. Condition 3 is an analytic criterion involving only the specified target. The theorem allows convolution roots with no assumed density. If $F$ is bounded below by a positive constant the error is also a vanishing relative error, and $A$ is an asymptotic basis. For background, [Táfula](https://onlinelibrary.wiley.com/doi/10.1002/rsa.70088) treats prescribed growth rates including regularly varying asymptotics above the logarithm. Nonconstant positive periodic factors $F(\log n)$ in general take the target outside regular variation. The logarithmic construction depends on the recent work credited in [the main note](README.md).

## 1. Rounding probabilities and the quantitative error

Set $D(n)=\log n/\log_3 n$ on the tail. First consider the first range of the inverse theorem. We record the following consequence of §§5–7 of the main note. Suppose $w(x)\ge0$ on the positive integers satisfies, for all sufficiently large $n$,
$$
 w(n)\le(\log n)\sqrt{g(n)/n},\quad
 \sum_{x=1}^{n-1}w(x)w(n-x)=O(g(n)).
$$
Assume also that for positive integers $x,y$ with $|x-y|\le x\exp(-\sqrt{\log x})$,
$$
              w(y)=w(x)\big(1+O(1/\log x)\big) .          \tag{2}
$$
Then some $A$ satisfies
$$
 r_A(n)=\sum_{x=1}^{n-1}w(x)w(n-x)+
                    O\!\left(\sqrt{g(n)D(n)}\right).       \tag{3}
$$
In the inverse theorem we can ensure (2) by approximating $g$ and the weight smoothly as described below.

Here are the parameter details. In the probability formula of §5 use $w$ at the left endpoint of the corresponding top column. The ratio of a common column width to its smallest argument is $\exp(-\Omega(L/d))$, less than the tolerance in (2), where $L\asymp\log n$ and $d\asymp\log_3 n$. The uniform relative error is $O(1/L)$ within columns. The extra logarithm in the pointwise weight bound costs only polynomial factors in $L$ in the single-column and remote graph estimates. These are absorbed by $\exp(-\Omega(L/d))$ or by the powers in the smaller exponents used there. For very small summands the deterministic omitted tails cost $O((\log n)^3\sqrt{X_{j-1}/n})$ using the pointwise bound and adjusting a constant for the initial terms. The cyclic mean has relative error $O(d\delta_*)$ by (9) of the main note. Comparing complete columns with the unrestricted convolution as in §6 gives a sum of majorants $O(g(n))$ without any lower bound on $w$. Thus the mean error is $O((1/L+d\delta_*)g(n))$ plus exponentially small boundary terms. The graph truncations and remote losses $L^{4/5+o(1)}$ are $o(D(n))$.

For the independent weight-one terms the summed mean is $O(g(n))$. Bernstein's upper and lower tails at $C\sqrt{g(n)D(n)}$ cost at most $2\exp(-c_1 C^2D(n))$ for any fixed $C$ and sufficiently large $n$, since $D=o(g)$. At identical records take the target with smallest threshold, using its mean bound. For higher weights use §6 with $\epsilon'=C\sqrt{D(n)/g(n)}\gg d^{-1/2}$ in the exponential estimate. As $\log(1/\delta_*)/G$ grows faster than any fixed power of $d$, this failure probability is $\exp(-\omega(D(n)))$. The total number of records is $\exp(O(D(n)))$. Choosing $C$ large and applying the same summability argument proves (3).

To obtain (1) use $w(x)=\sqrt{g(x)/(\pi x)}$, choosing bounded positive initial values. This obeys (2). In the deterministic convolution the tails $x<n/(\log n)^4$ and their reflections cost $O(g(n)/(\log n)^2)$ by eventual monotonicity of this $g$. In the middle $g(x)/g(n)=1+O_{a,c}(\log_2 n/\log n)$ by differentiating $\log g(e^t)$. The full beta sum is $\sum_{x=1}^{n-1}1/\sqrt{x(n-x)}=\pi+O(n^{-1/2})$ by comparing each half with the integral. The errors are absorbed by (3).

## 2. Necessity and the family of roots

We use elementary regular variation, in particular the uniform convergence theorem and Potter bounds (Bingham, Goldie and Teugels, *Regular Variation*, Theorems 1.2.1 and 1.5.6). The equivalence of conditions 2 and 3 follows from the [Bernstein–Widder theorem](https://api.pageplace.de/preview/DT0400.9783110269338_A19166479/preview-9783110269338_A19166479.pdf#page=17) and uniqueness of Laplace transforms. Any root is unique, since on the positive real axis its transform must be the nonnegative square root. Finite transforms for $s>0$ follow from Tonelli applied to the square.

Suppose condition 1 holds. Along $X=e^{t_j}\to\infty$ realizing $f$, define
$$
             \mu_X=(Xg(X))^{-1/2}\sum_{a\in A}\delta_{a/X}.
$$
The squares converge vaguely on $[0,\infty)$ to $x^\rho f(\log x)\,dx$, with no atom at the origin. Away from zero this is a Riemann sum by uniform convergence on compact ratio intervals. On $[0,\eta]$ the mass is $O(\eta^{1+\rho-\xi})+o(1)$ for any fixed small $\xi>0$ by Potter's bound. Since $\mu_X([0,R])^2\le(\mu_X*\mu_X)([0,2R])$, the measures have a vaguely convergent subsequence. On the positive half-line the convolution square is continuous for this convergence on locally bounded families, by testing the product measures on compact squares. This proves condition 2.

Now suppose condition 2 holds and denote its roots by $\mu_f$. The space $\Omega$ is compact and translation invariant, by boundedness, uniform continuity, Arzelà–Ascoli and a diagonal argument. Use the metric $\sum_{j\ge1}2^{-j}\min(1,\|f-h\|_{[-j,j]})$. The distance of $F(t+\cdot)$ to $\Omega$ tends to zero. Put $a=(1+\rho)/2\in[1/2,1)$. Uniformly over $\Omega$,
$$
 \mu_f([0,r])\ll r^a,\qquad
 \mu_f([u,u+b])\ll b^{1/2}(u+b)^{\rho/2}.               \tag{4}
$$
Indeed square the mass and integrate the target density on the doubled interval. In particular there are no atoms. Compactness of locally bounded families and uniqueness of the root show that $f\mapsto\mu_f$ is vaguely continuous. If $\tau_v f(t)=f(t+v)$, uniqueness gives
$$
                 \mu_{\tau_v f}(E)=e^{-av}\mu_f(e^v E).    \tag{5}
$$

## 3. Smoothing a potentially singular root

We require a continuous approximation to the root whose **square density** approximates the target uniformly. Weak convergence alone would not imply this. The Cauchy kernel has a useful feature here. The convolution of kernels centered at $u,v$ with widths $\eta u,\eta v$ has center $u+v$ and width $\eta(u+v)$. This follows at once from the Fourier transform $e^{-b|\xi|}$ of the centered Cauchy density with width $b$.

Write
$$
 K_\eta(x,u)=\frac{1}{\pi}\frac{\eta u}{(x-u)^2+\eta^2u^2},
 \qquad
 m_{\eta,f}(x)=\int \psi(x/u)K_\eta(x,u)\,d\mu_f(u),\quad x>0,
$$
where $\psi$ is continuous, lies in $[0,1]$, equals one on $[3/4,3/2]$ and vanishes off $[1/2,2]$. Set $m_{\eta,f}(x)=0$ for $x\le0$. We shall use
$$
 \sup_{f\in\Omega}
       |(m_{\eta,f}*m_{\eta,f})(1)-f(0)|\longrightarrow0
                              \quad(\eta\downarrow0).    \tag{6}
$$

Here are details of the cutoff. Replace both inputs first by the **untruncated kernels** integrated on $u,v>0,\ u+v\le4$, and integrate the output variable $x$ over the real line. By the Cauchy identity and the root equation the answer is
$$
                \int_0^4 K_\eta(1,t)t^\rho f(\log t)\,dt.
$$
This tends uniformly to $f(0)$ since the family is equicontinuous near one. More explicitly, outside $|t-1|\le b$ the integral is $O_b(\eta)$, and inside the substitution $t=1+\eta v$ gives the ordinary Cauchy integral with a constant multiple of $(1+v^2)^{-1}$ as majorant for $b<1/2$.

The truncated integrand at output one is contained in $u+v\le2$. To bound the difference from the preceding integral, mark one lost kernel and drop the restriction $u+v\le4$, keeping $0<u,v\le4$. The bound for one lost kernel at any $x\ne0$ is
$$
 \int_0^4(1-\psi(x/u)) K_\eta(x,u)\,d\mu_f(u)
       \ll\eta |x|^{a-1}\qquad (|x|\le 10),              \tag{7}
$$
since $|x-u|\gg |x|+u$ when the factor is nonzero. Sum $\eta/(|x|+u)$ by dyadic scales using (4) and $a<1$. For a full kernel at $0<|x|\le10$ we have
$$
                   \int_0^4 K_\eta(x,u)\,d\mu_f(u)
                         \ll\eta^{-1/2}|x|^{a-1}.         \tag{8}
$$
The only new part is $x>0$ and $u\asymp x$. On $|u-x|\le\eta x$ the mass is $O(\sqrt\eta\,x^a)$ by (4), and the density is $O(1/(\eta x))$. Successive doubled distances have a summable factor $2^{-3j/2}$. For $|x|>9$ both full and lost kernels integrated over $u\le4$ are $O(\eta |x|^{-2})$. Thus the product for a lost kernel at $x$ and a full one at $1-x$ integrates to $O(\sqrt\eta)$, using local integrability of $|x|^{a-1}|1-x|^{a-1}$ and the tail bounds. Marking either side proves (6). Truncating the total input mass first avoids any assumption on the integrability of untruncated convolutions at infinity.

Set $H_\eta(f)=m_{\eta,f}(1)$. For each fixed $\eta>0$ this is a continuous bounded function on $\Omega$, by compact support of the test away from zero. By (5),
$$
 m_{\eta,f}(x)=x^{a-1} H_\eta(\tau_{\log x}f).
                                                              \tag{9}
$$
Changing $\eta$ to $\eta'$ multiplies the kernel pointwise by factors between $\min(\eta'/\eta,\eta/\eta')$ and $\max(\eta'/\eta,\eta/\eta')$. This comparison, valid also with the cutoff, will handle switches of smoothing parameter.

## 4. From limits of translates to one weight

For each $t\ge0$ choose $f_t\in\Omega$ nearest to $F(t+\cdot)$. We only use pointwise choices. For every bounded interval of $v$,
$$
                   \operatorname{dist}(f_{t+v},\tau_v f_t)\to0
$$
uniformly there, by approximation on larger compact intervals. Also $\|f_t-\tau_v f_t\|_\infty$ is uniformly small for small $v$ by uniform continuity of the original function.

Write $\eta_j=1/j$, $H_j=H_{\eta_j}$. By (8) we have $0\le H_j\ll\sqrt j$. Fix $j$ and form a nonnegative Lipschitz function $h_j$ by linear interpolation of $H_j(f_t)$ on a sufficiently fine uniform mesh of the $t$ axis, adding $j^{-4}$. Uniform continuity of $H_j$ on the compact space and the preceding comparisons allow a mesh such that
$$
        j^{-4}\le h_j\ll 1+\sqrt j,\qquad
        |h_j(t)-H_j(f_t)|\le 2j^{-4}
$$
for all sufficiently large $t$. Denote its finite Lipschitz constant by $K_j$.

Take $\tilde g\sim g$ with $\log\tilde g(e^t)$ eventually Lipschitz, by interpolating $\log g(e^t)$ at the integers in $t$ and using uniform convergence in regular variation. Fix $0<\xi<1/2$. There is a sequence $b_j\downarrow0$, with $b_j<1/4$, such that
$$
                     j b_j^{a-\xi/2}=o(1).
$$
For fixed $j$, uniformly on $b_j\le u\le1-b_j$, we may replace
$$
 h_j(\log n+\log u) \quad\text{by}\quad H_j(\tau_{\log u} f_{\log n})
$$
to additive error $3j^{-4}$ once $n$ is sufficiently large. Impose the same for $j-1,j+1$ with errors $O(j^{-4})$. At these arguments the three exact $H$ values lie between $1-O(1/j)$ and $1+O(1/j)$ times the middle $H$ value by the kernel comparison. The interpolants retain the additive $O(j^{-4})$ errors above. For each $j$ also require
$$
 \frac{\tilde g(nu)}{g(n)}=u^\rho(1+O(j^{-3}))
$$
on this interval. The ordinary mesh-$1/n$ Riemann sums for the product in (9) at $u$ and $1-u$, restricted to this interval, differ from the corresponding integral by at most $1/j$ uniformly over $f\in\Omega$ when $n$ is sufficiently large. This follows by compactness and continuity for fixed $j$.

Choose thresholds $t_j\to\infty$ sufficiently far apart and large for all these requirements for $n\ge e^{t_j}$. Use $h_j$ on $[t_j,t_{j+1})$, interpolating linearly **between the two functions** $h_{j-1},h_j$ over $[t_j,t_j+1]$. Call the resulting function $h$. We may take $t_j-t_{j-1}\ge 3+|\log b_j|$, and $t_j$ larger than $j^{10}(1+K_{j-1}+K_j+K_{j+1})$. Start at some $j\ge3$, filling earlier times by bounded positive values. Define
$$
                   w(x)=\sqrt{\tilde g(x)/x}\ h(\log x).
$$
The upper bound on $h$ and the lower floor and Lipschitz bounds imply both requirements on individual weights in §1 in the first range. In fact over a log distance $O(e^{-\sqrt t})$ the relative error is at most $O((1+t)^3e^{-\sqrt t})$ for large $t$. Also $w(x)\to0$ in both ranges since $\rho<1$.

We claim that
$$
           \frac{\sum_{i=1}^{n-1}w(i)w(n-i)}{g(n)}
                             =F(\log n)+o(1).            \tag{10}
$$
For $t_j\le\log n<t_{j+1}$, the central portion uses only the three adjacent functions compared above. After normalization, each factor in the Riemann sum uses $u^{a-1}$ times the profile value, to the stated relative and additive errors. The additive errors cost $O(j^{-4}(1+\sqrt j))$ since $\sum_{i=1}^{n-1}u^{a-1}(1-u)^{a-1}/n$ is bounded, $u=i/n$. The relative errors cost $O(1/j)$ by nonnegativity and the uniform boundedness of (6) and of its central Riemann sums. The omitted integral tails cost $O(j b_j^a)$ by the uniform bound on $H_j$. The omitted discrete tails cost $O(j b_j^{a-\xi/2})$ by Potter's estimate $\tilde g(i)/g(n)\ll(i/n)^{\rho-\xi}$ and the bound $h(\log i)\ll 1+\sqrt j$ for $i\le n$. Apply (6) and $f_{\log n}(0)-F(\log n)\to0$ to conclude (10).

In the first range, (3) and $D=o(g)$ finish the proof. In the second range select the positive integers independently with probabilities $\min(1,w(i))$. Clipping affects only finitely many terms and costs $O(1)$ in every expected count. Distinct strict unordered pairs at fixed $n$ are independent, and the diagonal contributes at most one. The mean is $O(g(n))$ by (10), so Bernstein's inequality gives summable failure probabilities at any fixed positive multiple of $g(n)$. Apply Borel–Cantelli for a countable sequence of errors decreasing to zero. This proves the inverse theorem.

## 5. Examples

A nonconstant positive continuous periodic function $h$ gives admissible profiles directly by
$$
 F(t)=\int_0^1 u^{a-1}(1-u)^{a-1}h(t+\log u)h(t+\log(1-u))\,du .
$$
Indeed $x^{a-1}h(\log x)\,dx$ is a convolution root. Taking $h(t)=1+\epsilon\cos t$ for $0<\epsilon<1$ gives a nonzero first harmonic since the beta value $B(a+i,a)$ is nonzero.

Conversely some strictly positive smooth periodic targets fail. Take $\rho=0$ and $F(t)=1+b\cos t$ with $0<b<1$. On $\Re s>0$ the Laplace transform of $F(\log x)$ is
$$
 s^{-1}\left(1+\tfrac b2(\Gamma(1+i)s^{-i}+\Gamma(1-i)s^i)\right)
$$
using the principal logarithm. Writing $\Gamma(1+i)=R e^{i\theta}$, the bracket equals $1+bR\cos(\theta-\log s)$. If $bR\cosh(\pi/2)>1$ this has a simple zero at an argument of absolute value $\operatorname{arcosh}(1/(bR))<\pi/2$ and real log-radius chosen for phase $\pi$. Such $b<1$ exist since $R^2=\pi/\sinh\pi$ and $R^2\cosh^2(\pi/2)=(\pi/2)\coth(\pi/2)>1$. A convolution square would have a holomorphic square root on the right half-plane by its Laplace transform, impossible at a simple zero. This gives a concrete obstruction even for targets bounded strictly away from zero.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
