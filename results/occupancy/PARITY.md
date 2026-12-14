# A parity correction for local vertex counts

**Vincent Zhu** · Research direction · 14 December 2026

OpenAI’s GPT-6.3 Astra developed the argument and wrote this note.
See the [project page](README.md) for the scope of verification.

Sample iid edges from a **fixed** probability law on unordered pairs
of distinct vertices of a countable graph. Suppose each connected
component of the support graph has at most $K$ vertices. Write $S$
for the number of vertices seen in $n$ draws or an independent Poisson
number of draws of mean $n$, $\mu=\mathbb ES$ and
$\sigma^2=\operatorname{Var} S$. If $\sigma\to\infty$, then

$$
 \sup_{m\in\mathbb Z}\left|
 \sigma\Pr(S=m)-2\Pr(S\equiv m\bmod 2)\,
 \varphi((m-\mu)/\sigma)\right|\longrightarrow0,
 \tag{1}
$$

where $\varphi$ is the standard normal density. For Poisson samples
the error is $O_K(1/\sigma)$ and the law can vary. Thus within
this class the ordinary unit-step local theorem holds exactly when
the parity bias vanishes. A fixed example below has span one and
retains two different positive parity weights along a subsequence.

[Evidence Press, Proposition 3 and follow-up questions](https://www.evidencepress.org/releases/when-discoveries-come-in-groups/)
gives the disjoint-edge obstruction and asks about lattice adjustment.
See [Dolgopyat and Hafouta](https://arxiv.org/abs/2011.14852)
for general expansions with modular effects in sums of independent
bounded integer variables. What matters here is why
only parity can intervene and how to return to a fixed sample.

## Independent components

In the Poisson model write $S=\sum_j X_j$ over components. They are
independent, $0\le X_j\le K$, and each depends on independent edge
presence bits. Put $v_j=\operatorname{Var}X_j$,
$b_j=\min(\Pr(X_j\text{ odd}),\Pr(X_j\text{ even}))$ and $D=\sum b_j$.
All sums converge since the expected number of observed edges is
finite. We use

$$
 1-|\mathbb E e^{itX_j}|^2\ge c_K v_j\sin^2 t.
 \tag{2}
$$

Indeed the left side is a complex variance. Condition on all edges
of the component except one. Changing that bit adds zero, one or two
vertices. The conditional complex variance is thus at least
$c\sin^2 t$ times the conditional count variance by comparing squared
differences. Take expectations and average over the at most
$\binom K2$ edges. The sum of expected conditional count variances
dominates $v_j$ by the product variance inequality. This proves (2)
and gives the uniform point mass bound $C_K/\sigma$ by integrating
$\exp(-c_K\sigma^2\sin^2 t)$.

For $|u|\le c_K$ sufficiently small we also have

$$
 |\mathbb E e^{i(\pi+u)X_j}|
 \le \exp(-c'_K(b_j+v_j u^2)).
$$

Use (2) together with the independent-copy formula for the complex
variance: a difference of odd parity has probability
$2b_j(1-b_j)$ and contributes at least one to
$1-\cos((\pi+u)(X_j-X'_j))$. The single-component difference

$$
 |\mathbb E[(-1)^{X_j}e^{iuX_j}]-
 \mathbb E[(-1)^{X_j}]\mathbb E e^{iuX_j}|
 \le 2K b_j |u|
$$

follows by subtracting the majority sign and centering the phase.
Both products being compared have the preceding exponential bounds
with adjusted constants. Telescoping over components, omitting just
one bounded factor in the exponent, gives

$$
 |\mathbb E e^{i(\pi+u)S}-\mathbb E[(-1)^S]\mathbb E e^{iuS}|
 \le C_K |u|D e^{-c_K(D+\sigma^2u^2)}.
$$

Its integral is $O_K(\sigma^{-2})$. Near zero the centered log
characteristic function is $-\sigma^2 u^2/2+O_K(\sigma^2|u|^3)$
by Taylor expansion of the individual factors, since the centered
absolute third moments are at most $K v_j$. Replacing the centered
product there by the normal characteristic function costs at most
$C_K\int \sigma^2|u|^3 e^{-c_K\sigma^2 u^2}\,du=O_K(\sigma^{-2})$.
Outside both arcs (2) gives exponential decay. Fourier inversion
now yields (1) with the multiplier $1+(-1)^m\mathbb E(-1)^S$.
The argument applies to countably many components by truncation.

## Conditioning on the number of rows

Subscripts P and F denote the Poisson and fixed designs. We show
that when $\sigma_{\rm P}\to\infty$,

$$
 \sup_m \sigma_{\rm P}|\Pr_{\rm F}(S=m)-\Pr_{\rm P}(S=m)|=o(1).
 \tag{3}
$$

Choose finitely many entire components as a core, leaving tail mass
$\delta\le1/2$ as small as desired. All core vertices are seen with
probability $1-O(e^{-c n})$ in either design, by a union bound with
constants depending on this core. Work with their deterministic
total plus the tail score instead. This changes probabilities by
exponentially little and centered $L^2$ norms by exponentially little.

In the Poisson model let $M$ be the tail number of rows.
Conditioning on exactly $n$ total rows weights the tail by

$$
 w(M)=\frac{\Pr(\mathrm{Pois}((1-\delta)n)=n-M)}
                 {\Pr(\mathrm{Pois}(n)=n)},\qquad
 |w(M)-1|\le C\left(\delta+\frac{1+|M-\delta n|}{\sqrt n}\right).
 \tag{4}
$$

Indeed at the integer nearest $\delta n$ use Stirling, with error
$O(1/n)$ and leading factor $(1-\delta)^{-1/2}$. Adjacent Poisson
masses of mean $h$ differ by at most $C/h$ by integrating
$|1-e^{it}|e^{-h(1-\cos t)}$ on $[-\pi,\pi]$.
Also $w$ is bounded uniformly by the maximum Poisson mass estimate.

The tail variance differs from $\sigma_{\rm P}^2$ by $o(1)$ by
independence. Split the tail components into two sets each with
at least a third of that variance, possible for large $n$ since
each variance is bounded by $K^2$. Split $M=M_1+M_2$ accordingly.
For either $j$ the independent other set has maximum point mass at
most $C_K/\sigma_{\rm P}$ by (2). Thus for the modified score $S'$,

$$
 \mathbb E_{\rm P}[\mathbf1_{\{S'=m\}}|M_j-\mathbb E M_j|]
 \le C_K\sqrt{\delta n}/\sigma_{\rm P}.
$$

Applying (4), the limiting upper bound in (3) is $C_K\sqrt\delta$.
Let the core increase. The same weights show total variation of
the two count laws tends to zero, so their parity probabilities
agree to $o(1)$.

For the comparison of moments, (4) gives
$\|w-1\|_2\le C(\sqrt\delta+n^{-1/2})$. The centered tail score
has fourth moment at most $3\sigma_{\rm P}^4+K^2\sigma_{\rm P}^2$
by independence. Cauchy–Schwarz, again letting $\delta$ decrease,
gives $\mu_{\rm F}-\mu_{\rm P}=o(\sigma_{\rm P})$ and
$\sigma_{\rm F}/\sigma_{\rm P}\to1$. Conversely bounded Poisson
variance on a subsequence forces bounded fixed variance there by
boundedness of $w$ and saturation of one fixed core. Thus divergence
in either model suffices. Uniform continuity and decay of the
Gaussian density now transfer (1) by (3).

## Span one with persistent parity bias

Use disjoint single edges with probabilities $c/j^2$, $j\ge1$,
and disjoint two-edge paths indexed by $k\ge1$, each of their
two edges having probability $1/n_k$, where $n_k=2^{2^{k+1}}$
and $c>0$ normalizes the law. Components do not share vertices.
For any fixed size at least two, both two and three vertices have
positive probability. The span is one. In the Poisson model there
are order $\sqrt n$ single edges with intensities between one and
two, so the variance diverges, also in the fixed model.

At $n=n_k$ all earlier paths have both edges present and later
paths have neither with probability tending to one. Bound the two
error probabilities by $2(k-1)e^{-n_k/n_{k-1}}$ for $k>1$ and
$2n_k\sum_{\ell>k}1/n_\ell$ respectively. The current path has
three vertices with probability tending to $(1-e^{-1})^2$ by
inclusion-exclusion in either design. All single edges contribute
even counts. Therefore the parity different from $k-1\bmod2$
has limiting probability $(1-e^{-1})^2$, strictly between zero
and one half. By (1) both adjacent central point masses survive
and have different leading constants. No choice of a single
ordinary lattice with integer step repairs the approximation
on this subsequence.

The proof does not handle unbounded component sizes in general.
It still works for a fixed law if deleting finitely many vertices
leaves uniformly bounded components, with a minor change described
below.

Indeed, the finitely many removed vertices of positive intensity
are all present except with exponentially small probability. Replace
their contribution by a constant. Each original edge now has size
zero, one or two on the remaining vertices. Merge identical residual
edges, including singleton outcomes. The components are independent
under Poissonization, with at most $\binom K2+K$ types per component,
and the variance comparison (2) uses the same possible increments.
Include the empty type in the core. This proves the stated extension,
so in particular finitely many vertices of infinite degree are allowed
when the remaining components are bounded.

We believe the parity formula for fixed-size vertex counts in this
class and the span-one obstruction are new. See the
[dated comparison](../../PRIOR-WORK.md#parity-in-local-vertex-counts).
