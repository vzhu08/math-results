# Logarithmic representation counts divided by an iterated logarithm

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Written.** This proposal concerns relative asymptotics. The notes distinguish two-sided estimates and credit earlier results on those scales.

[Results index](../../README.md) · [Which varying representation counts can be prescribed?](PROFILES.md) · [Why the convolution identity must include zero](ORIGIN.md)

All counts are ordered and include the diagonal once. Write $\log_1 x=\log x$ and $\log_{i+1}x=\log(\log_i x)$, using only sufficiently large arguments.

## Proposed theorem

1. There exists an infinite set $A$ of positive integers with
$$
       r_A(n)=\#\{(a,b)\in A^2:a+b=n\}\asymp
                          \frac{\log n}{\log_3 n}
$$
for every sufficiently large $n$.
2. If $g$ is a positive slowly varying function with $\log n/\log_3 n=o(g(n))$ and $g(n)=O(\log n)$, one can achieve $r_A(n)\sim g(n)$ for every sufficiently large $n$. Here slow variation includes the usual measurability hypothesis. For instance $g(n)=c\log n/(\log_3 n)^{0.99}$ works for every fixed $c>0$.

The first assertion only claims bounds by constant multiples. The choice of set may depend on the function in the second assertion. The smaller target $\log n/\log_2 n$ is outside this argument. [Davis’s project announced a two-sided proof at that target on December 12 at 14:03 UTC](https://github.com/1337isnot1337/solved-conjectures/issues/1533#issuecomment-7652920025). Their [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/587c104c1077e9de658465df59b7fca043fa81eb/research/ruzsa-slow-bases/endpoint/solution.md) explicitly leaves the limiting ratio open.

## Dependence on prior work

[Cinna Davis's earlier public proof](https://github.com/1337isnot1337/solved-conjectures/tree/4cb56208725cbe8f250fa3dad99834fb4028776c/results/ruzsa-slow-bases) claims two-sided bounds at $\log n/(\log_2 n)^\alpha$ for each fixed $0<\alpha<1$. This is a smaller scale than in part 1. The [first announcement](https://github.com/1337isnot1337/solved-conjectures/issues/1559#issuecomment-7637721243) on December 11 and [extension](https://github.com/1337isnot1337/solved-conjectures/issues/1559#issuecomment-7640259398) both precede our work. [A separate Davis proof](https://github.com/1337isnot1337/solved-conjectures/tree/befdf128990016107728e431b0dc290e93ef8d85/research/erdos-66-logarithmic-bases/limit) treats the positive logarithmic limit. Our main proposed contribution here is **part 2**, including prescribed relative asymptotics for an explicit range of functions below the logarithm. [The error estimate](PROFILES.md) and [the classification of varying targets](PROFILES.md) use the same construction.

The baseline is Chengyi Fang and MathLab, [*Prescribed logarithmic limits for additive representations in Erdős problem 66*](https://github.com/F1Justin/MathLab/blob/f0f9d9b8d42bcefc034d34df5224a9cdb61180e1/papers/editions/erdos-66-limit/erdos-66-limit.tex) (denoted **F**, December 12, 2026, [archive](https://zenodo.org/records/25121854)). It discloses research and formalization by OpenAI Codex agents and credits earlier existential work by JenW1N. We rely on F's proof, in particular its specific digit schedule, simultaneous symmetric-pair coloring, weighted projections, and graph estimates. We do not claim its result on #66. The coloring uses [Shi and Dong's layered polynomial](https://arxiv.org/abs/2607.20752). The projections use a method of [Astronage](https://hexagonmath.org/pdf/2612.00888v1). This draft is not covered by the Lean check in F.

In F the number $d$ of stages in an epoch can grow arbitrarily slowly. A direct substitution of $g$ in the sampling probabilities does not suffice for an explicit saving. The number of simultaneous tests has logarithm of order at most $L/d$, where $L$ is the logarithm of the scale. We need $d$ comparable to $\log\log L$, with the algebraic and probabilistic constants all controlled. The difficulty is the dimension of the field used to describe square roots of ratios of slopes. We replace the consecutive slopes in F by smooth integers, store just a residue of the slope, and control the two possible sources of bias separately. We also reduce the size of the final auxiliary colors compared with F's choice, to compensate for the growing number of entries.

This note is a quantitative modification of F. Sections and named estimates attributed to F below refer to the linked version. We give the parameter checks in detail because F's fixed-parameter assertions alone do not justify the conclusion.

## 1. A supply of slopes

Let $N$ be a large integer and put $y=(\log N)^{1000}$. Let $S$ consist of all products of $\lfloor\log N/\log y\rfloor$ distinct primes in $[y/2,y]$, and set $m=|S|$. Then $S\subset[1,N]$ and
$$
 N^{0.995}\le m\le N .
$$
Indeed there are $\gg y/\log y$ available primes, and $\binom{b}{a}\ge (b/a)^a$ gives exponent $1-1/1000-o(1)$.

**Residues.** There is a prime $R$ between $N^{1/5}$ and $2N^{1/5}$ such that uniformly in $h\bmod R$,
$$
 P_h:=\#\{(u,v)\in S^2:u+v\equiv h\bmod R\}
       =\frac{m^2}{R}\left(1+O(N^{-0.18})\right).       \tag{1}
$$
Write $T(\alpha)=\sum_{u\in S}e^{2\pi i u\alpha}$. Over all these primes and $1\le a<R$ the fractions $a/R$ are distinct and separated on the circle by at least $1/(4N^{2/5})$. The [additive large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) bounds the sum of $|T(a/R)|^2$ by $O(Nm)$. For some $R$ its own sum is $O(N^{4/5}m\log N)$. Fourier inversion divides this error by $R$, proving (1).

**Signs.** Independently assign fair random signs to the primes up to $y$, and extend completely multiplicatively, denoting the resulting signs by $\sigma$. Then
$$
  \mathbb E\sum_{a=2}^{2N}
       \left|\sum_{\substack{u,v\in S\\u+v=a}}\sigma(u)\sigma(v)\right|
                   \le N^{3/2+o(1)}.                    \tag{2}
$$
To prove this, the sum of second moments counts ordered quadruples of common sum with $uv$ and $u'v'$ in the same square class. Given $a$ and a squarefree positive $b$, the equation $u+v=a,\ uv=bz^2$ has at most $N^{o(1)}$ solutions uniformly. Indeed
$$
                  (u-v)^2+b(2z)^2=a^2 .
$$
Each solution yields an algebraic integer of norm $a^2$ in the imaginary quadratic field $\mathbb Q(\sqrt{-b})$. By unique factorization of ideals there are at most $\tau(a^2)$ ideals of that norm, since a split prime gives the maximum number of choices. Each has at most six generators up to the specified norm, by the unit bound. Take $z>0$. The divisor bound now proves the assertion. Thus the total second moment is at most $m^2 N^{o(1)}$. Cauchy–Schwarz proves (2).

When using sixteen different $N_i$ we can use the same signs up to the largest $y_i$ and by Markov have all sixteen absolute sums at most $N_i^{1.55}$. Fix such signs. On each plane let $\lambda_{\rm pl}=m^2/R$. At any residue $h$ the total size of the errors in (2), even without imposing the residue condition, is $O(N^{-0.24}\lambda_{\rm pl})$.

## 2. One plane with an index of reduced size

At a large prime $p$ with $\chi_p(u)=\sigma(u)$ on $S$ (choice below), use the ordinary points $(x,x^2/u)$ for $u\in S$, $x\ne0$. Store the residue $u\bmod R$ in one additional digit. Apply exactly the zero correction of F, §4, “The index of a parabola as a digit”, to the $m$ full slopes before taking residues. For each unordered pair of distinct slopes insert opposite points on the vertical axis, one in either class. Choose nonzero heights excluding the finitely many linear coincidences in F. The number of excluded hyperplanes is bounded by a fixed power of $N$, so there is room since $p$ exceeds any fixed power of $N$. At a nonzero target the total number of extra ordered representations over all the slopes is at most ten. Indeed distinct signed heights give at most two ordered patch-patch pairs by the excluded sum equalities. Three distinct height variables participating in mixed pairs would give a forbidden linear relation by eliminating the common target and squared abscissa, as in F. At zero each pair of distinct slopes now gives exactly one. The classes remain disjoint and each has size $p+m-2$. The union has at most $O(m^2)$ points on any affine line.

At a prescribed planar target $(a,b)$ and index sum $h\bmod R$, the total number of ordered representations is
$$
                  \lambda_{\rm pl}(1+O(N^{-0.1})).       \tag{3}
$$
At zero use (1), losing at most $m$ diagonal pairs. At nonzero targets temporarily include all origins. For a pair $u,v$ the number is $1+\sigma(u)\sigma(v)\chi_p((u+v)b-a^2)$. Thus (1) and (2) give the estimate. Removing the origins costs at most $2m$ since the nonzero point fixes its full slope. This still suffices after coarsening the index.

Label each ordinary point by its full slope and the symmetric-pair color of $x/u$ from F, §2. Give each patch point its own label. For fixed integer $H=u+v$ the roots satisfy
$$
             x/u=a/H\ \pm\sqrt{(v/u)(Hb-a^2)}/H .
$$
Group the ratios $v/u$ for that $H$ by quadratic sign. Within a group divide by one representative, then take positive square roots. These ratios of ratios are squares modulo $p$ and are distinct, since $v/u=(H-u)/u$. Use the coloring simultaneously for all these lists with $k=\lceil N^{0.96}\rceil$. The case of a single root needs no coloring. For each $H$ fewer than $k$ indices per sign group can have both roots of the same first color. There are at most $1+2N/R$ possible $H$. Thus the mass in repeated ordered label pairs is at most
$$
    O(k N/R)=O(N^{-0.03}\lambda_{\rm pl}),               \tag{4}
$$
and each pair has multiplicity at most two. The patch labels have no ambiguity. The leading cost in the logarithm of the number of colors per ordinary point is $(\log p)/k^2$. The saving that will pay for this cost is
$$
                 \lambda_{\rm pl}/k^2\le N^{-0.12}.       \tag{5}
$$
Without storing any index the numerator would instead have order $m^2$. Storing the full slope would leave too few partners in (3) for a sparsely populated set of smooth slopes. Both the large sieve and the square-class estimate enter here.

## 3. Uniformity of the coloring and prime choices

Take a large power of two $d$ and set
$$
     A=10^5,\qquad \delta=\exp(-\exp(A d)).
$$
Below we use sixteen successive $N_i$ each a fixed power of $1/\delta$ rounded upwards. The exponents may be large absolute constants. Write $N_*=\max_i N_i$. In this section $Q$ denotes the intended binary radix of a single large digit and $l=\log Q$. We require
$$
            d\le \gamma\log\log l                         \tag{6}
$$
for an absolute constant $\gamma>0$ so small that $2000 A\gamma<1/4$. Then
$$
 \log N_*=O(\exp(A d)),\quad
 y_*=(\log N_*)^{1000}\le(\log l)^{1/4},\quad
 \exp(O(y_*\log y_*))=l^{o(1)} .
$$
These estimates are as $d,l\to\infty$. Constants depending on the sixteen fixed exponents are harmless.

Use independent signs on the primes $\le y_*$ as in (2). Quadratic reciprocity realizes them as $\chi_p$ at one reduced class modulo $8\prod_{2<r\le y_*,\ r\ {\rm prime}} r$. Choose the class modulo 8 to be 1 or 5 as required at 2, and choose nonzero residues modulo the odd primes. This modulus is $l^{o(1)}$. We will take $\log p\asymp l$. Hence the [Siegel–Walfisz theorem](https://wrap.warwick.ac.uk/id/eprint/193926/1/WRAP_Theses_Szabo_2024.pdf#page=26) provides such a prime between $x$ and $2x$ whenever $\log x\asymp l$ here. The same statement with a fixed power of $\log x$ as the modulus bound will apply to an auxiliary prime below.

Here are details ensuring that the overhead in F's coloring lemma is uniform. Use the field generated by the square roots of the square classes of ratios of ratios actually required for the given plane. Its square classes are generated over $\mathbb F_2$ by a subspace on the primes through $y_*$. We can choose a basis represented by squarefree positive integers $n_j$ supported on those primes and square modulo $p$. There are at most $y_*$ generators, of size $\le\exp(O(y_*\log y_*))$. Consequently the monomial basis has size $D\le 2^{y_*}=l^{o(1)}$, each monomial of absolute value at most $\exp(O(y_*^2\log y_*))$ in any embedding. A product of two basis elements is an integer of that same height bound times another basis element.

Use the order on this basis as in F. For the evaluation kernel modulo $p$, the minimum length is at least $p^{1/D}/C$ by the norm argument, with $\log C=O(y_*^2\log y_*+\log D)$. The covering radius is at most $C' p^{1/D}$ with the same type of bound on $\log C'$, by multiplying a short nonzero kernel element of length $O(\sqrt D p^{1/D})$ by the basis. The required maps multiplying by $r_i/r_j$ in F's coloring proof are rational multiples of a single basis monomial. Their denominators can be cleared separately for each pair with logarithmic heights $O(\log N_*+y_*^2\log y_*+\log D)$, by squaring and comparing the rational numbers. A single common multiple is not needed.

Choose an auxiliary prime $\ell$ splitting all the radicals, congruent to 1 modulo the above modulus, of size between $x$ and $2x$ for $x=(C_0p^{1/D})^{1/k^2}$. Here $C_0$ is larger than the coordinate bounds for the translated fundamental cell in F, with $\log C_0=l^{o(1)}$. Then $\log\ell=l^{1-o(1)}$, so Siegel–Walfisz applies and all the required nonzero rational differences stay nonzero modulo $\ell$.

For clarity, in F's lift argument take the number of coarse bins per coordinate digit larger than the products of the preceding lattice, matrix and denominator bounds times $100D\,2^{k^2}C_0$. In particular this absorbs the entire overshoot $\ell^{k^2}/p^{1/D}\le 2^{k^2}C_0$ from taking a prime up to twice the lower endpoint. The bin count can be chosen within a factor two of this requirement since all bounds are positive and at least one. Its logarithm is $l^{o(1)}$. The lift of a residue lies in the translated convex fundamental cell. If two lifted vectors agree in digit parities, their midpoint lies in the same cell and has the digits obtained by averaging. Half-differences for equally colored pairs about the same center are small in each digit. The cleared relations between half-differences therefore hold in the lattice itself by the minimum-length bound, then in each digit separately by the bin choice. After applying the $D$ evaluations modulo $\ell$ one has the symmetric pairs in $k^2$ coordinates used in F. Recording the sum of the norm forms on blocks of lengths $1,3,\ldots,2k-1$ separates all but fewer than $k$ pairs. Indeed in an evaluation with nonzero direction the last nonzero block gives a nonzero odd difference polynomial of degree at most $2k-1$, with the root 0 and both signs of each exceptional multiplier. This is precisely the argument of F, §2. Its total logarithmic cost per point, including the preliminary colors and full slope, is
$$
                 D\log\ell+l^{o(1)}
                    \le \frac{\log p}{k^2}+l^{o(1)}.     \tag{7}
$$
In particular the cost outside the leading term is uniform. The use of smooth slopes in (1)–(5) is what makes this calculation possible at (6).

## 4. Finite digits with growing parameters

We give the quantitative form of F's finite proposition needed here. In addition to (6), assume $d\asymp\log\log l$, with the lower constant allowed very small. Put
$$
       J_l=\exp(\sqrt{\log l}),\qquad T_Q=\lceil\exp(l/J_l)\rceil .
$$
For any list of at most $l^5$ subsets $P$ of $\mathbb Z/Q$, there is a digit set $D_Q$ with a label on each element. Set $\lambda_Q=|D_Q|^2/Q$. Then
* $1\le\lambda_Q\le\delta^{-O(1)}$ and every cyclic sum count is within $(1\pm\delta)\lambda_Q$.
* For a target $v$, list the ordered pairs of labels with their multiplicities and the carry bit $e$ of the representatives satisfying $x+y=v+eQ$. There are at most $Q^\delta$ different lists over all $v$. At a fixed target the two labels determine the carry, each entry has weight at most $2^{16}$, and at most $\delta\lambda_Q$ occurrences are in entries with weight greater than one.
* Writing $R_{D,P}$ for the mixed cyclic sum count, uniformly for every supplied $P$, label class $D'$ and target,
$$
 R_{D_Q,P}\le l^4(1+|P|/\sqrt Q),\qquad
 R_{D',P}\le 20(J_l+|P|/(\sqrt Q\,T_Q)).                 \tag{8}
$$

### Assembling the finite digit

Use the construction in F, §4, with $R_i$ in place of the index-digit sizes, and $m_i$ still the actual numbers of slopes. Thus $I=\prod_i R_i$ and the inner period is $q=I f^{33}p^{32}$. Take $f,B=\lceil\delta^{-3}\rceil$ (both equal) and choose $p$ in the class specified in §3 with $B\le Q/q\le 2^{33}B$. This follows by taking $x=(Q/(2^{32}B I f^{33}))^{1/32}$ and $x<p\le2x$. The parameters $N_i$ are $\lceil\delta^{-a_i}\rceil$, with sufficiently large fixed exponents increasing as specified below, so indeed $\log p\asymp l$.

Store the sixteen residues of the slope indices, then one unrestricted digit of radix $f$, then 32 digits of radix $pf$. A raw digit is $x+pj$ with $0\le x<p$ and $0\le j<f$. After an invertible linear change on the 32 low coordinates, each successive pair must belong to its plane in the required slope residue class, translated by a vector depending only on preceding pairs. We may recover the full slope uniquely by disjointness. The number of accepted words in the inner period is
$$
                 f^{33}\prod_i m_i(p+m_i-2),
$$
so the inner mean is $(1+o(\delta^2)) f^{33}\prod_i\lambda_{{\rm pl},i}$, where $\lambda_{{\rm pl},i}=m_i^2/R_i$. At each node of the pair tree the required sum of slope residues modulo $R_i$ is fixed by the previous carries. Equation (3) applies. The unrestricted buffer and the 32 fillers give lower and upper factors $(f-1)^{33}$ and $(f+1)^{33}$, by F's carry calculation, unchanged by coarsening the slope index. Thus the relative error is $O(1/f+\sum_i N_i^{-0.1})+o(\delta^2)$.

Record the full planar labels as well as buffer and fillers. For fixed target the slope residues and filler labels recover carries in order, each plane has at most two solutions per ordered label pair given its prefix, and the first plane where two solutions differ must repeat a label pair. Marking that plane and applying (4) gives a repeated fraction $O(\sum_i N_i^{-0.03})$. Repeat the inner set to length $Q$, recording also copy index and the half of $[0,Q)$, just as in F. This changes relative errors by $O(1/B)$ since the two ordinary-sum intervals have total length $Q$ and each loses at most one inner period. It fixes the carry with no increase in multiplicity. The number of possible choices per word outside the planar labels (before the appended color below) is polynomial in $1/\delta$. The resulting $\lambda_Q$ is between 1 and $\delta^{-O(1)}$.

### Old sets and list count

F's weighted projection lemma (§3) and its application to old sets (§4) are uniform with a polynomial dependence on the sizes used here. To see the dependence explicitly, the initial point bounds, plane size divided by $p$, line bounds and normalized mass bounds there are all at most $\delta^{-O(1)}$. For the pushed-forward mass use at most $(2^{33}B+1)I f^{33}$ antecedents per vector, ignoring the slope conditions. The variance and noncollinear-triple estimates multiply these bounds at most cubically. Markov costs $O((\log p)^6)$ for the list of tests. The final triple budget is $\delta^{-O(1)}(\log p)^6p^{-4}<1$. At each of the six translation steps the row sizes, means, and thresholds in F are formed by a bounded number of additions and multiplications of these constants and absolute powers of $\log p$. The resulting bound is $\delta^{-O(1)}(\log p)^3(1+|P|/\sqrt Q)$, by the same table in F, hence the first estimate of (8). Here $\log(1/\delta)=o(\log l)$.

Append a uniformly and independently chosen color from $T_Q^2$ possibilities at each point. For a fixed target, old set and color the number of hits has binomial mean at most $l^4(1+|P|/\sqrt Q)/T_Q^2$. With $z$ the second upper bound in (8), $e\mu/z\le T_Q^{-1/2}$. The upper-tail probability is at most $T_Q^{-z/2}\le Q^{-10}$. A union bound gives (8). Refining labels cannot increase repeated mass.

To record a list use F's two trees of inner targets for each possible carry pattern. The number of children at plane $i$ is at most $2\lambda_{{\rm pl},i}$ by (3). Record the planar labels at each child. The log cost by (7), including the bounded number of carry patterns, is at most
$$
 C l \sum_i
 \left(\prod_{j<i} 2\lambda_{{\rm pl},j}\right)
               N_i^{-0.12} + l^{o(1)} .
$$
For the leaf choices, append all possible completions, including copies, half bits, filler digits and the final auxiliary color pair. Their total cost is at most $\delta^{-O(1)}(1+\log T_Q)$ plus $l^{o(1)}$. This is $o(\delta l)$ since $\log(1/\delta)=o(\sqrt{\log l})$. For instance take $a_1=1000$ and $a_i=1000(1+\sum_{j<i}a_j)$. By (5) and $\lambda_{{\rm pl},j}\le N_j^2$ the whole leading cost is $o(\delta l)$, and the flatness and repeated-mass errors above are $o(\delta)$. This completes the finite assertion.

## 5. The schedule and the scale of the weights

Follow F, §5. In epoch $k$ partition the bit positions from $2^k$ to $2^{k+1}$ into $d_k$ equal steps. Choose $d_k$ to be the largest power of two at most $(\gamma/4)\log k$, starting sufficiently late. The gaps between doublings tend to infinity. Write $b_j$ for the successive bit endpoints, $X_j=2^{b_j}$, and stage $j$ for $[X_j,X_{j+1})$. Set $L=\log X_j$ and $d=d_k$ for its current epoch. Then
$$
 d\asymp\log\log L,\qquad
 \log(X_{j+1}/X_j)\asymp L/d .
$$
The constant $\gamma$ is fixed as in (6).

Above the cut $M_j=X_{j-2}$ the positions are free. In an epoch with unchanged $d_k$ merge the old equal-length digits in consecutive pairs, one merger per stage from the bottom up. The pair being merged is free for one stage and receives its new restriction in the next. In a doubling epoch no mergers are needed. A step descending below the cut receives its restriction unless free for a merger. For details including initialization see the schedule in F. In particular the partition only coarsens, two neighboring stages have at most $O(L/d)$ bits within the lower positions where either side is free, and a common restriction is used unchanged. There are at most $4d$ lower digits, with $L/(4d)\le\log Q\le L/d$, created in the current or two preceding epochs.

At creation use the finite construction of §4 with the creation epoch's parameter. Condition (6) holds since $\log\log l\sim\log k$. Supply the old tests of F, §5. For each previous dyadic interval $[Y/2,Y)$ within an earlier stage, project the old support extended down to zero to the given digit, both with and without fixing the old free bits to zero. The fixed-bit version translates when given prescribed free values. Include $[0,2^{\lfloor(\log Q)^{0.95}\rfloor})$ for the small-summand test. The number of tests is $O(L)\le l^5$. Use the resulting labels and masks throughout the lifetime of each restriction.

We collect the uniform bounds for current and neighboring stages. Set $\delta_*=\exp(-\exp(A d/4))$. Every restriction has tolerance at most $\delta_*$. For $G=2^{100d}$,
$$
 d\delta_*=o(1),\qquad
 \log(1/\delta_*)/G\longrightarrow\infty,\qquad
 \prod_Q\lambda_Q=L^{o(1)},\quad
 \prod_Q J_{\log Q}=L^{o(1)},\quad
 \min_Q\log T_Q\ge L^{0.96}.                            \tag{9}
$$
Here the products run over current restricted positions. Indeed $d\exp(A d)=o(\log L)$ by the choice of $\gamma$, and $d\sqrt{\log L}=o(\log L)$. If a neighboring stage across a doubling uses up to twice as many positions, constants in the products are immaterial. For the weight bound $G$ we always use the later stage, so at most $4d$ common positions contribute. As in F, successive column comparisons can use the later epoch's $d$ since the gaps between doublings exceed three epochs.

For part 2 put $g$ equal to the desired function, making arbitrary bounded positive assignments at small integers. For part 1 take
$$
                     g(x)=C_0\log x/\log_3 x
$$
on the tail, with $C_0$ a sufficiently large **fixed** constant to be chosen. Set $w(x)=\sqrt{g(x)/(\pi x)}$. For both choices
$$
 \sum_{x=1}^{n-1}w(x)w(n-x)\sim g(n).                   \tag{10}
$$
By the uniform convergence theorem for slowly varying functions on compact ratio intervals, the central portion divided by $g(n)$ tends to the corresponding beta integral divided by $\pi$. Potter's bound, for example $g(x)/g(n)\ll(n/x)^{1/2}$ for $1\le x\le n$, bounds the normalized tails by $O(\alpha^{1/4})$ for $x\le\alpha n$ and its reflection. The same conclusion for the explicit choice is elementary. All estimates of the form $O(g(n))$ following just from (10) may use an absolute constant eventually, even when the starting point depends on the function.

Let $S_j$ denote the support in stage $j$. Write $F_j$ for the product of restricted radices and $\rho_j=\prod_Q |D_Q|/Q$. As in F, select elements of $S_j$ by independent Bernoulli variables indexed by the stage, entire top $\lfloor x/M_j\rfloor$, entire free merger digit if present, and the labels of the restricted digits. Use the same bit at all occurrences of one index. Its parameter is
$$
 p_j(x)=w(M_j\lfloor x/M_j\rfloor)/\rho_j
                    =(1+o(1))w(x)/\rho_j .
$$
The estimate is uniform by slow variation since $M_j/X_j\le\exp(-\Omega(L/d))$. These probabilities are at most $\exp(-\Omega(L/d))$ since $F_j\le M_j$, $\rho_j\ge1/\sqrt{F_j}$ and $g(x)\ll\log x$. Start sufficiently late. Denote the selected sets by $A_j$.

## 6. Neighboring stages and the endpoint order of growth

We check the changes to F, §6. For $i=j$ or $j-1$ and target $n$ put
$$
       B_{ij}(n)=\sum_{\substack{x+y=n\\x\text{ in stage }i,\ y\text{ in stage }j}}
                               w(x)w(y).
$$
Our claim is that almost surely, uniformly over the targets, for each fixed $\epsilon>0$ in part 2 and for one sufficiently small fixed $\epsilon>0$ in part 1,
$$
                |r_{A_i,A_j}(n)-B_{ij}(n)|
                             \le\epsilon g(n)            \tag{11}
$$
for all sufficiently late stages. Only $X_j\le n<2X_{j+1}$ need be considered.

Use whole columns of common width $M=M_j$, and write $n=Ms+v$, $0\le v<M$. The top indices $a,b$ satisfy $a+b=s-e$ with $e=0,1$. In each column the weights are asymptotically constant uniformly since even the smallest index tends to infinity. The cyclic count of supported lower pairs is $(1+o(1))M\rho_i\rho_j$ by the common-digit product with either incoming carry and (9). The sum using product weights $p_i(x)p_j(y)$ differs from $B_{ij}(n)$ by $o(g(n))$. In fact in the interior, the two possible partner columns are adjacent so their weights have ratio $1+o(1)$, and both lower carries together give the cyclic count. At most two boundary columns lose a partner. Each column pair has majorant
$$
          O(Mw(Ma)w(Mb))\ll L/\sqrt{ab}
                        \le\exp(-\Omega(L/d)).
$$
The sum of the majorants is $O(g(n))$ by comparison with the full convolution (10), allowing a shift by at most one column at the boundaries. For an interior $a$, pair every one of its $M$ unconstrained integers with its unique partner in the two adjacent opposite columns. Their total weight is $(1+o(1))Mw(Ma)w(Mb)$ for either partner column, by slow variation at adjacent columns. This dominates both majorants up to a constant, with no comparison between $g(Ma)$ and $g(n)$ required. These estimates apply to product weights even where events are dependent.

For precision we recall the probabilistic reduction in F. Regard a column pair as a graph whose vertices are the independent bits and whose edge weights count actual representations. Use $a<b$ for distinct columns in a self comparison, restoring the second order later. For fixed carry $e$ these graphs are independent over distinct column pairs. With $\mu$ the sum of products over distinct edges and $\Delta$ the maximum sum of neighboring bit probabilities, both are $\le\exp(-\Omega(L/d))$ in a single graph. For $\mu$ use the preceding majorant. For the degree estimate an opposite stage $r$ has free choices with product of radices $M/F_r$ below the cut. A common restriction allows at most $2\lambda_Q$ pairs, and opposite free positions facing a fixed-side restriction allow at most $\sqrt{Q\lambda_Q}$ choices. Positions with a fixed free value determine their partner. Thus there are at most $L^{o(1)}\sqrt{M/F_r}$ neighbors, each with probability $O(\sqrt{L F_r/(M b')})$ for opposite column $b'$. This proves the claimed bound.

An edge has weight at most $G$ since only common restrictions cause ambiguity. A repeated edge must pass through a repeated list entry. Mark that digit and bound the other extensions by the cyclic estimates to obtain total expected product weight $O(d\delta_* g(n))$ for all repeated edges. This uses each column majorant before fixing the final carry. For an equal-column self comparison the reversal can double the weight. There are at most two equal-column possibilities before fixing the carry, and loops account for $L^{o(1)}$ representations deterministically by fixing identical free digits and using the common cyclic bounds.

For a simple graph the probability of a matching or star of size $t$ is at most $(\mu^t+2\mu\Delta^{t-1})/t!$. In their absence there are fewer than $2t^2$ edges. The expected number of ordered pairs of different successful edges is at most $\mu(\mu+2\Delta)$. With $t=\lceil L^{1/5}\rceil$ these estimates show that, except on a summable event over the stages, discarding equal columns and all column pairs with multiple distinct hits costs at most $O(G t^3)+L^{o(1)}=o(g(n))$ for every target. Indeed no column pair has $2t^2$ edges and fewer than $t$ independent column pairs per carry have multiple hits since their summed probability is $\exp(-\Omega(L/d))$. Their failure bounds $\exp(-\Omega(t L/d))$ absorb even $\exp(O(L))$ targets and columns. The loss in product mean is negligible by the same second-moment estimate multiplied by $G$, plus the equal-column majorant.

The remaining random variables give the edge weight on exactly one successful edge, zero otherwise. Do not condition on the preceding high-probability events. Their sums over disjoint column pairs are independent sums for each carry. The graph is specified by the top sum, the target bits in noncommon positions, and both incoming-carry lists at common positions together with the zero-digit flags. Thus the logarithm of the number of simultaneous tests is at most
$$
                    C_1 L/d+O(d+\delta_*L)\le C_2 L/d     \tag{12}
$$
for absolute constants, by the finite assertion. This count includes the choice of self or neighboring comparison and carry. Column indices, the label names and the bit parameters coincide for identical records.

For the weight-one portion the mean is at most $C_3 g(n)$ with an absolute $C_3$ eventually. Bernstein gives a failure probability at deviation $\epsilon' g(n)$ of at most $2\exp(-c_{\epsilon'}g(n))$, where $c_{\epsilon'}>0$ is independent of $C_0$. For the remainder, of total mean $O(d\delta_*g(n))$ and individual bound $G$, the probability of exceeding $\epsilon' g(n)$ is at most
$$
                (C_4d\delta_*/\epsilon')^{\epsilon' g(n)/G}.
$$
Its exponent in absolute value divided by $g(n)$ tends to infinity by (9). Use a target with least $g(n)$ per record, since the random variables and means are identical. In part 2, $\min g(n)/(L/d)\to\infty$ over the indicated stages. In part 1, this ratio is at least $c_5 C_0$ with $c_5>0$ fixed by the schedule. Choose $\epsilon'=\epsilon/100$ and in part 1 take $C_0$ sufficiently large **after** fixing $\epsilon$. The union bound from (12) is summable since $L\asymp 2^k$. Restoring orders and carries proves (11). In part 2 use a countable sequence of errors tending to zero.

## 7. Remote stages and conclusion

We spell out why the distant-stage error in F, §7 is still a power saving. In its notation, take $i\le j-2$ and dyadic intervals of upper endpoints $Y,Z$ in the two stages. Write
$$
 U=Y/F_i,\quad V=Z/F_j,\quad W=Z/M_j,\quad W_0=\max(1,Y/M_j).
$$
Here $W_0/W\le X_{j-1}/X_j\le\exp(-\Omega(L/d))$. In the four rows of F's counting estimate $(*)$ one may still take factors $B_L=L^{O(d)}$, $P_L=L^{o(1)}$. Explicitly, the respective upper bounds on the number of supported pairs, before sampling, at one target are
$$
\begin{array}{c|c}
 \text{bits specified}&\text{bound}\\ \hline
 \text{neither}& B_L\sqrt{UV W_0/W}\\
 \text{earlier}& B_L\sqrt{V W_0/W}\\
 \text{later}& P_L(1+\sqrt U/T_{\min})\\
 \text{both}&P_L .
\end{array}
$$
Here $T_{\min}$ is the minimum from (9). To see the dependence, for each lower digit of the later stage let $u$ be the number of possible earlier free strings in that digit after extending the dyadic interval down to zero. Let $K_Q$ be the product of $\sqrt{\lambda}$ for the earlier restricted positions it contains. They occur whole by coarsening. The old projection has size at most $K_Q\sqrt{Q u}$, or $K_Q\sqrt Q$ up to translation if the old bit is fixed. Over all positions $\prod K_Q\le\sqrt{\prod_{\rm old}\lambda}=L^{o(1)}$ by (9) at the earlier epoch. The bound is uniform for older scales by monotonicity of the upper envelopes in the later scale.

At a new later restriction, (8) gives local bounds $L^5K_Q\sqrt u$, $L^5K_Q$, $rK_Q(1+\sqrt u/T_Q)$, $rK_Q$ with $r=100\exp(2\sqrt{\log L})$. An unchanged restriction costs at most $2\lambda_Q$, also below $r$ by (6) and (9). At a later free lower position the four factors are $K_Q\sqrt{Qu}, K_Q\sqrt Q,1,1$, and at its top they are $W_0,1,1,1$. Multiply, using $\prod u=U$ including the top, the free lower radix product $V/W$ and
$$
 \prod(1+\sqrt u/T_Q)\le 2^{4d}(1+\sqrt U/T_{\min}).
$$
Since $r^{O(d)}=L^{o(1)}$, this gives the table.

For $\log Y\ge L^{0.8}$ form the one bipartite graph of all these earlier intervals against stage $j$ at target $n$. Each bit belongs to only one dyadic interval, since it fixes its top. Its probability is $O(\sqrt{L/U})$ or $O(\sqrt{L/V})$. The table yields $\mu\le\exp(-\Omega(L/d))$ and $\Delta\le\exp(-L^{0.75})$ after summing the polynomial number of intervals. For the latter use $\log U\ge L^{0.78}$ from the two free preceding steps at stage $i$ and $\log T_{\min}\ge L^{0.96}$. For a fixed later bit the relevant bound is $O(P_L\sqrt L(U^{-1/2}+1/T_{\min}))$. Apply the matching and star bound with $t=\lceil L^{2/5}\rceil$. Uniformly over $\exp(O(L))$ targets this costs at most $2t^2 P_L=L^{4/5+o(1)}$ actual representations outside a summable event.

For smaller $Y$ ignore earlier selections. At a fixed target at most $\exp(L^{0.8})$ later bits matter and each has probability $\le\exp(-\Omega(L/d))$. The chance of $\lceil L^{1/5}\rceil$ selected bits is again small enough to sum after union over targets. Each bit permits at most $L^{o(1)}$ representations, by the tiny test in §5 at the lowest later restriction via (8), or uniqueness if the lowest digit is free. This proves a total remote bound $L^{4/5+o(1)}=o(g(n))$ for $X_j\le n<2X_{j+1}$.

Finally choose one outcome satisfying the almost-sure assertions and let $A=\bigcup A_j$. For $X_j\le n<X_{j+1}$ the larger summand belongs to $j$ or $j-1$. Keep the two self terms and the two consecutive-stage terms with those larger stages, doubling the latter. The remaining actual terms are negligible as just proved. In the deterministic convolution they have one argument below $X_{j-1}$, and cost $O(\log n\sqrt{X_{j-1}/n})=o(g(n))$. With (10) and (11) this proves part 2. For part 1 take, for example, $\epsilon=1/100$ in (11) and the previously specified large $C_0$. The resulting bounds imply the asserted comparability.

## Interpretation

The motivating problem is [I. Z. Ruzsa, *On a probabilistic method in additive number theory*, printed pp. 77–78, Problems 2.7–2.8](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76). His (2.13) places the representation count between two positive multiples of a prescribed function eventually everywhere. He asks whether this is possible at a smaller order than $\log n$, giving $\log n/\log\log n$ as an example. The earlier Davis result already addresses this general existence question. Davis's subsequent endpoint announcement is credited above. It is also a quantitative extension of F, whose method already suggests some unspecified slowly decreasing fraction of $\log n$. No first-discovery or prize claim is made.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
