# Flat cyclic sum counts with bounds on simultaneous progression tests

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Written.** This is a finite lemma inspired by work on Erdős 66. The infinite logarithmic limit was obtained separately by other researchers.

[Results index](../../README.md)

Candidate lemma motivated by [Erdős #66](https://www.erdosproblems.com/66). This is a finite statement. For the infinite limit see [Fang and MathLab](https://github.com/F1Justin/MathLab/tree/main/papers/editions/erdos-66-limit).

## Statement

Fix $0<b<A$, an integer $m\ge 1$ and $0<\epsilon<1$. Let $X$ tend to infinity. We may choose an odd integer $s$ and arbitrarily large odd primes $p$ to make periods
$$
 q=(sp)^{32},\qquad X^b\le q\le X^A.
$$
For simultaneous coprime tests, choose a fixed finite list of sufficiently large, pairwise coprime odd $s_i$ and distinct primes $p_i$ larger than all of them. These primes exist in the required ranges by Bertrand's postulate for large $X$. For each of at most $X^A$ periods (repetition allowed) there is a set $D_i\subset\mathbb Z/q_i$. It has the following three properties, with all constants allowed to depend on the fixed parameters and the finite list of choices of $s_i$.

1. $|D_i|=(D+o(1))\sqrt{q_i}$ for a fixed $D=D(s_i,\epsilon)$. For any two masks constructed with the same $s,p$ (including the same mask twice) and any $z$, the number of ordered pairs summing to $z$ is within $(1\pm\epsilon)D^2$.
2. Impose at most $m$ tests, using **distinct indices**. For $0\le u<L\le X^A$, test whether
$$
 a_i+d_i u\bmod q_i\in D_i
$$
for every index. Here $a_i$ and the units $d_i$ are arbitrary. We require the tested periods to be pairwise coprime. Write $E=L/\sqrt{\prod_i q_i}$. The number passing is
$$
 O\left(E+\frac{\log X}{\log(2+(\log X)/E)}\right)
$$
for $L\ge1$. In particular it is bounded by a constant for $E\le X^{-\eta}$ with any fixed $\eta>0$, and by $O(\log X/\log\log X)$ when $E$ is bounded.
3. The probability of failure can be made at most $X^{-B}$ for any fixed $B>0$ by increasing the implicit constants in (2), in the random construction below. The flatness assertion is deterministic.

The factors $s_i$ should all be sufficiently large in terms of $\epsilon$. All interval lengths are integers. Empty intervals can be discarded.

## Ingredients and attribution

The finite parabola estimate and its carry construction appear in [MathLab, Prescribed logarithmic counts for sums of two integers, §5](https://hexagonmath.org/pdf/2612.01081v1#page=11). The idea of a succession of planar masks with vertical translations determined by earlier coordinates is from [Asaka Astronage, A thin asymptotic basis with sublogarithmic representation function, §§2–4](https://hexagonmath.org/pdf/2612.00888v1#page=3). We use the order of the **actual digits** to take advantage of the progression conditions. This permits an induction on the number of tests, including a bound on the largest contribution made by one randomly translated mask. We have not established publication priority for this lemma.

### A single plane

Given small fixed $\rho>0$, for every sufficiently large odd prime $p$ take a planar set $U_p\subset\mathbb F_p^2$ with $|U_p|=kp+O_k(1)$, every vertical line containing $O_k(1)$ points, and sum counts in $(1\pm\rho)k^2$. Here $k$ is a sufficiently large fixed integer. To recall the construction, use $k$ parabolas $y=x^2/t$ for consecutive parameters $t$ with no zero parameter or pair sum. Remove their common origin. At $(a,b)$ the labeled pair count from parameters $t,v$ is
$$
 1+\chi(tv)\chi((t+v)b-a^2),
$$
with $\chi$ quadratic and $\chi(0)=0$. Grouping by $t+v$, the sum of absolute inner character sums can be made $O(k^{3/2})$ by choice of the initial parameter. Indeed the sum of their second moments, averaged over a common shift, is at most $2k^2+O(k^3/\sqrt p)$ by the degree-four Weil bound for the distinct unordered pairs. Cauchy–Schwarz gives the claim. At any nonzero target deleting the origin costs at most $2k$. At zero the remaining count vanishes. Add $\lfloor k^2/2\rfloor$ random symmetric pairs to repair zero. With probability tending to one all new points are distinct, have distinct first coordinates and avoid the old set. All sums of two new points at nonzero targets have multiplicity at most two, by avoiding finitely many nontrivial linear relations. With high probability no translate of the negative old set contains points from three distinct new pairs, by a union bound $O_k(p^2p^{-3})$. Hence mixed counts increase any target by at most eight. Fix a successful choice. The same set is used for all copies of this prime.

### Digits

Let $P=(sp)^2$. Label base-$P$ digits from 1 to 16 starting at the units. An individual digit is
$$
 x+p j+sp(y+p l),\qquad 0\le x,y<p,\quad 0\le j,l<s.
$$
Accept it if $(x,y)$ belongs to the translate of $U_p$ by $(0,c)$. The translation $c$ is independent uniform in $\mathbb F_p$ for each index, digit position, and possible string of **earlier full digits**. Accept the integer if all digits pass. Thus $D=(ks)^{16}$.

For any two vertical shifts and any digit target, the count modulo $P$ lies between $s(s-1)(1-\rho)k^2$ and $s(s+1)(1+\rho)k^2$. Indeed for target middle digit $j_0$ and carry $\delta\in\{0,1\}$ from the $x$ sum, the two possible carries into $y$ give $j_1+j_2=j_0-\delta$ or $j_0-\delta+s$. Their counts are between $j_0$ and $j_0+1$, and between $s-j_0-1$ and $s-j_0$, respectively. Each choice has exactly $s$ possibilities for the top two $l$ digits combined, meaning $s$ choices of the ordered pair $(l_1,l_2)$. The two planar targets are translated by fixed amounts. At each depth the incoming carry is known once the lower digits have been chosen. Multiplication proves (1) by taking $\rho$ small and $s$ large. A specified digit at a new prefix passes with probability at most $C/p$.

## Uniform bound for the progressions

Write $T=\log X$. We repeatedly use this elementary tail estimate. If independent random variables in $[0,M]$ have sum with mean at most $\mu$, their sum is
$$
 O_J\left(\mu+\frac{M T}{\log(2+MT/\mu)}\right)
$$
except with probability $X^{-J}$. For positive $v>\mu$ the upper-tail bound is at most $(e\mu/v)^{v/M}$, by convexity of the exponential on $[0,M]$ and Markov's inequality. Substitution gives the display, treating $\mu=0$ separately. We can always weaken the bound to $O_J(\mu+MT)$. The two assertions also hold conditionally with deterministic upper bounds on $M,\mu$ for the given history.

Induct on the number of tests. For no tests the count is $L$. Choose a last test with modulus $P^{16}$ and fix all other masks, assuming the estimates for those tests on all progressions. Let
$$
 E_0=L/\sqrt{\prod_{\mathrm{other}}q_i},\qquad
 E_t=E_0p^{-t}\quad(1\le t\le16).
$$
Thus $E_{16}=s^{16}E$. Let $Z_t$ count integers passing all other masks and the first $t$ digits of this mask.

For one specified prefix of $a$ digits of the last test, the eligible integers before any tests form a residue class modulo $P^a$. In that class, reindexing the other tests gives progressions with unit steps since the periods are coprime. The induction hypothesis bounds their count by
$$
 O(E_0p^{-2a}+T).
\tag{1}
$$
The possible rounding of $L/P^a$ contributes at most one to the new normalized length. If $E_0p^{-2a}\le X^{-\eta}$ the same count is $O_\eta(1)$. For the latter assertion either $L<P^a$ and the class has at most one element, or the class length is at most $2L/P^a$ and induction applies.

Count the first two digits directly by summing (1) over at most $O(p^2)$ allowed prefixes, giving $Z_2\ll E_2+p^2T$. For $t\ge3$, condition on the first $t-1$ levels. Contributions of different surviving prefixes are independent. By (1) each contributes at most $M_t\ll E_0p^{-2t+2}+T$, and their sum has mean at most $C Z_{t-1}/p$. Thus for $t=3$ we get $Z_3\ll E_3+pT+T^2$ since $M_3\ll E_3/p+T$ and $T/p=o(1)$. For $4\le t\le15$ this yields $Z_t\ll E_t+T^2$. All these estimates are valid simultaneously.

Finally $\mu_{16}\ll E_{16}+T^2/p$, and $M_{16}\ll E_{16}p^{-14}+T$. If $E_{16}\ge p$ the crude tail estimate gives $O(E_{16})$. Otherwise (1) gives the stronger $M_{16}=O(1)$ as $p^{-13}$ is a negative power of $X$. The sharper tail estimate now gives (2). In absorbing $T^2/p$, note that if $E_{16}\le T^2/p$ both this quantity and $E_{16}$ are at most a fixed negative power of $X$, and the claimed bound is at least a positive constant for nonempty intervals since $E\ge X^{-Am/2}$.

There are polynomially many choices for every test (including the index, residue and unit), length, subset and depth. Take $J$ larger than the total exponent plus $B+2$, and union bound. Conditioning is only on masks other than the last and earlier digit levels of that mask. The induction failures for the other masks can be charged once over all smaller families. This proves (2) and (3).

## Limits

For a single scale a periodic mask gives accurate pair counts on long intervals. For masks on different coprime periods this lemma gives only an upper bound on overlap. When the overlap normalized by its expected density is of constant order, an upper bound growing like $\log X/\log\log X$ leaves a large gap. Proving a uniform asymptotic at the logarithmic threshold requires additional work.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
