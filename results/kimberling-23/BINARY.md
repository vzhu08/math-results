# A single test on the binary digits

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#special-numbers) · [Study index](../../VERIFY.md#december-15-studies)

Here is a membership version of the [answer to Kimberling 23](CATALOGUE.md).
The input for $|r|>1$ is the ordinary binary expansion of $x=1/|r|$
(use trailing zeros for dyadic rationals). It gives a sequence of natural
numbers that either stabilizes or tends to infinity.

Fix once and for all an enumeration of the finite specifications in the
answer, for instance by total degree plus sum of absolute coefficients
plus $B+k$, breaking ties lexicographically. Each check is finite and
there are infinitely many passing specifications (use $P=1,Q=1-bz$
for integers $b\ge2$). Start numbering at 1.

At stage $m\ge1$, set $M=2^m$ and let $X$ be the integer given by the
first $m$ digits. For each of the first $m$ specifications set
$$
 H=\max |p_i|+\sum |q_i|+1,\qquad R=2^{\lceil m/2\rceil}.
$$
Starting with zero registers at negative indices, compute least nonnegative
residues
$$
       v_i=\left(-p_i X-\sum_{j=1}^{h}q_jv_{i-j}\right)\bmod M
       \qquad (i\ge0,\ H^{2(i+1)}\le M).
$$
Pass if each $v_i\le X+R+1$ or $v_i\ge M-R$. Output the first passing
number, or $m+1$ if none pass. Each fixed specification takes only $h$
registers of $m$ bits plus working storage, and $O_{P,Q}(m)$ arithmetic
operations. No unknown digit string is supplied to the test.

**The slope qualifies exactly when these outputs are bounded.**

To see this, for a fixed specification put $u_i=[z^i]P/Q$ as in the proof.
By coefficient comparison $|u_i|\le H^{i+1}$ by induction, and
$v_i\equiv-Xu_i\bmod M$. For all tested $i$,
$|Xu_i-Mxu_i|\le\sqrt M$. Thus if
$$
             -xu_i\bmod 1\ \in[0,x] \quad\text{for every }i,       \tag{4}
$$
the specification passes at every stage when included, since
$Mx<X+1$. If (4) fails at one index, its distance on the circle from the
closed arc is positive. This index is eventually always tested and the
normalized tolerances tend to zero, so the specification eventually always
fails.

For a witness as in the necessity proof, $-xu_i\bmod1=x e_i$ and
(4) holds. Conversely (4) gives integers $N_i$ with
$0\le N_i-xu_i\le x$. The growth and sufficiency proof applies, including
its separate treatment of rational slopes. Early $N_i$ may have either sign.
It follows that the output stabilizes at the first successful specification
if any exists and otherwise tends to infinity.

## Size of the set

In any open subinterval of $0<x<1$, the set passing the boundedness test
has measure zero but Hausdorff dimension one. In fact it is a countable
union of closed sets of dimension strictly below one.

Fix a specification and restrict (4) to $1/j\le x\le 1-1/j$, $j\ge3$.
This is closed. Every sufficiently short interval of length $s$ contains
a gap of length $\ge c s$ in this set. Indeed the positive tail $u_i$
tends to infinity with bounded successive ratios, say at most $C$. Take
the first tail term $\ge 2/s$, so it is at most $2C/s$ for small $s$.
A full period of $-u_i x$ modulo one fits in the interval and a fraction
$1/j$ of that period is forbidden. One may take $c=1/(4Cj)$.
Subdivide each short interval into $K>2/c$ equal children. At least one
whole closed child is missed, giving dimension at most
$\log(K-1)/\log K<1$ by iteration. This also gives measure zero directly.

For the reverse dimension bound fix $0<A<C'<1$ inside the desired interval.
For each sufficiently large integer base $b$, fix a finite initial digit
string whose full base-$b$ interval lies in $(A,C')$. Allow every subsequent
digit independently among the largest $d=\lfloor bA\rfloor$ digits.
For $n$ at least the prefix length $\ell$, write $b^n x$ as its integer
prefix plus the unreduced tail $s_n$. The geometric series bounds give
$(b-d)/(b-1)\le s_n\le1$. Thus
$\{-b^n x\}=1-s_n\le(d-1)/(b-1)\le A<x$, including a tail of all
$b-1$ digits. This proves (4) for $P=b^\ell,Q=1-bz$, taking
$B=b^\ell$ and power one in the finite test.
The resulting set has dimension at least $\log d/\log b$.
Indeed uniform independent choices give each depth-$n$ cylinder after
the prefix mass $d^{-n}$. Intervals of at most that cylinder length
meet at most three cylinders, giving mass at most a constant times length
to the stated exponent by choosing consecutive scales. Summing over
covers proves the bound, which tends to one. Reciprocation on compact
subintervals preserves dimension and nullity.

This size statement concerns the full union. It gives no finite decision
time for an arbitrary real.
