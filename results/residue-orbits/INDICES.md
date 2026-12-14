# How large can the index of a Lucas term in a prescribed square class be?

**Vincent Zhu** · Research direction · 14 December 2026

GPT-6.3 Astra contributed the argument, literature comparison and tests.

Let $P>0$, $Q\ne0$ be coprime integers with $P^2-4Q>0$. Set

$$
U_0=0,\quad U_1=1,\qquad V_0=2,\quad V_1=P,
\qquad X_{j+2}=P X_{j+1}-Q X_j
$$

for both sequences. Write $\operatorname{sf}(N)$ for the positive
squarefree integer $d$ such that $N=d y^2$ for some integer $y$.
This keeps only the primes occurring to **odd** exponent.

**Theorem.** If both parameters are odd, or if $|Q|=1$, then for
every $m\ge1$, writing $d=\operatorname{sf}(U_m)$,

$$
\boxed{m\le 12d^2.}
$$

The constant 12 is attained at $U_{12}(1,-1)=144$. For $|Q|=1$
and $d>1$ we have $m\le4d^2$. For $Q=1$ there is also a bound
$m\le 8d \max(3,P^+(d))$, where $P^+(1)=1$ and $P^+$ otherwise
denotes the largest prime factor.

In these families a fixed square class allows only finitely many
triples $(m,P,Q)$ with $m\ge8$, with no prescribed prime support
for the index. For each fixed $Q$ satisfying the family restrictions,
finiteness is effective from $m\ge4$ onward. The proof below also
gives divisibility restrictions substantially narrower than the
numerical bound.

## Inputs on squares

We use the following known results.

- For odd parameters, [McDaniel and Ribenboim as collected in
  Ribenboim, Theorems U1, V1, V2 and SCU](https://publi.math.unideb.hu/paper/512/download/10_5486_PMD_1999_1988.pdf#page=5)
  give the following restrictions. A square $U_m$ has
  $m\in\{1,2,3,6,12\}$. For $b\ge1$ and prime $\ell\ge5$,
  neither $U_b U_{b\ell}$ nor $U_b U_{b\ell^2}$ is square.
  Also $U_b U_{3b}$ is nonsquare when $3\mid b$. The only
  possible positive indices for a square $V_j$ are $1,3,5$,
  and for twice a square they are $3,6$. A square $V_5$
  requires $5\mid P$.
- For $|Q|=1$ we use the lists of Mignotte–Pethő, the Fibonacci
  square theorem and Nakamula–Pethő, summarized in
  [Bremner and Tzanakis, p. 262](https://www.impan.pl/shop/publication/transaction/download/product/83425#page=2).
  At indices $j\ge4$, the square cases $(P,Q,j)$ are
  $(338,1,4),(3,1,6),(1,-1,12),(2,-1,7)$.
  For $P\ge4$ and $j\ge4$, squarefree part in $\{1,2,3,6\}$
  is possible only at $j=4$.

In particular, $d=1$ is covered. Assume $d>1$ below.

## The ranks captured by the square class

Write $\rho(q)$ for the first positive index at which a prime $q$
divides $U_j$, whenever it exists. Then $q\nmid Q$ and
$q\mid U_j$ exactly when $\rho(q)\mid j$. For odd $q$ the rank
is $q$ when the characteristic polynomial has a double root
modulo $q$, and otherwise divides $q-1$ or $q+1$. Indeed in
the double-root case $U_j=j\alpha^{j-1}$ modulo $q$. In the
other case the rank is the order of the quotient of the roots,
which Frobenius fixes or inverts. For $q=2$ the recurrence gives
rank 2 or 3. These statements apply to any of the sequences
below with coprime parameters.

Define

$$
t=\operatorname{lcm}_{q\mid d}\rho(q),\qquad k=m/t,\qquad
L(t)=\prod_{\substack{q\mid t\\ q\ {\rm prime},\ q\ge5}} q .
$$

Here $t\ge2$. We will use

$$
t L(t)\le d^2,\qquad t\le2d.
\tag{1}
$$

For the first bound, $\rho(q)L(\rho(q))\le q^2$. This holds
directly if $\rho(q)\le q$. Otherwise the rank is $q+1$ and
the omission of 2 gives the bound $(q+1)^2/2$ for odd $q$.
For $q=2$ check directly. Multiply over $q\mid d$. For the
second bound use $q$ for each odd repeated-root rank and an
even multiple $q-1$ or $q+1$ for each other odd prime. The
lcm of $s\ge1$ even integers is at most their product divided
by $2^{s-1}$, so the latter primes cost a factor at most
$4/3$ beyond their product. The possible prime 2 costs at most
$3/2$.

## Quotients and cancellation

For positive $h$,

$$
U_{hb}=U_h U_b(V_h,Q^h),\qquad V_h^2-4Q^h=(P^2-4Q)U_h^2.
\tag{2}
$$

These follow by taking powers of the two characteristic roots.
The new parameters are coprime since $V_h\equiv P^h\bmod Q$.
They still have positive first parameter and discriminant.

If $q\mid U_h$ then $q\mid U_{hb}/U_h$ exactly when $q\mid b$.
Indeed the new characteristic polynomial has a double nonzero
root modulo $q$, also in characteristic two. For odd $q\mid U_h$,

$$
v_q(U_{hq}/U_h)=1.
\tag{3}
$$

To see this, at parameters $R,S$ write $\Delta=R^2-4S$.
The binomial expansion gives

$$
2^{q-1}U_q(R,S)
=\sum_{\substack{1\le j\le q\\ j\ {\rm odd}}}
\binom qj R^{q-j}\Delta^{(j-1)/2}.
$$

Here $q^2\mid\Delta$ by (2) for $R=V_h,S=Q^h$, so only the
first term survives modulo $q^2$. When $q\ge5$, even
$q\mid\Delta$ suffices, since the final exponent is at least 2.

Put $T=U_t$ and $Z_b=U_{tb}/T=U_b(V_t,Q^t)$. A crucial constraint is

$$
b\mid k\quad\Longrightarrow\quad
q\mid\operatorname{sf}(Z_b)\ \Longrightarrow\ q\mid k.
\tag{4}
$$

Otherwise $q$ would keep its odd valuation in $Z_k$ by (2) and
the double-root argument. If $q\mid T$ this is impossible since
$q\nmid b$. If $q\nmid T$ then $q\mid d$, so $\rho(q)\mid t$,
also impossible.

## The primes at least five

For every prime $\ell\ge5$ dividing $k$,

$$
\operatorname{sf}(Z_\ell)=\ell,\qquad
\ell^2\nmid k,\qquad \ell\mid T.
\tag{5}
$$

Proceed from the largest such prime downwards. The odd-exponent
prime factors of $Z_\ell$ and, if $\ell^2\mid k$, of $Z_{\ell^2}$
must divide $k$. Apart from $\ell$ itself their ranks in $Z$
are $\ell$ or $\ell^2$. Hence they are larger than $\ell$.
Each of these larger primes divides $T$ by induction, so cannot
divide the indicated quotient by (2).

Neither $Z_\ell$ nor $Z_{\ell^2}$ is a square. For odd parameters
use SCU on the original indices, multiplying the quotient by
$T^2$. For the remaining case $P$ is even and $|Q|=1$,
so $V_t\ge 6$ for $t\ge2$, and the unit-parameter lists apply.
Thus $\operatorname{sf}(Z_\ell)=\ell$ and $\ell$ divides the
discriminant of $Z$. The binomial calculation for $\ell\ge5$
gives $v_\ell(Z_\ell)=1$, and (3) then gives
$v_\ell(Z_{\ell^2})=2$. If $\ell^2\mid k$ this makes
$Z_{\ell^2}$ a square, impossible. Consequently $\ell$ still
occurs to odd exponent in $Z_k$, forcing $\ell\mid T$ by the
definition of $t$. This proves (5).

**An injection.** Assign the primes $\ell\ge5$ of $k$ to distinct
primes $q\ge5$ of $t$, with $q\ge\ell$.

If $\ell\mid t$, assign $\ell$ itself. Otherwise take a prime
$q$ of odd exponent in $U_\ell(P,Q)$. Such a prime exists by
the square lists, apart from $(P,Q,\ell)=(2,-1,7)$ considered
below. Its rank is $\ell$, so $q\nmid T$, $q\nmid d$ and
$q\ge\ell$. Its valuation must change by index $m$, forcing
$q\mid m/\ell$. By (5) it cannot divide $k$, hence $q\mid t$.
The assigned primes in this case are distinct by their ranks and
are disjoint from the first case since those primes divide $T$.

For $(2,-1,7)$, (5) implies $6=\rho(7)\mid t$. Thus $14\mid m$.
The identity $U_{14}=2\cdot239\cdot13^2$ gives the prime
$q=239$ of rank 14. As $7\nmid t$, this rank again does not
divide $t$, and the same argument works with index 14. Its rank
differs from every prime rank above.

It follows that $L(k)\le L(t)$. Every prime $\ge5$ of $t$
is at most the largest prime of $d$ by the rank restrictions,
so this conclusion holds for primes $\ge5$ of $m$ too.

## The primes two and three

Let $e=k/L(k)$. This is a product of powers of 2 and 3 by (5).
For $b\mid e$, $\operatorname{sf}(Z_b)$ divides 6 by (4) and
(5). The same support bound holds for $Z_b/Z_c$ if $c\mid b$.

When $|Q|=1$, $V_t\ge4$. The only smaller possibility at $t\ge2$
is $P=1,Q=-1,t=2$, impossible since $T=1$ then. Thus $e\le4$
by the cited lists at parameters $(V_t,Q^t)$. Hence
$m\le4t L(t)\le4d^2$.

It remains to handle odd $P,Q$. If $8\mid e$ then
$Z_8/Z_4=V_{4t}$. This is prime to 3. Indeed $\rho(3)$ if
defined is 2, 3 or 4, so if it divides $8t$ then it divides
$4t$ and the quotient cannot contain 3. Thus $V_{4t}$ is
square or twice a square, excluded by V1 and V2.

Suppose $9\mid e$. The quotient $Z_9/Z_3$ is odd since
$2\mid U_{3t}$ and the index multiplier is odd. It cannot be a
square by SCU applied to $(3t,9t)$. Hence $3\mid U_{9t}$ and
therefore $3\mid U_{3t}$. We cannot have $3\mid t$, since then
$3\mid U_t$ by the rank list, and also $2\mid U_t$. Equations
(2)–(3) would give $Z_9$ odd with 3-adic valuation 2, making
it a square, excluded by SCU. This argument also excludes
$27\mid e$ by replacing $t$ by $3t$ and using the same support
bound for $Z_{27}/Z_3$ and $Z_{27}/Z_9$.

Thus $e\mid36$. It suffices to consider $e>12$, so $9\mid e$
and $2\mid e$. Then $V_t=Z_2$ is prime to 3, since a rank
dividing $2t$ and $3t$ would divide $t$. By V1 and V2,
$t\ge2$ and $3\nmid t$ force $t=5$ and $5\mid P$. Here every
prime of $d$ has rank 5, but 5 itself has rank 2. Hence $d\ge11$
and $m\le36\cdot5\cdot5<12d^2$. In all other cases
$m\le12t L(t)\le12d^2$.

## Consequences

For $Q=1$, [Tzanakis and Voutier, Theorem 2.2](https://arxiv.org/pdf/2106.04523v4#page=4)
allows at most one pair of index at least 5 and prime with
prime times square value at the fixed parameter $V_t$. Apply
this to (5). Then $L(k)\le\max(3,P^+(d))$, and for $d>1$
the estimate $m\le8d\max(3,P^+(d))$ follows from $e\le4$
and (1). The square cases obey it directly.

[Bremner and Tzanakis, Theorem 2.1](https://www.impan.pl/shop/publication/transaction/download/product/83425#page=4)
gives finiteness of coprime parameters at each **fixed** index
at least 8 and fixed square class. Only finitely many indices are
now needed. This reasoning supplies no effective height bound for
both parameters together.

For fixed $Q\ne0$, the polynomial $U_m(X,Q)$ has degree $m-1$
and distinct roots $2\sqrt Q\cos(j\pi/m)$ for $1\le j<m$,
as follows from the recurrence. Thus for $m\ge4$ one can apply
[Bérczes, Evertse and Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4)
over the rationals to $U_m(X,Q)=dY^2$. The resulting height
bound is effective. One can take the union over a fixed finite
set of squarefree parts in either assertion.

For [simultaneous residue sets](SHIFTS.md), $Q=1$. The index
$m=3$ always supplies at most one parameter. Thus in any fixed
square class all possible targets having four or more companions
form a finite effectively bounded set. This does not assert that
the set is empty.

## Checks

The argument is written. The [finite tests](check_indices.py)
use Python 3.12 and SymPy 1.14.0. Run `python3 check_indices.py`.
They cover 4,739 terms and 361 repeated-root tests. There were 14
nonsquare terms with $k>1$ in this range, none with a prime at
least five in $k$. The large-prime injection is a proof obligation
even if no examples need it. The check includes the rank-14
witness and excludes $U_7(2,-1)$ from the largest-prime assertion,
which was made only for $d>1$.

We believe the uniform index bound is new. See the
[dated comparison](../../PRIOR-WORK.md#lucas-index-bound).
