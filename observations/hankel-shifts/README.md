# Shifted Hankel determinants through order 8192

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#shifted-hankel-determinants) · [Study index](../../VERIFY.md#december-15-studies)

For the [specified word](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=35)
$w=12232314\cdots$ fixed by $1\mapsto12,2\mapsto23,3\mapsto14,4\mapsto32$,
the integer determinants
$H_n(i)=\det(w_{i+j+k})_{0\le j,k<n}$ are nonzero at **every** shift
$i\ge0$ for $1\le n\le8192$. This is a finite check. The £50 question
concerns unbounded $n$. See [prior computations](../../PRIOR-WORK.md#shifted-hankel-determinants), including
[the 10 December paper](https://arxiv.org/pdf/2612.10148v2#page=8).
No claim of a record.

## How to check all shifts

Run [hankel.cpp](hankel.cpp) from its directory under Linux with

```sh
g++ -std=c++17 -O3 -Wall -Wextra hankel.cpp -o ./hankel
nice -n 15 ./hankel
```

The length-50 prefix contains 15 distinct length-three factors. For
each such triple, every triple in its substituted image is in this set,
as checked first. Since every triple in a doubled word comes from
the image of at most three adjacent letters, induction on further
doublings covers the infinite word. One can always extend to a triple
at a boundary in a finite word of length at least three.

Put $B=8192=2^{13}$. Any interval of length at most $2B-1$ meets
at most three consecutive level-13 blocks. The same three source
letters occur in the first 50, so the same interval occurs in the first
$50B$ letters. This covers the $2n-1$ letters needed for each matrix.

Use $H_0(i)=1$ and $H_1(i)=w_i$. Desnanot–Jacobi gives
$$
H_n(i)H_{n-2}(i+2)
=H_{n-1}(i)H_{n-1}(i+2)-H_{n-1}(i+1)^2.
$$
The center minor starts at $i+2$ because deleting the first row and
first column increases both offsets. The checker works modulo
$2^{61}-1$. It tests a batch inverse before using it and rejects any
zero determinant residue. The two final residues at shifts zero and
one are $1184235871982336314$ and $1135039664416875269$.

In the [separate exact check](residues.py) the dyadic rows through 32 agreed at
these shifts. Every joint residue class of $(i,n)$ modulo 16 contained
a determinant divisible by $p$ for each $p=2,3,5,7$ separately within
the first 3000 letters and $n\le60$. Thus choosing one of those primes
per such residue class cannot extend this to an all-orders proof.
An argument would have to control the zeros in the reductions or
supply a different invariant.
