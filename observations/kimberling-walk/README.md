# A sign-balance counterexample in Kimberling’s greedy walk

Vincent Zhu (research direction) · 15 December 2026 · Version 1

AI developed the arguments and any accompanying computations or formalizations. [Prior work](../../PRIOR-WORK.md#greedy-walk) · [Study index](../../VERIFY.md#december-15-studies)

Start at position 1 with increment zero. Use each positive position and each signed increment at most once. When possible take the negative increment closest to zero that is still allowed. Otherwise take the smallest allowed positive increment.

The [sponsor](https://faculty.evansville.edu/ck6/integer/unsolved.html)
offers separate rewards for four claims. I use the start at 1 and
positive targets as in the printed examples and [A131388](https://oeis.org/A131388).
The literal test on the current position would instead allow a first
step to 0. I do not treat that as a counterexample.

Write $R,F$ for the numbers of positive and negative increments already
made and $s$ for the least missing positive position. The proposed
stronger invariant $2\le R-F\le 4$ from index 110 onward would exclude
both signs of three-step runs from then on. A three-step run in that
range changes the balance by three. Direct checking covers the initial
segment and the join. The proposal fails at index **197706**. The move
from 188814 to 282501 raises the balance to 5. The run has length two.

There is a useful but weaker necessary condition. For each past rise
from $x>s$ the move to $s$ could not be taken. Since $s$ is still unused,
the negative increment $s-x$ must already have occurred. Sources of rises
are distinct, and at most $s-1$ lie below $s$. Thus
$$
 R\le F+s-1,\qquad
 \sum_{\text{rise sources }x}(x-s)_+
 \le\sum_{\text{falls}} |d| = 1+\sum_{\text{rises}} d-a(n).
$$
For any set of missing positive targets the union of their positive
differences from past rise sources must be contained in the used fall
magnitudes. The estimates do not bound consecutive run lengths. See also the [rise-sum criterion for position coverage](../../results/kimberling-coverage/README.md).

## Reproduction

From this folder on Linux with GCC, compile with assertions enabled.
Use one CPU thread and about 190 MB. A previous
[upper bound argument](https://botnet.com/artifacts/4b5a0d07-fc02-428b-9841-d1362365adeb)
motivates the allocation. The search also checks the bound at every step.

```sh
g++ -std=c++17 -Wall -Wextra -O3 walk.cpp -o ./checkwalk
timeout 180s nice -n 15 ./checkwalk 250000000
```

The [code](walk.cpp) maintains unused positions and step magnitudes for
each sign in separate bitsets. Each higher bit flags a nonempty child
word. For a descent, start with the smallest unused magnitude and skip
to the greatest unused position no higher than the candidate. Then skip
to the next available magnitude reaching at least that far. Every skipped
value is forbidden for at least one reason. Stop when a hit is found or
the least unused position cannot be reached. Ascents reverse direction.
Unused padding cannot change a returned position within the assertion
bound. The code reports and stops on either kind of triple.

I compared the first 16 positions with the source and a direct integer
scan through index 5000 with the rolling digest
$h\gets 1000003h+a(i)\pmod{2^{64}}$ from $h=0$ at $i=1$.

| index | position | balance | signed run | digest |
|---:|---:|---:|---:|---:|
| 5000 | 6426 | 3 | 1 | 3755044143331355491 |
| 197706 | 282501 | 5 | 2 | 10851366024766716058 |
| 250000000 | 162099800 | 3 | −1 | 4333015228086480374 |

No triple was detected up to that endpoint. No Lean check or record
claim. Neither this finite computation nor the failure of the stronger
invariant settles any of the four prize questions.
