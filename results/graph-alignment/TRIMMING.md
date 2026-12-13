# Checking the critical-window proofs

Vincent Zhu (research direction) and OpenAI Codex (mathematics and verification) · 13 December 2026 · Graph alignment, version 2

[Optimum and counts](THRESHOLD.md) · [Online limit](ONLINE.md) · [Sensitivity](STABILITY.md)

## Which part is formal?

For injective maps $`f,g`$ of a finite set $`V`$ to itself, let $`A`$ be the set where they agree. An ordered pair is a duplicate if the two maps give the same unordered images. For weights $`w_{ij}\in[0,1]`$, suppose the total weight is at least $`t`$ and the total over $`A\times A`$ is at most $`c`$. The weight remaining after deleting all duplicate pairs is at least

```math
t-c-|V|.
```


The key fact is that outside $`A\times A`$ at most one duplicate in any row can occur, by injectivity. For symmetric weights zero on the diagonal this costs at most $`|V|/2`$ additional unordered pairs. Apply the result to the overlapping edges of the second matching. The critical cap controls their contribution on $`A\times A`$.

`Agreement.trimmed_score` proves the ordered statement. See the [definitions](AstraLive/TrimModel.lean) and [proof](AstraLive/Trim.lean). Run the same commands as for the [forest inequality](CHECKS.md) with the shared pinned dependencies. The script now exports both theorems. The expected message is `Lean default kernel accepts the solution` and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The probability estimates, asymptotics, online model and stability statements are written arguments. Separate AI sessions reviewed them and contributed the finite Lean draft. There has been no peer review. The performance limit for unrestricted polynomial-time matching in the window remains open here.

## Numerical scale

In the critical window the two improvements over a fixed permutation, in units of $`n\log n`$, are $`r(\lambda/2)-\lambda/2`$ and $`G(\lambda)-\lambda/2`$. Run [the illustration](constants.py) with Python 3.7 or later.

~~~sh
python -B constants.py
~~~

~~~text
  lambda  unrestricted    online lo    online hi   ratio lo  ratio hi
   0.001     0.199701      0.193599     0.193626   0.969440  0.969578
    0.01     0.311185      0.299909     0.299953   0.963763  0.963906
     0.1     0.573582      0.549186     0.549274   0.957468  0.957621
       1     1.295561      1.232715     1.232925   0.951492  0.951654
      10     3.480471      3.295794     3.296379   0.946939  0.947107
     100    10.328054      9.753599     9.755365   0.944379  0.944550
   10000   100.332781     94.604759    94.622063   0.942910  0.943082
~~~

The two online columns use left and right sums with 8,192 intervals for the increasing function $`r(\lambda x)-\lambda x`$. The ratios divide these values by the unrestricted improvement. The table uses floating point and rounds to six places. The estimates illustrate the formulas and are not interval certificates.
