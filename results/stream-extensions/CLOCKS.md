# Checking the two bounds on output clocks

**Vincent Zhu** · Research direction · Verification note v1 · 14 December 2026

[Three states](SWITCHES.md) · [Recurrent fibers](FIBERS.md) · [Nilpotent groups](NILPOTENT.md)

Codex wrote the [two Lean proofs](ClockBounds.lean) and checked them
using Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The stream theorems have written proofs. Their arithmetic, group and
ergodic arguments are outside the formal statements.

## Exact scope

* **StreamLag.bounded_lag.** For $r$ integer clocks $a(n,x)$ write
  $D_{xy}(n)=a(n,x)-a(n,y)$. Suppose each difference changes by at most
  $J$ per step. At every time $n$, across every nontrivial cut of the
  labels, there are $x$ inside, $y$ outside and $t\ge n$ with
  $D_{xy}(t)\equiv c\pmod N$, $|c|\le W$ and
  $|D_{xy}(t)-D_{xy}(n)|\le E$. If $W+E\ge0$ and $2r(W+E)+J<N$,
  each difference changes by at most $2r(W+E)$ over any interval.
  To apply this to a fiber, label trajectories once, choose integer
  representatives of their starting phases, then add actual lengths.
  The switch argument gives $W=O(1)$ and the frequency argument gives
  $E=o(N)$. The formal proof grows a set of labels one by one and
  rules out a change by a nonzero multiple of $N$.
* **ResidueWalk.confined.** An integer walk from zero with step sizes
  bounded by $D\ge0$ stays within $sD$ of zero if labels at each time
  determine the residue modulo $N$, only $s$ labels are available,
  and $sD<N$. In the application the labels are physical machine states
  at periodic cuts. The bound $D$ may be rounded up to an integer.
  The strict inequality matters. A walk with constant step $D>0$ has
  just $s$ residues modulo $sD$ and is unbounded.

## Replay

From this directory, with elan installed, run

```sh
lake exe cache get
sh check-lean.sh
```

The [script](check-lean.sh) builds both theorems, exports them and runs
Lean’s default kernel on the export. Expect
`Lean default kernel accepts the solution`. The
[toolchain](lean-toolchain), [project](lakefile.toml) and
[dependency manifest](lake-manifest.json) pin the build.
