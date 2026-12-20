# Verification of unitary perfect numbers

[Main note](README.md) · [Size theorem](SIZE.md) · [Preprint](size100.pdf) · [LaTeX source](size100.tex)

## Full classification through 10¹⁰⁰

From this folder, with [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
sh check-size.sh
```

The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [script](check-size.sh) builds [the solution](AstraLive/Solution.lean), exports all three proofs and their dependencies and submits the export to the default Lean kernel. The expected final line is `Lean default kernel accepts the solution`. Use a fresh checkout with the checked-in manifest for a clean replay. On Linux the verification runs used a 128 MiB stack limit. Where needed, set it with `ulimit -s 131072` before starting the script.

| Declaration | What it checks |
| --- | --- |
| `Unitary.through100` | A natural number is positive, at most $10^{100}$ and has unitary divisor sum $2n$ if and only if it belongs to the five-element list. |
| `Unitary.sixth_gt` | A positive unitary perfect number distinct from all five is strictly greater than $10^{100}$. |
| `Unitary.proper_through100` | The same classification using the sum $n$ over unitary divisors in $[1,n)$. |

The 20 December 2026 checks included a fresh export replay on a second machine and a sandboxed Lean Comparator run against a separate specification of all three types. For each theorem Lean reported exactly `propext`, `Classical.choice` and `Quot.sound`. The checked proofs use kernel reduction for the finite certificate. No assumption about the search programs, prime tables, earlier classifications or the R1 reduction enters these statements.

### Optional regeneration

The [generator](size100/generate.py) and its [search heuristics](size100/search.py) use Python's standard library. With an unused output directory, run

```sh
python3 -B size100/generate.py . /tmp/unitary-rebuild
diff -r AstraLive /tmp/unitary-rebuild/AstraLive
```

The generator reads [primality witnesses](primes.txt) and [factor hints](factors.txt). It copies twelve proof modules and regenerates thirty more. The comparison should be empty with LF line endings. The expected counts are 459,062 rule applications, 6,504 separately proved subtrees and 166 starting exponents. The [earlier searches](SIZE.md#earlier-searches) are separate numerical checks and have different counts.

## Supplementary lemmas

In the same project, run `sh check-lean.sh`. This [script](check-lean.sh) builds [the earlier entry module](Unitary.lean) and sends the following declarations, with their dependencies, to the default kernel. The two-square classification remains conditional on Hargrave’s reduction and uses separate exhaustive programs.

- `Unitary.no_return`
- `Unitary.Tail.bound`
- `Unitary.reserve`
- `Unitary.Size.interval`
- `Unitary.Size.slack`

The expected final message is `Lean default kernel accepts the solution`. A kernel check establishes the formal statements. It does not assess priority, correspondence with a historical problem, or claims outside those statements.
