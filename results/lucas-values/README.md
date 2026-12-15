# Counting distinct Lucas values

**Vincent Zhu** · Research direction · Version 1 · 14 December 2026

GPT-6.3 Astra contributed the proofs, prior-work comparison,
finite tests and Lean formalization. The general theorem is a
proposed written proof. A quantitative lower estimate for the
fifth term has a separate Lean proof.

Given integers $A,B$, take $U_0=0,U_1=1$ and
$U_{j+2}=A U_{j+1}-B U_j$. Exclude $AB=0$ and characteristic
roots with ratio a root of unity. Let $L_n(N)$ be the set of
distinct $|U_n|\le N$ as the parameters vary.

**Proposed proof of [Hajdu and Tijdeman's lower-bound
expectation](https://arxiv.org/pdf/2408.04982v1#page=5).**
For every fixed $n\ge5$ and sufficiently large $N$,

$$
|L_n(N)|\gg_n N^{3/(n-1)}.
$$

The same lower bound holds using only real roots, and hence
also for the union over all later indices including $n$.

There are about $N^{1/(n-1)}$ first parameters and
$N^{2/(n-1)}$ second parameters in a natural box. The difficulty
is to count different values. Fixing two first parameters turns
a coincidence into a plane curve in the second parameters.
For most choices the curve is irreducible. In low degree one
needs to remove exact reflections and count points on conics.

## Further results

- [Counts and constants](COUNT.md). At every fixed $n\ge6$
  the unrestricted count has a full leading asymptotic with
  a power saving. At index six the constant contains a factor
  $5/6$ because exactly one in three rows has a reflection.
  For the union over later indices there are several main
  terms starting at $n=10$.
- [Collision estimates](ROWS.md). The same method controls
  coincidences between different indices. The finite critical
  values account for a bounded set of exceptional ratios.
- [The fifth-term tail](TAIL.md). We give an asymptotic at
  index five for $1\le A\le\exp(N^\eta)$ with any fixed
  $0<\eta<1/6$. This includes a general result on integral
  binary quadratic forms evaluated with a square first input.

The [two issues with an earlier upper-bound argument](COUNT.md#why-the-tail-needs-care)
concern intermediate estimates. They do not disprove the stated
global upper bound. Our fifth-term asymptotic without a cutoff
uses [OpenAI's abc estimate](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L56-L60), whose proof we have not replayed.
The lower-bound expectation has no
such dependency.

We believe the [lower order for the remaining indices and the
counting formulas](../../PRIOR-WORK.md#counting-lucas-values)
are new. See also the [separate assessment of the sieve](../../PRIOR-WORK.md#square-coordinate-tail).

## Verification

Use Python 3.12, standard library only, in this directory.

```sh
python3 check_rows.py
python3 check_tail.py
```

The [row checks](check_rows.py) cover indices 5 to 15, the two
upper-bound counterexamples and exponent arithmetic up to 200.
At index six the tested box has 12,958 inputs, 10,386 distinct
absolute values and 1,868 same-sign reflected pairs. The
[tail checks](check_tail.py) test 4,216 ordered nonzero
frequencies and 1,999 Pell normalizations up to exponent 399.
These are finite arithmetic checks.

Use the pinned [Lean 4.36.0 toolchain](lean-toolchain) and
[Mathlib revision](lakefile.toml) for the [formal proof](FifthBox.lean).

```sh
lake update
sh check-lean.sh
```

The [script](check-lean.sh) exports `LucasValues.fifth_box` and
replays the export. Success gives exit code zero. For integers
$k\ge2$ and $T\ge5 k^5 10^{160}$ the theorem proves that
$1\le A\le T$, $1\le b\le T^2$ give at least
$(1-1/k)T^3$ different $A^4+3A^2b+b^2$ in $[1,5T^4]$.
These are the fifth terms at $(A,-b)$. Taking
$T=\lfloor(N/5)^{1/4}\rfloor$ gives the required lower
order at this index. The interpretation and limiting step
are written. Other indices and the sieve are outside Lean.
