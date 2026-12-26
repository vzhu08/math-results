# Verification of the marked-interval recurrence

The pinned Lean 4.36.0 Comparator accepted `Cigler.interval_walks` in `AstraLive.Solution`. It verifies both directions between the inverse-column equations and the normalized all-index interval recurrence evaluated at mark 1, for every rational sequence. The written paper gives the counting interpretation and the path bijection.

From this directory run `lake build Check`. The toolchain and Mathlib revision are pinned in the package. The declaration uses only `propext`, `Classical.choice` and `Quot.sound`. The proof package is distributed under [Apache-2.0](LICENSE).

[Source](AstraLive/Solution.lean) · [Check](Check.lean) · [Paper and result](../README.md)
