# Continuum many noncomputable atoms in the transducer degrees

**Vincent Zhu** · Research direction

**[Preprint v1.1](https://github.com/vzhu08/math-results/releases/tag/transducer-atoms-v1.1) · 12 December 2026**

[Two-page paper](note.pdf) · [LaTeX source](note.tex) · [Lean theorem](proof/Atoms/Noncomputable.lean) · [Verification](#verification)

We propose affirmative answers to both parts of [Open Problem 5 in Endrullis, Klop and Bakhshi, *Transducer degrees: atoms, infima and suprema*](https://ir.cwi.nl/pub/29157/29157.pdf#page=9). The authors ask how many atoms there are and whether any can be noncomputable.

**Theorem.** There are continuum many pairwise incomparable noncomputable atoms in the finite-state transducer degrees.

An atom is a degree immediately above the ultimately periodic streams. If a transducer reads a representative of an atom and produces an infinite output, either that output is ultimately periodic or another finite-state transducer can recover the input. A transition can emit any finite word, including the empty word.

## Proof idea

Enumerate the machines and construct a nested sequence of block pairs. For each machine, find two distinct blocks of equal length that induce the same idempotent state transformation. From any state in its image, each block returns to that state. Putting the blocks in opposite orders gives two new blocks whose outputs have the same length. The machine either loses the distinction between them or leaves enough information to decode the input one block at a time.

The construction gives an injective family indexed by infinite binary sequences. Removing the computable members discards only countably many. Each degree is countable, so the remaining family represents continuum many degrees.

## Prior work

[Endrullis, Karhumäki, Klop and Saarela](https://doi.org/10.1007/978-3-662-53132-7_14) constructed infinitely many atoms using polynomials. [Endrullis's problem list](https://joerg.endrullis.de/research/finite-state-transducers/) traces the counting question to 2011 and the noncomputability question to 2018. The [October 2026 note by Claude and Endrullis](https://joerg.endrullis.de/assets/research/transducer-degrees-note.pdf) gives structural results on atoms. The separate Thue–Morse question was answered by Marcel Horbach with ChatGPT, as credited on that list.

## Verification

The [standalone Lean project](proof) pins Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The [definitions](proof/Atoms/Basic.lean) require the output lengths on finite prefixes to be unbounded. The formal theorem `Atoms.continuum_noncomputable_atoms` gives a continuum-sized set of binary streams. Every member represents an atom and is noncomputable under Mathlib's `Computable` predicate. No member transduces to any other.

With [elan](https://github.com/leanprover/elan) installed, run these commands in a POSIX shell from the repository root.

```sh
cd results/transducer-atoms/proof
lake exe cache get
lake build Atoms
lake env leanexport Atoms -- \
  Atoms.continuum_noncomputable_atoms Atoms.noncomputable_atom \
  Atoms.continuum_atoms Atoms.family > .lake/atoms.export
lake env leanchecker --from-export .lake/atoms.export
```

The [entry file](proof/Atoms.lean) reports the axioms of all four results. The local build reported only `propext`, `Classical.choice` and `Quot.sound`. The separate replay ended with `Lean default kernel accepts the solution`.

## Provenance and review

Vincent Zhu directed the research. OpenAI Codex developed the construction, proof, Lean formalization and text. The kernel check covers the formal statements. Independent review of their correspondence to the published question and of historical priority is pending. Corrections and references to earlier work are welcome.
