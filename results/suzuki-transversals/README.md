# Three-universal transversals for Suzuki groups

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#three-universal-transversals-for-suzuki-groups)

## Result

Every simple Suzuki group $\operatorname{Sz}(q)$, for $q=2^{2m+1}$ and $m\ge 1$, has the unordered three-universal transversal property in its action on the $q^2+1$ ovoid points. For every three-element set and every partition into three nonempty parts, some group element sends the set to a transversal. The transversal can contain any prescribed point of a smallest part. Every permutation overgroup in this action inherits the property. This answers [Araújo and Cameron's Suzuki question](https://arxiv.org/abs/1204.2195v2).

## Scope and verification

The proof finds a regular spanning graph in each triple link. A commuting orthogonal map on the nontrivial central-character blocks supplies two orthogonal test vectors for the spectral bound. The last mixing step uses a smallest part of the partition.

This is a written proof with an independent AI review. The [finite checks](check.py) verify the coordinate and spectral identities at $q=8$ and $q=32$. [Lean verifies the full explicit-action theorem](lean/README.md). Identification with the standard Suzuki action and the prescribed-point strengthening are established in the written proof. The result concerns unordered triples and the simple groups with $m\ge1$. Vincent Zhu directed the research. OpenAI Codex developed, checked and wrote the proof. A separate Codex session reviewed it.
