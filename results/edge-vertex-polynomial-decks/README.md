# Adjacency polynomial reconstruction from edge and endpoint decks

**Vincent Zhu** · Research direction · Version 1 · 28 December 2026

[Paper (PDF)](reconstruction.pdf) · [LaTeX](reconstruction.tex) · [Source ZIP](reconstruction-source.zip)

An edge deck lists the adjacency characteristic polynomials obtained by deleting each edge. An endpoint deck lists the polynomials obtained by deleting the two endpoints of each edge and padding with two isolated vertices. The input consists of two independent multisets, including multiplicities.

Theorem 1 resolves the second clause of Question 1 in §5 of Zhang, Jin, Yan and Liu's [2023 preprint](https://arxiv.org/pdf/2310.07104v1#page=12). For finite simple graphs with equally many edges and vertices, of positive order, the two decks determine the adjacency characteristic polynomial. Disconnected graphs and isolated vertices are allowed. [Lean proof](lean/equal-order/README.md) · [Dated comparison](../../PRIOR-WORK.md#adjacency-polynomials-at-equal-edge-and-vertex-counts)

## The triangle and claw exception

Theorem 2 classifies all collisions for finite simple graphs of the same positive order and with at least one edge each. Two graphs have equal edge and endpoint decks and different adjacency characteristic polynomials exactly when one is a triangle and the other a three-leaf star, both padded with isolated vertices. Such a pair exists at every order $n\ge4$.

This corrects the adjacency assertion for $m<n$ in Theorem 4.1 of [arXiv:2310.07104v1](https://arxiv.org/pdf/2310.07104v1#page=11). The [journal article](https://doi.org/10.1016/j.disc.2024.114063) is a separate version. The triangle–claw example is classical. The contribution here is the exhaustive classification for the two unpaired polynomial decks. [Lean proof](lean/collision/README.md) · [Dated comparison](../../PRIOR-WORK.md#the-triangleclaw-polynomial-deck-exception)

## Evidence and scope

The paper gives written proofs, with separate Lean packages for the two exact statements. This result concerns adjacency characteristic polynomials. Reconstruction from only the edge deck, graph isomorphism, and the Laplacian, signless Laplacian and permanental cases remain outside its scope.

Run `python -B ev_census.py` to reproduce the exact finite census through seven vertices. It evaluates the two polynomial decks and checks the triangle–claw exception across all listed orders. [Census](ev_census.py)

Vincent Zhu directed the research. OpenAI Codex developed and checked the arguments, wrote the paper, and formalized the results.
