# Minimum spanning tree costs under connectivity conditioning

**Vincent Zhu** · Research direction · Version 1 · 27 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#minimum-spanning-tree-costs-under-connectivity-conditioning)

## Conditional mean

Each unordered pair of vertices is independently absent with probability \(1-p\) or has each cost in \(1,\ldots,K\) with probability \(p/K\). For positive \(n,K\), with \(0\le p\le1\) and \(n=1\) or \(p>0\), Theorem 1 gives a finite formula for the mean minimum spanning tree cost conditional on connectivity. It subtracts off the contributions of smaller final components using a triangular recurrence. For \(n=4,\ p=3/5,\ K=3\), the mean is \(63514/11961\).

## Joint threshold law

Theorem 2 computes the joint law of threshold component counts on connected outcomes. The same recurrence gives the conditional cost distribution and admits a common independent edge law with arbitrary masses on the finite set of costs and absence. The written arithmetic cost bound concerns the mean or evaluation at one point.

## Verification

The pinned Lean Comparator verifies Theorem 1, including positivity of the connection probability and the full conditional mean formula. The joint threshold law and operation bound are written. See the [checked declaration](lean/README.md).

[Exact checks](check.py) compare the recurrences with exhaustive enumeration and Prim's algorithm on small instances. Vincent Zhu directed the research. OpenAI Codex developed and checked the arguments, prepared the manuscript and formalized Theorem 1. A separate Codex session reviewed the written proof.
