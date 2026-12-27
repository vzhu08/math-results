# The eight odd barriers for the distinct prime count

[Erdos413Barrier.odd_iff](AstraLive/Solution.lean) classifies the odd natural numbers $n$ for which $m+\omega(m)\le n$ for every $m<n$. Here $\omega(m)$ counts distinct prime factors and is zero at zero and one. The list is $1,3,5,9,17,33,65,129$.

The [paper](../paper.pdf) gives separate written results on counts, exceptional structures and an infinitude criterion. The infinitude question and the even classification remain open here.

[Check.lean](Check.lean) shows the declaration and prints its axioms. The pinned Lake package is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked the proof.
