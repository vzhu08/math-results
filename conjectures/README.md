# Conjectures and open questions

[Featured results](../README.md) · [Results by subject](../results/README.md) · [Observations](../observations/README.md) · [Versions](../VERSIONS.md) · [Novelty and prior work](../PRIOR-WORK.md)

Each question below comes from prior work. The last column reports what the linked notes leave unsettled. It makes no claim about the latest status elsewhere. There are no original conjectures listed in this edition.

## Questions from the literature

| Question | Source | What the notes establish and leave open |
|---|---|---|
| Do distinct independent-set counts of trees have positive lower density? | [Chan, Heilman and Panova, Conjecture 1.4](https://arxiv.org/pdf/2604.19094v1) | [The lower bound](../results/independent-set-counts/LOWER.md) gives an exponent of 13/20. The [zero-density theorem](../results/independent-set-counts/README.md) concerns only caterpillars. |
| Does every finite-state transducer degree have a minimal cover? | [Endrullis and collaborators](https://joerg.endrullis.de/research/finite-state-transducers/) | The [written construction](../results/stream-extensions/COVERS.md) covers certain rapidly growing gaps, including powers of two and factorials. It does not cover arbitrary degrees. |
| How large can the cost of swapping the accepted and rejected words be? | [Nicol, §4.1](https://arxiv.org/html/2608.30928v1#S4.SS1) | The [lower and upper bounds](../results/word-separation/README.md) are exponential. Their precise rates do not coincide. |
| For every $n>4$, is exactly one power of two attainable as the sum of adjacent products in a permutation ending in $n$? | [Sun, Conjecture 4.8(ii)](https://link.springer.com/content/pdf/10.1007/s10801-021-01028-8.pdf#page=17) | [Uniqueness, finite checks and an eventual bound](../results/sun-products/POWERS.md) leave a possible finite set of exceptions beyond the checked range. |
| Are there finitely many unitary perfect numbers? | [Erdős 1052](https://www.erdosproblems.com/1052) | [Two searches through $10^{100}$](../results/unitary-perfect/SIZE.md) give exactly the five known examples in that range. The size bound alone does not exclude larger examples. |
| For fixed $a$, is the worst-case length of the recurrence $b_{i+1}=a \bmod b_i$ of order at most $(\log a)^2$? | [Shallit’s question](https://mathoverflow.net/questions/164129/improving-known-bounds-for-pierce-expansions-cash-prize) | The [proposed exponent of 19/65 plus epsilon](../results/pierce-expansions/DIRECTIONS.md) is a power bound. A squared-logarithm estimate would be stronger. |

For the exact conventions, assumptions and credits, follow the linked notes. A partial answer can be a theorem even when the wider question remains unresolved.
