# A common gap in the one-quarter class

[Preprint](paper.pdf) | [LaTeX source](paper.tex) | [Source archive](paper-source.zip)

A monic recurrence with $c_n=n$ and positive rational coefficients has the one-quarter limit. Every fixed number of extreme zeros escapes in both directions, yet all degrees avoid $(-1/576,1/576)$. This answers the universal density question in [Chihara, OPSFA13 section 2](https://sigma-journal.com/2016/071/sigma16-071.pdf#page=2).

[Lean verification](lean/README.md) checks the conditional finite-section gap. The [finite checker](check.py) tests 256 blocks and 33 inverse identities.

[Dated prior-work comparison](../../PRIOR-WORK.md#chihara-gap).

Vincent Zhu directed the research. OpenAI Codex developed and reviewed the proof, drafted the paper and formalized the stated Lean scope.
