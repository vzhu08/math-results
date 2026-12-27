# Sharp support ratio for balanced power moments

[LogMoment.endpoint_threshold](AstraLive/Solution.lean) proves the normalized support criterion for positive probability laws with $E[Q]+E[Q^r]=2$, for any $r>1$. The largest uniform support ratio is $1$ if $r\ge 1+\sqrt 2$. Otherwise it is the unique root above $1$ of $(1+r)q\log q-q-q^r+2=0$. At or below that ratio, $E[Q]\le E[Q^p]\le E[Q^r]$ for every $1\le p\le r$. For every larger allowance there is a balanced two-atom law with support ratio strictly below the allowance and a violating intermediate moment.

The declaration concerns moments after normalization. Read the [paper](../paper.pdf) for the surrounding scale choices and comparisons.

[Check.lean](Check.lean) shows the declaration and prints its axioms. The pinned Lake project is licensed under [Apache-2.0](LICENSE). Vincent Zhu directed the research. OpenAI Codex formalized and checked this proof.
