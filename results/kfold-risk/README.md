# An improved one-sided error bound for the randomized cross-validation classifier

**Vincent Zhu** · Research direction · Version 1 · 26 December 2026

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Prior work](../../PRIOR-WORK.md#randomized-cross-validation-risk)

## Result

For independent, identically distributed binary data with equally sized folds, fit each measurable rule on its fold's complement. The predictor draws uniformly among the fitted rules at prediction time. Using the individual validation error counts gives a finite-sample upper confidence bound that is at most the clipped one-sided Hoeffding bound of Blum, Kalai and Langford. The improvement is strict wherever their unclipped bound is at most one.

## Scope and verification

The confidence level and split are fixed, or the split is chosen independently of the sample. The paper considers neither refitting on all data nor selecting a tilt after observing the sample. The examples show that simultaneous binomial bounds can be tighter or looser.

The manuscript gives a written proof supported by a separate AI review. Lean accepted the statement with its proof left open. Vincent Zhu directed the research. OpenAI Codex located the question, developed and checked the argument, and prepared the manuscript.
