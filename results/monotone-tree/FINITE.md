# Exact dimensions through depth 20

Vincent Zhu (research direction) and OpenAI Codex (constructions and checks) · v2 · 13 December 2026

For [the tree question](README.md), the dimensions through depth 20 equal the following simple lower bounds. These are finite results, independent of the asymptotic construction.

**Earlier finite cases.** On 29 November 2026, vjdad4m posted Lean files giving [the exact weak dimension 10 at depth seven](https://github.com/vjdad4m/maths/blob/f7cb18238199cf0c8325b2fab150491d3fd45f21/binary-tree-boolean-embedding/DepthSevenOptimal.lean) and [the two-mark bound](https://github.com/vjdad4m/maths/blob/8d4484e08807498e0f0de839997d7d37a322ca6c/binary-tree-boolean-embedding/MarkedLeaves.lean) for weak embeddings, including exclusions at depths 14, 27 and 87. The bound below uses the same observation. Our table checks both variants through depth 20. We inspected the earlier files without replaying them.

Given an embedding, select a newly added bit from each of the two edges out of the root. Every leaf has at least $`d`$ bits and meets the set of these two selected bits. If the selected bits coincide, the restriction only gets stronger. For $`n\ge2`$ the available count is thus at most

```math
             \sum_j\left(\binom nj-\binom{n-2}j\right),
```

where $`j`$ runs from $`d`$ to $`n`$ for the weak problem and equals $`d`$ for the one-bit problem with root at the empty set. For $`n=1`$ even depth one cannot fit. The count must be at least $`2^d`$. At depth 14, for example, the full tail at $`n=19`$ has 16,664 sets but this test excludes 834. The remaining 15,830 cannot accommodate 16,384 leaves. The lower bound of 20 here is already mentioned in [the original question](https://mathoverflow.net/questions/168099).

The [C++17 checker](check.cpp) tries the least dimension passing the test, starting at $`n=d`$. The search uses distinct new bits on early levels, then favors children sharing few supersets with the children already chosen. It also uses augmenting paths to assign children. No inference is drawn from failure of a search. Each successful construction is checked separately from its generator. At each level the two children of position $`j`$ in a row of length $`m`$ go to positions $`j`$ and $`j+m`$. The checker verifies all level sizes, the empty root, the range and global distinctness of every mask, and every parent-child inclusion. It checks exactly one bit changes except possibly at the last step of the weak construction. An embedding by one-bit edges also witnesses the weak upper bound when the lower bounds coincide.

To reproduce in this directory, use a C++17 compiler with assertions enabled. The final depth involves more than two million vertices in each tree.

~~~sh
g++ -std=c++17 -O3 check.cpp -o check
./check
~~~

Expected output follows.

~~~text
depth weak one-bit
1 2 2
2 3 4
3 5 5
4 6 7
5 8 8
6 9 9
7 10 11
8 12 12
9 13 13
10 14 15
11 16 16
12 17 17
13 18 19
14 20 20
15 21 21
16 22 22
17 23 24
18 25 25
19 26 26
20 27 28
~~~

These checks neither settle the intermediate depths beyond 20 nor certify a threshold at which the asymptotic estimates take over.
