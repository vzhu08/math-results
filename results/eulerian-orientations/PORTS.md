# Correlations at unpaired ends of an Eulerian graph

Vincent Zhu · Research direction

OpenAI GPT-6.3 Astra · Mathematical development and writing · 14 December 2026

**Version 1 · Written proof.** See [prior work](../../PRIOR-WORK.md#free-eulerian-ports)
and the [project page](README.md). The correlation statement is
independent of the orientation lower bound.

Use a finite set of vertices, each carrying an even number of ports.
A partial matching $E$ of all the ports gives internal edges. Other
ports are free. Paired ports may belong to the same vertex. Give
each port $i$ a sign $s_i\in\{-1,1\}$, subject to exactly half of
the signs at every vertex being positive. Use the probability
proportional to

$$
\prod_{ij\in E}(1-u_{ij}s_i s_j),\qquad 0\le u_{ij}\le1.
$$

At strength one these are balanced orientations, with opposite
signs along each internal edge. Let $\langle\cdot\rangle$ denote
expectation and for an even set $A$ of free ports put

$$
m_A=(-1)^{|A|/2}\left\langle\prod_{i\in A}s_i\right\rangle .
$$

**Theorem.** For disjoint even sets of free ports $A,B$ we have

$$
0\le m_A\le1,\qquad m_{A\cup B}\ge m_A m_B.
$$

In particular each $m_A$ can only increase on joining two other
free ports or increasing an edge strength. The partition function
with independent edge strengths is log-supermodular.

## Proof

First suppose all strengths are one. Pair each vertex's ports locally.
In combination with $E$, this gives circuits and paths between free
ports. A sign assignment alternating along every local pair and
internal edge has two choices per component. Conversely every balanced
orientation admits exactly $\prod_v (d_v/2)!$ such local pairing
systems, by matching unlike signs at each vertex with $d_v$ ports.
This also proves nonvanishing of the partition function. Thus we may
sample the pairings proportionally to $2^{\#\text{circuits}}$, since
the number of paths is fixed, then choose alternating signs
independently per component. The two ends of a path have opposite
signs. Hence $m_A$ is the probability that every port of $A$ is
connected to another port of $A$. In particular it lies in $[0,1]$.
Odd moments vanish by sign symmetry. For general strengths expand
each factor as $(1-u)+u(1-s_i s_j)$, a nonnegative mixture of the
same models on subsets of the edges, with the same conclusion about
the sign of each moment.

For the correlation inequality take independent copies $s,t$ and
condition on the entire set $D=\{i:s_i\ne t_i\}$. At every vertex
$s$ is balanced separately on $D$ and its complement, by adding
and subtracting the two balance equations. The conditional laws
on the two classes are independent. Indeed, on an edge across the
classes the product of its two factors is $1-u^2$. Within either
class it is

$$
1+u^2-2u s_i s_j=(1+u^2)(1-u' s_i s_j),\qquad
u'=\frac{2u}{1+u^2}\in[0,1].
$$

Only conditioning events of positive probability are used.
In particular the preceding sign calculation applies within each
class, treating the ends of crossing edges as free.

Write $s_A=\prod_{i\in A}s_i$. Twice the desired difference is

$$
(-1)^{(|A|+|B|)/2}\mathbb E[(s_A-t_A)(s_B-t_B)].
$$

The product vanishes unless both $|D\cap A|$ and $|D\cap B|$ are
odd. In that case it equals $4s_{A\cup B}$. Both restrictions of
$A\cup B$ now have even size. The sign of the product of their two
conditional moments is exactly the prefactor above whenever nonzero.
This proves the inequality.

## Consequences

Adding a new edge on free ports $i,j$ of strength $u$ changes $m_A$
for disjoint $A$ to

$$
\frac{m_A+u m_{A\cup\{i,j\}}}{1+u m_{\{i,j\}}}.
$$

The derivative is nonnegative. Removing an existing edge first
proves the assertion about increasing its strength. For any two
specified edges with port sets $A,B$, remove both before computing
moments. Up to a positive constant the partition function as a
function of their strengths is

$$
1+u m_A+v m_B+uv m_{A\cup B}.
$$

Its logarithm has nonnegative mixed partial derivative by the
theorem. Integrating on rectangles and changing one coordinate
at a time gives the lattice inequality
$Z(x\vee y)Z(x\wedge y)\ge Z(x)Z(y)$ for the positive partition
function $Z$.

For a fixed full graph take $Z$ normalized to be one at zero
strength. If $P$ is a uniform independent local pairing, then

$$
Z(u)=\mathbb E_P\prod_{\text{circuits }C\text{ of }P}
\left(1+\prod_{e\in C}u_e\right).
$$

To see this, first use only strengths zero and one. Exactly the
fully present circuits give factors of two by the path count above.
Both sides are multiaffine, so the identity follows throughout
the cube. At all ones this is the Eulerian orientation ratio of
[Srimani, Verstraete and Yang, (2.2)](https://arxiv.org/pdf/2611.29726v1#page=8).
In particular supermodularity applies to interpolating between
the empty and full circuit counts, with the *original* degrees
maintained at the vertices.

## Why a stronger four-point estimate fails

Consider two vertices of four ports each with one internal edge of
strength one. Each has three free ports. For $i,j$ on one side and
$k,l$ on the other, the local pairings are uniform and independent.
Exactly one path crosses. Thus
$m_{ij}=m_{kl}=1/3$, all four cross terms are $1/9$, and
$m_{ijkl}=1/9$. The theorem is tight, while the sum over the three
products of pair moments is $11/81>1/9$. Consequently a lower bound
by that sum cannot justify an iteration through all remaining edges.

This argument gives monotonicity without a rate. It does not
supply the numerical constant in Conjecture A or establish
Conjecture C of the same paper.

## Reproduction

From this directory use `python3 -B check_ports.py` with Python 3.7
or later and assertions enabled. The [exact check](check_ports.py)
enumerates balanced signs for 948 weighted systems, performs 61,983
disjoint even-set comparisons and reports the four-point numerators
9 and 11 over 81. It checks finite instances only.
