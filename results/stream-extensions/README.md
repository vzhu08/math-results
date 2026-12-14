# An effective family of transducer atoms

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

**Written.** These extensions have written proofs. The earlier [formal theorem](../transducer-atoms/README.md) has a narrower scope.

[Results index](../../README.md) · [Continuum many minimal covers above rapidly growing gap streams](COVERS.md) · [A prime-set obstruction to finite-state transduction](PRIMES.md)

This strengthens our [earlier answer](../transducer-atoms/README.md) to both parts of [Endrullis, Klop and Bakhshi, Open Problem 5](https://ir.cwi.nl/pub/29157/29157.pdf#page=9). The [authors’ research page](https://joerg.endrullis.de/research/finite-state-transducers/) dates the cardinality question to 2011 and the noncomputability question to 2018.

## Theorem

Every Turing degree contains an infinite binary word whose finite-state transducer degree is an atom. In particular there are continuum many distinct atoms and continuum many noncomputable ones.

A deterministic sequential transducer reads a symbol, changes state and writes an arbitrary finite word, possibly empty. Only infinite outputs count as streams. Write $x\ge y$ if such a transducer maps $x$ to $y$. These transductions compose by feeding each finite output through the next machine. Mutual transducibility is degree equivalence. The bottom degree consists of the ultimately periodic words. Indeed a finite machine reading a periodic tail eventually cycles at period boundaries, and any ultimately periodic word can be emitted by a machine ignoring its input.

The assertion that $x$ has atom degree therefore means that $x$ is not ultimately periodic and every infinite transduct $y$ of $x$ is either ultimately periodic or can be transduced back to $x$. Binary streams suffice because any fixed finite alphabet admits a fixed-length binary code with a finite-state inverse.

## The construction

Effectively list the binary transducers as $M_0,M_1,\ldots$. We construct pairs of distinct words $A_i,B_i$ of common positive length, starting with $A_0=0$, $B_0=1$. Each new word is a concatenation of words of the preceding pair.

At step $i$ use only the transitions of $M_i$. Write $[w]$ for the map on all its states induced by the finite word $w$, multiplying in reading order. Any element of a finite monoid has an idempotent positive power by eventual periodicity. All exponents here can be found by finite search.

Abbreviate $A_i,B_i$ to $A,B$. Take $t\ge2$ with $[A^t]=[A^{2t}]$. The words
$$
U=A^t B A^{2t},\qquad V=A^{2t} B A^t
$$
have the same transition map. They have equal lengths and differ just after the first $t$ copies of $A$, where one has block $B$ and the other has $A$. Take $r\ge1$ making the common map of $X=U^r$ and $Y=V^r$ idempotent, say $e$. Set
$$
A_{i+1}=XY,\qquad B_{i+1}=YX.
$$
These are distinct since $X,Y$ have equal lengths and differ. Both induce $e$. **From every state in the image of $e$, both words return to that very state and write outputs of equal length.** Each half returns to the state, so the two outputs are the same two finite words concatenated in opposite orders.

For any $z\in\{0,1\}^{\mathbb N}$, take $C_i=A_i$ if $z_i=0$ and $C_i=B_i$ if $z_i=1$, and set
$$
x(z)=C_0 C_1 C_2 \cdots.
$$

## Every machine either loses the distinction or preserves it

Fix $i$. After reading through $C_{i+1}$ the machine $M_i$ is in a state in the image of $e$, since the last block induces $e$. The remaining input is a concatenation of $A_{i+1}$ and $B_{i+1}$, by nesting. The state at all these block boundaries is the same. Thus beyond a finite prefix the output is obtained by replacing the two input blocks by fixed words $P,Q$ of equal length.

If both are empty the output is finite. If they agree and are nonempty the output is ultimately periodic. If $P\ne Q$, their common length is positive. A finite machine can discard the known output prefix, emit the known input prefix, and read chunks of that common length. On each it emits the corresponding input block. If the discarded prefix is empty, the machine can emit the initial input prefix on its first transition. In all cases involving an infinite nonperiodic output the input is recovered. The decoder can depend on the machine and on the finite prefix of the chosen stream, as required for transducibility.

## Aperiodicity and cardinality

In fact every $x(z)$ is aperiodic. For arbitrarily large $i$ the word $C_{i+1}$ contains $A_i A_i B_i$ because $t\ge2$. If a tail had period $p$, take such an occurrence in that tail with $|A_i|\ge p$. The two equal copies start at positions whose following streams agree through at least one full period. Those two streams must then agree forever. Comparing their next blocks gives $A_i=B_i$, a contradiction.

The block positions and the two candidate words at every position are computable independently of $z$. Thus $x(z)$ and $z$ compute one another. This proves the Turing-degree assertion. Alternatively, the map $z\mapsto x(z)$ is injective, while each transducer degree is countable because there are only countably many machines. A union of fewer than continuum many countable sets has cardinal less than the continuum. At most countably many degrees contain a computable word.

## A computable perfect family of incomparable atoms

There is also an effective way to obtain pairwise incomparability without choosing representatives. Build a binary tree of finite strings of choices for the $C_i$. At each round split every current leaf by appending 0 and 1. Then process every ordered pair of distinct new leaves and every one of the first finitely many transducers, increasing this finite bound by one each round.

For a requirement that $M_i$ should never send a stream through leaf $s$ to one through leaf $t$, first lengthen $s$ through the choice of $C_{i+1}$. Compute its current state and the two output blocks. If their common length is zero, every source continuation has finite output. Otherwise the output grows without bound on every continuation, and we may extend $s$ by zeros until the output covers the entire next choice block for $t$. The two possible target blocks are distinct and of known equal length. Append one to $t$ that disagrees with the output at that location. This disagreement is permanent. All previously settled requirements are preserved under extension. The finite search in each round terminates.

Different branches eventually occupy distinct leaves and are tested in both directions against every machine. The map from branch bits to streams is computable and continuous. Its inverse on the image is computable by reading the choice bits at the successive splitting positions. Thus the set is perfect, all its elements have atom degree, and different elements are incomparable. For instance every Turing degree contains infinitely many distinct transducer atom degrees, by taking infinitely many different branches of that Turing degree. This refinement uses the written aperiodicity argument.

## Relation to the formal result

The [earlier paper and Lean proof](../transducer-atoms/README.md) establish the cardinality and noncomputability results. Here we give the additional effective perfect-family argument and its consequence for every Turing degree.

## Priority and scope

The older [Acta Informatica paper](https://doi.org/10.1007/s00236-019-00353-7) proves results on the related question of noncomputable degrees with no nonzero computable predecessor. Such a degree need not be an atom. [Claude and Endrullis’s October 2026 note](https://joerg.endrullis.de/assets/research/transducer-degrees-note.pdf) gives structural restrictions on possible atoms. Searches for transducer degrees, noncomputable atoms, continuum many atoms, AI-assisted solutions, [OpenAI's public mathematics index](https://github.com/openai/math/blob/main/overview.tex) and [Davis's public repository](https://github.com/1337isnot1337/solved-conjectures) did not locate an earlier proof of the Turing-degree assertion. This is provisional and does not establish historical priority.

A separate question concerning the Thue–Morse degree was already answered negatively by Marcel Horbach with ChatGPT, as recorded on [Endrullis’s page](https://joerg.endrullis.de/research/finite-state-transducers/). No credit for that answer or claim to a prize is made here.

## Related questions

Other notes concern [minimal covers for rapidly growing gaps](COVERS.md) and [the obstruction to introducing a new prime](PRIMES.md). The latter also leads to a [cycle test for recurrent states](FIBERS.md), an [application to nilpotent groups](NILPOTENT.md) and a [three-state theorem with a discrepancy threshold](SWITCHES.md). These are written proofs with [two formal lemmas](CLOCKS.md).

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
