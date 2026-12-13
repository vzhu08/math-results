# Continuum many minimal covers above rapidly growing gap streams

**Vincent Zhu** · Research direction · Research note v1 · 12 December 2026

[Main note](README.md) · [Results index](../../README.md)

This is separate from the [Lean proof about atoms](../transducer-atoms/README.md). [Endrullis and collaborators](https://joerg.endrullis.de/research/finite-state-transducers/) ask whether every finite-state transducer degree has a minimal cover. This note proves the assertion for a class of nonzero degrees, including those of the gap sequences $2^n$ and $n!$. The question for arbitrary degrees remains open.

Write $u\ge v$ when a deterministic sequential finite-state transducer on $u$ writes $v$. Empty and multi-letter outputs are allowed. A minimal cover of $x$ is a $y>x$ such that $y\ge z\ge x$ implies $z\equiv x$ or $z\equiv y$. We freely use finite alphabets and ignore fixed finite prefixes. These conventions preserve degrees by fixed-length coding, and by deleting and inserting known prefixes.

## Result

Take an eventually nondecreasing, positive integer function $f(n)$ for $n\ge1$ such that

1. $f(n)\bmod m$ is ultimately periodic for every $m\ge1$,
2. $f(n)/n\to\infty$, and
3. $f(\lfloor\theta n\rfloor)/f(n)\to0$ for each fixed $0<\theta<1$.

Then the degree of $x=\prod_{n\ge1}0^{f(n)}1$ has **continuum many pairwise incomparable minimal covers**. For both $2^n$ and $n!$ the three hypotheses follow directly. The argument does not require $f$ to be computable.

## An auxiliary length that is usually bounded

For $n\ge1$ put $d(n)=\max\{k\ge1:k!\mid n\}$. For a parameter $\epsilon\in\{1,2\}^{\mathbb N_{>0}}$ let
$$
h(n)=d(n)!\,\epsilon_{d(n)},\qquad
y_\epsilon=\prod_{n\ge1}0^{f(n)}2^{h(n)}1 .
$$
Thus $h(n)\le 2n$. Outside the multiples of $K!$, $h$ is bounded and determined by $n\bmod K!$. On the multiples, $h$ is at least $K!$ and divisible by $K!$. For any fixed finite machine, one can take $K$ large enough that every such long run acts on its states by the same transformation. This follows from eventual periodicity of the powers of a single transition map.

We discard countably many parameters. For every fixed integer $c$, an offset $u\in\{0,1\}$, rationals $\alpha,\beta,\gamma$ with $\beta\ne0$, and positive integer $D$, discard the parameters satisfying
$$
 f(n+c)=\alpha f(n+u)+\beta h(n)+\gamma \tag{1}
$$
for all sufficiently large multiples of $D$. Each tuple rules out at most countably many sequences because substitution of $n=k!$ fixes every sufficiently late $\epsilon_k$. There remain continuum many choices. Fix one of them and let $y=y_\epsilon$. Erasing all 2s gives $y\ge x$.

## Alignment of a composite machine

Suppose $M(y)=z$ and $N(z)=x$. Follow the finite pair of states, updating the state of $N$ on each output word of $M$. Write a trace by placing a tick just before each input symbol of $N$, then writing the binary output of $N$ on that symbol. Thus erasing ticks from the trace gives $x$. The trace is computed both from $y$ by the composite machine and directly from $z$ by an augmented copy of $N$.

We record three facts about this trace.

**1. Repeated pieces.** The states at the start of successive rows of $y$ are eventually periodic in $n$. The transformations of full zero runs are eventually periodic by hypothesis 1 and $f(n)\to\infty$. Those of the 2-runs are eventually periodic by the property of $h$. The whole-row transformations are therefore eventually periodic, and iterating one period on a finite state set proves the assertion.

More precisely, after discarding a finite prefix, split into finitely many residue classes of $n$ with a common period $D$. In each class the zero run gives a fixed beginning and end and a fixed trace word repeated $a f(n)+b$ times, with rational $a>0,b$. The 2-run gives a fixed word on the bounded classes and an analogous repeated word with count $a' h(n)+b'$ on the large class. Indeed one may take $D=K!$ by enlarging $K$ to include all earlier periods as divisors, treating the finitely many other values of $h$ as bounded. The large class is $D\mid n$. The separating symbol contributes a fixed trace per class. These claims follow by entering the cycle on a unary input and fixing the terminal residue of the length.

**2. One long zero contribution per row.** No repeated trace word with unbounded repetition count can contain a 1, since it would give consecutive 1s at bounded distance arbitrarily late in $x$. In the large class $h$ is unbounded along factorials, which suffices. The number of 1s in a row is now eventually periodic, say with positive mean $\lambda$. Hence the output run indices in row $n$ are $\lambda n+O(1)$.

Call a row productive if its repeated zero-input trace word contains an output zero. The productive classes have positive density. Otherwise the first $n$ rows would give only $O(n^2)$ binary output symbols, whereas the sum of the first $\lambda n+O(1)$ values of $f$ grows faster than $n^2$ by hypothesis 2. Consecutive productive pieces thus have bounded spacing in input rows.

Between successive 1s there must eventually be a productive piece. Otherwise the corresponding output zero run would have length $O(n)$, since it uses boundedly many rows, each with at most $O(n)$ output outside productive pieces. This contradicts $f(\lambda n+O(1))/n\to\infty$. Each productive piece lies in a single output zero run. Thus $\lambda\le1$. If $\lambda<1$, a productive piece in row $n$ contributes at least $c_0 f(n)$ zeros for some fixed $c_0>0$ at large $n$, more than the entire output run allows by hypothesis 3. Hence $\lambda=1$.

By periodicity every sufficiently late row is productive, and exactly one output 1 occurs between consecutive productive pieces. Indeed every late output run uses at least one such piece, and the two counts over a period agree. Thus for some fixed integer $c$ the productive piece of row $n$ belongs to the output run of length $f(n+c)$.

**3. No unbounded binary contribution from the 2-runs.** If the repeated trace word of the large 2-run contained a zero, it would contribute a positive rational multiple of $h(n)$ plus a constant to one of the two adjacent output lengths. Its side of the separating 1 is fixed on the class $D\mid n$. All other 2-runs adjacent to this length are bounded because $D\ge2$. This gives (1) with $u=0$ for the earlier output run or $u=1$ for the later one, a contradiction.

It follows that on each row class, with rational constants $\alpha_j>0,\gamma_j$,
$$
f(n+c)=\alpha_j f(n)+\gamma_j,\qquad j=n\bmod D. \tag{2}
$$
The bounded beginning and end fragments contribute fixed amounts in each class. The marker in between determines which side each fragment contributes to.

## Reading the intermediate output

If the repeated trace word for the large 2-runs is empty, $M$ emits nothing during those cycles. In that case $x$ generates $z$ by simulating $M$, supplying a bounded representative for each 2-run on the large class, and the exact 2-run on each other class. The representative has the same action and output since the omitted cycles have empty output. The finite control can count row classes. Thus $z\equiv x$.

Otherwise that repeated trace word consists of ticks alone. We show how to transduce $z$ back to $y$. In the trace, every large 2-run for $D\mid n$ gives one maximal string of consecutive ticks of length
$$
L(n)=\rho h(n)+\eta,\qquad \rho>0,
$$
with fixed rational coefficients. Indeed each neighboring productive piece has regularly spaced zeros and fixed beginning and end phases. Extending the tick string at either end thus adds fixed bounded amounts. All other tick strings have uniformly bounded length. Relative to the separating 1 between productive pieces $n$ and $n+1$, the long tick string lies on a fixed side with a fixed bounded number of binary symbols in between. These data are independent of $n$ on the large class.

Pass to a multiple $K!$ of $D$ with $K$ sufficiently large. On multiples of $K!$ we have $h(n)\ge K!$ and elsewhere $h(n)\le2(K-1)!$. Choose a fixed tick threshold between $\rho\,2(K-1)!+\eta$ and $\rho K!+\eta$, larger than the bound for all other tick strings. The strings exceeding the threshold now identify precisely the special rows $K!\mid n$. All remaining $h(n)$ are known from the row number modulo $K!$.

Here are implementation details to make the sequential decoding explicit.

* Regard such a detected tick string as a single event with a unary payload. A finite counter handles the threshold and the bounded start and end of the string. From $L(n)$ emit $h(n)$ copies of 2 by the inverse affine formula. On a unary input any positive rational rate and fixed rational correction on the allowed lengths is implemented by emitting a fixed number per complete denominator block and handling the remainder at the end. A bounded initial delay permits negative corrections. No unbounded counter is required.
* Move the event to just before the corresponding binary 1 in the trace with ordinary ticks erased. If the event is later, keep a buffer of the fixed number of intervening symbols including the 1. If it is earlier, those intervening symbols are a known fixed number of zeros. Emit them in advance and skip them on arrival. One uniform bounded delay away from the events permits flushing any previously buffered symbols. The binary gaps tend to infinity, so different corrections are disjoint on a tail.
* The result is a stream of rows $0^{f(n+c)}2^{h(n)}1$ on special rows and $0^{f(n+c)}1$ elsewhere. Restore the bounded missing 2-runs by the row residue. Invert (2) on each zero run by the same finite-state unary conversion. Rows can be renumbered by the fixed shift at the start, with finite prefixes hard-coded.

Thus in the remaining case $z\ge y$. This proves the dichotomy for every intermediate degree.

## Strictness and abundance

If $x$ could generate $y$, compose the erasure $y\to x$ with this proposed map $x\to y$ and then erase again. In the trace argument take $M$ to be the first two maps and $N$ the final erasure. The large 2-runs of the input $y$ give no trace at all. In a productive zero-input piece there is at least one binary zero per repetition. All tick-only stretches are consequently bounded. But $M(y)=y$ contains arbitrarily long runs of 2s, which the final erasure turns into arbitrarily long tick-only stretches. This contradiction proves $y>x$.

Finally the streams for distinct $\epsilon$ are different, since $n=k!$ determines $\epsilon_k$ for $k\ge2$ and $n=1$ determines $\epsilon_1$. Each degree is countable. Continuum many streams survive the exclusions, so continuum many distinct degrees occur. Two distinct minimal covers of the same degree are incomparable.

**Scope and sources.** This is a written argument without formal verification. It uses elementary eventual periodicity of finite transition maps. The comparison points are the [2015 problem list](https://joerg.endrullis.de/assets/papers/streams-degrees-transducibility-2015.pdf) and [the October 2026 note with Claude](https://joerg.endrullis.de/assets/research/transducer-degrees-note.pdf), including the results on exponential lower cones and cubic covers. The public searches for this particular family of covers did not locate another claim.

**Contributions.** Vincent Zhu directed the research. AI systems developed the arguments, prepared this text and assisted with checks. Prior results are credited where used.
