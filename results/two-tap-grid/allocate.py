"""Private tail-weight construction. Only the maximum weighted norm is priced."""
from grid import F
from localize import first_missing, family, ceiling_power
from certificate import encode


def share(term, indices, weight, base):
    """Divide one term among slots on a common radix grid."""
    mass = sum(weight[i] for i in indices)
    P = ceiling_power(base, mass)
    counts = [weight[i]*P//mass for i in indices]
    left = P-sum(counts)
    a, b, M = term
    for j, (i, c) in enumerate(zip(indices, counts)):
        f = F(c+(j < left), P)
        yield i, (a*f, b*f, M)


def allocate(n, base, bits):
    """Map nonzero slot indices to triples. Omitted slots have zero value."""
    if type(n) is not int or n < 2:
        raise ValueError("dimension must be at least two")
    p = first_missing(base)
    k = (n+p-2)//p
    g = n+k
    m = len(bits)
    if m < g:
        raise ValueError("fewer slots than the radix rank")
    if (any(type(b) is not int or b < 0 for b in bits) or
            any(b < c for b, c in zip(bits, bits[1:]))):
        raise ValueError("need sorted nonnegative integer bits")
    # No need to materialize the possibly much larger first n-1 weights.
    weight = {i: 1 << bits[i] for i in range(n-1, m)}
    tail = sum(weight[i] for i in range(n, m))
    threshold = weight[n-1]
    assignment = {}
    if tail <= 2*g*threshold:
        scale, extra = 1, 0
        while tail*base**(scale*(n+1)) < threshold:
            scale += 1
        while base**extra < tail:
            extra += 1
        terms, _ = family(n, base, scale, extra)
        assignment.update(enumerate(terms[:n]))
        last = m-k+1
        assignment.update(share(terms[n], range(n, last), weight, base))
        assignment.update(enumerate(terms[n+1:], last))
    else:
        terms, _ = family(n, base, 1)
        start = n
        for j, term in enumerate(terms):
            stop = start
            if j == g-1:
                stop = m
            else:
                mass = 0
                while 2*g*mass < tail:
                    mass += weight[stop]
                    stop += 1
            assignment.update(share(term, range(start, stop), weight, base))
            start = stop
    return assignment


def assess(n, base, bits):
    """Return exact D, indexed integer triples and squared maximum cost."""
    slots = allocate(n, base, bits)
    D, factors, energy = encode(n, slots.values())
    cost2 = max(e/(1 << (2*bits[i])) for i, e in zip(slots, energy))
    return D, dict(zip(slots, factors)), cost2
