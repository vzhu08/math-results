"""Check the positive affine remap and its entropy loss using rationals only."""

from fractions import Fraction as Q


def moment(k, a, b, left, right):
    """Integral of x^k (a + b*x) from left to right."""
    def primitive(x):
        return a * x**(k+1) / (k+1) + b * x**(k+2) / (k+2)
    return primitive(Q(right)) - primitive(Q(left))


def log_bounds(s):
    """Enclose log s using the signed power series in z=(s-1)/(s+1)."""
    z = (s-1) / (s+1)
    n = 40
    val = sum(2*z**(2*j+1) / (2*j+1) for j in range(n))
    tail = 2*abs(z)**(2*n+1) / ((2*n+1)*(1-z*z))
    return val - tail, val + tail


def entropy(pair):
    """Enclose minus the integral of u log u on an affine unit cell."""
    def primitive(s):
        return [s*s*(v-Q(1, 2))/2 for v in log_bounds(s)]
    a, b = sorted(map(Q, pair))
    assert 0 < a < b
    al, au = primitive(a)
    bl, bu = primitive(b)
    return (al-bu)/(b-a), (au-bl)/(b-a)


def check():
    shift = Q(1, 8)
    data = [(1, 10), (7, 1)]
    result = [(Q(161, 512), Q(4439, 512)), (Q(4439, 512), Q(689, 512))]
    for i, (a, b) in enumerate(data):
        c, d = data[i-1]
        p, q = result[i]
        for k in (0, 1):
            first = moment(k, d-shift*(d-c), d-c, 0, shift)
            rest = moment(k, a-shift*(b-a), b-a, shift, 1)
            assert first + rest == moment(k, p, q-p, 0, 1)
            print("cell", i, "moment", k, first+rest)
    lower = sum(entropy(x)[0] for x in result) - sum(entropy(x)[1] for x in data)
    upper = sum(entropy(x)[1] for x in result) - sum(entropy(x)[0] for x in data)
    assert Q(-3067, 100000) < lower <= upper < Q(-3065, 100000)
    print("Verified -0.03067 < S(after) - S(before) < -0.03065")


if __name__ == "__main__":
    check()
