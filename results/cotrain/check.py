"""Exact finite checks for three estimates in the pair-law proof."""
from itertools import product


def signs(mask):
    return tuple(2 * ((mask >> i) & 1) - 1 for i in range(8))


def block_totals(h):
    return [3*h[i]+h[i+1] for i in range(0, 8, 2)]


def main():
    # Four equally weighted hidden states. Each has two atoms with
    # probabilities 3/4 and 1/4. All expectations below have denominator 64.
    funcs = [signs(i) for i in range(256)]
    weights = [3, 1] * 4
    B = [block_totals(h) for h in funcs]
    disagree = [sum((16-t*t)//2 for t in u) for u in B]
    f = signs(15)
    for i, h in enumerate(funcs):
        label = 4*sum(w*x*y for w, x, y in zip(weights, f, h))
        norm = sum(t*t for t in B[i])
        assert label*label <= 64*norm

    codes = set()
    for i, j in product(range(256), repeat=2):
        # Two predictors on separate views, rounded to first-view block signs.
        cross = sum((16-x*y)//2 for x, y in zip(B[i], B[j]))
        nearest = sum(2*(4-abs(t)) for t in B[i])
        assert nearest <= cross
        if cross <= 8:
            codes.add(tuple(t > 0 for t in B[i]))

        # Same two functions, now each evaluated on both views.
        v = [x-y for x, y in zip(funcs[i], funcs[j])]
        b = sum(t*t for t in block_totals(v))
        e = 4*sum(w*t*t for w, t in zip(weights, v))
        equal = [int(t == 0) for t in v]
        joint = 64-sum(t*t for t in block_totals(equal))
        assert 2*joint <= e
        assert e-b <= 4*(disagree[i]+disagree[j])
    assert len(codes) == 16

    # Imbalanced product pairs given Y. Integer masses in the second
    # view differ from those in the first, all conditionals sum to four.
    ys = (1, 1, -1, -1)
    xw, zw = (1, 3, 2, 2), (2, 2, 3, 1)
    for q, g in product((h[:4] for h in funcs[:16]), repeat=2):
        a = sum(w*v for w, v in zip(zw, g))
        b = sum(w*v*y for w, v, y in zip(zw, g, ys))
        # a and b are the affine coefficients multiplied by 8.
        for i, y in enumerate(ys):
            assert a+b*y == 2*sum(zw[j]*g[j] for j in range(4) if ys[j] == y)
        lhs = sum(q[i]*g[j]*xw[i]*zw[j]*(3 if ys[i] == 1 else 1)
                  for i, j in product(range(4), repeat=2) if ys[i] == ys[j])
        rhs = sum(q[i]*(a+b*ys[i])*xw[i]*(3 if ys[i] == 1 else 1)
                  for i in range(4))
        assert 2*lhs == rhs
    print("256 query bounds, 65536 predictor pairs, 16 sign maps, 256 transfers")


if __name__ == "__main__":
    main()
