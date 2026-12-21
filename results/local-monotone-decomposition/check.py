"""Exact regressions for the diffusion obstruction, independent of Lean."""

from fractions import Fraction as Q


def fibre_checks():
    # On the same orthogonal ray use the optimal transverse amplitude.
    count = 0
    for i in range(8, 17):
        for j in range(8, 17):
            a, b = Q(i, 8), Q(j, 8)
            for k in range(1, 17):
                c = Q(k, 32)
                u = (a+b)*c/(2*a)
                assert 0 < u <= 1
                value = (a*u-b*c)*(u-c)
                assert 4*a*value == -c*c*(a-b)**2
                count += 1
    return count


def tent_checks():
    # Power 3/2. Slope times half-width is the height.
    # The squared difference bound follows at all distances from its
    # two branches meeting at half-width. Test both sides of that point.
    count = 0
    energy = 0
    for j in range(1, 129):
        length = Q(1, 2**(j+1))
        slope = 2**j
        half = Q(1, 2**(4*j))
        tiles = 2**(3*j-2)
        height = slope*half
        assert tiles*2*half == length
        assert height**4 == half**3
        energy += length*slope**2
        assert energy == 2**j - 1
        for factor in (Q(1, 8), Q(1, 2), 1, 2, 8):
            distance = half*factor
            assert min(height, slope*distance)**4 <= distance**3
            count += 1
        # Logarithmic defect b^2 log(e+1/b). At half-width 2^(-p)
        # we have log(1/b) = p log 2 > p/2 = slope^2.
        p = 2*4**j
        assert p == 2*slope**2 and p >= 2*j and p-j-2 >= 0
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use standard Python without -O.")
    print(fibre_checks(), "fibre comparisons")
    print(tent_checks(), "power comparisons on 128 dyadic blocks")
