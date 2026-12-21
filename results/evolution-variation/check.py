"""Rational illustrations of the concentration and diffusion calculations."""
from fractions import Fraction as F


def clip(x):
    return min(1, max(x, 0))


def cutoff(x):
    return min(clip(4*x-3), clip(6-4*x))


def concentration():
    count = 0
    for j in range(1, 13):
        r = 4**j
        lam = r**2
        for p in (2, 3, 4, 5):
            length = F(1, r**p)
            height = F(r, lam)
            assert 3*length < 1
            # Integral of the pth power of the V norm, plateau plus ramps.
            assert (height*lam)**p*length*(1+F(2, p+1)) == 1+F(2, p+1)
            # (L^(p') norm of derivative) raised to the power p.
            slope = height/length/lam
            assert slope**p*(2*length)**(p-1) == 2**(p-1)*F(r**2, lam**2)**p
            for k in range(3, 12):
                d = F(1, 2**k)
                left = r**(p-1)*cutoff(1)*clip(lam*height/r)
                right = r**(p-1)*cutoff(1+d)*clip(0)
                assert length*(left-right)*(r-(1+d)*r) == -d
                assert length*(r*d)**p == d**p
                count += 1
    return count


def diffusion():
    count = 0
    for a, b in [(2, 1), (F(5, 4), 1), (3, F(2, 3))]:
        for r, s in [(0, 1), (-2, 3), (1, -1), (2, 4)]:
            for c in [F(1, 3), 1, 5]:
                constant = b+c*(a*r-b*s)*(r-s)
                for k in range(1, 13):
                    t = F(a-b, 2**k*(1+abs(constant)))
                    pairing = t**2*(c*(a*r-b*s)*(r-s)
                                    +(a/t-b*(1+t)/t)*(-1))
                    assert pairing == -(a-b)*t+constant*t**2
                    assert pairing <= -(a-b)*t/2 < 0
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    print(concentration(), "concentration checks")
    print(diffusion(), "diffusion checks")
