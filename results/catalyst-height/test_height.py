"""Independent finite checks for the width-two minimum and exact return."""
from itertools import product
import unittest

if __package__:
    from . import check_height as ch
else:
    import check_height as ch


def site_map(A, B, frame, i):
    """Construct each integer 4 by 4 map in the original site basis."""
    u, v = frame
    det = u[0] * v[1] - u[1] * v[0]
    assert abs(det) == 1
    duals = [(det * v[1], -det * v[0]), (-det * u[1], det * u[0])]
    F = [[0] * 4 for _ in range(4)]
    for j, state in product(range(2), repeat=2):
        out = 1 - j if state == 0 else j
        image = v if state == 0 else u
        scale = 1 if j else (A**4 if not state else B**4)
        for k, l in product(range(2), repeat=2):
            F[2 * out + k][2 * j + l] += (
                (-scale if i == 0 else 1) * image[k] * duals[state][l])
    return F


class Checks(unittest.TestCase):
    def test_return(self):
        for m in (1, 2, 3, 4, 9, 20, 40, 80, 320):
            A, B = 8**m, 27**m
            H, frames = ch.minimum(m)
            maps = [site_map(A, B, f, i) for i, f in enumerate(frames)]
            K = {t: B * ch.prod(f[0][k] for f, k in zip(frames, t))
                 - A * ch.prod(f[1][k] for f, k in zip(frames, t))
                 for t in product(range(2), repeat=3)}
            self.assertEqual(H, max(map(abs, K.values())))
            for out in product(range(4), repeat=3):
                value = sum(
                    x * k * ch.prod(F[l][2 * j + r]
                                    for F, l, r in zip(maps, out, t))
                    for t, k in K.items()
                    for j, x in enumerate((1, (A * B)**2)))
                outer = set(l // 2 for l in out)
                y = (B**2, A**2)[out[0] // 2] if len(outer) == 1 else 0
                self.assertEqual(value, A * B * y * K[tuple(l % 2 for l in out)])

    def test_crossings(self):
        for T in range(1, 38):
            for d in range(1, 5):
                for n in range(1, d * T * T // 4 + 3):
                    j = ch.first(T, n, d)
                    k = next((z for z in range(T // 2 + 1)
                              if d * z * (T - z) >= n), T // 2 + 1)
                    self.assertEqual(min(j, T // 2 + 1), k)

    def test_early_failures(self):
        # The eventual optimal profile gives the wrong unrestricted result.
        for m, goal in enumerate((19, 384, 6144), 1):
            A, B = 8**m, 27**m
            self.assertEqual(ch.reduced(A, B)[0], goal)
            self.assertLess(ch.minimum(m)[0], goal)

    def test_invalid_index(self):
        for m in (True, 0, -1, 1.5):
            with self.assertRaises(ValueError):
                ch.minimum(m)

    def test_integer_bounds(self):
        # Independent finite search. For a seed H, (a+1)c<=H/A bounds a,b,c.
        for m in range(1, 13):
            A, B = 8**m, 27**m
            H = ch.seed(A, B)[0]
            K = H // A
            best = H
            sums = set()
            for a in range(1, K):
                hi = K // (a + 1)
                for b in range(1, hi + 1):
                    lo = max(b, ch.ceildiv(B - H, A * a * b))
                    top = min(hi, (B + H) // (A * (a + 1) * b))
                    for c in range(lo, top + 1):
                        best = min(best, ch.cost(A, B, a, b, c))
                        sums.add((2 * a + 1 + b + c, 2 * a + 1))
            self.assertEqual(ch.reduced(A, B)[0], best)
            self.assertTrue(sums.issubset(set(ch.choices(A, B, H))))


if __name__ == "__main__":
    unittest.main()
