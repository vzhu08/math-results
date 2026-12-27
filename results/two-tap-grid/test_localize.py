"""Exact local checks. Run python -B test_localize.py in this directory."""
from math import gcd
from unittest import TestCase, main

from allocate import assess
from certificate import encode, verify
from grid import F, projector
from localize import columns, critical, family, first_missing, simple_projector


def supported(d, base):
    while gcd(d, base) > 1:
        d //= gcd(d, base)
    return d == 1


class RadixTest(TestCase):
    def test_reconstruction(self):
        for n in range(2, 10):
            for base, p in [(2, 3), (3, 2), (6, 5), (30, 7)]:
                self.assertEqual(first_missing(base), p)
                for s, e in [(1, 0), (5, 13)]:
                    terms, q = family(n, base, s, e)
                    self.assertEqual(len(terms), n+(n+p-2)//p)
                    D, _, energy = encode(n, terms)
                    self.assertTrue(supported(D, base))
                    self.assertGreaterEqual(q, base**s)
                    self.assertLessEqual(max(energy[n+1:], default=0)
                                         * q**4 * base**(2*e), 10**8)

    def test_link(self):
        # Removing the adjustment preserves the spectrum and loses radix support.
        roots = [critical(4, 16)+16*i for i in range(4)]
        cols = columns(roots, 3, F(1))
        P = simple_projector(cols, roots[0])
        self.assertTrue(any(x.denominator % 3 == 0 for row in P for x in row))

    def test_projectors(self):
        roots = [-3, 5, 13, 21, 29]
        cols = columns(roots, 2, F(81, 80))
        for x in roots:
            self.assertEqual(simple_projector(cols, x),
                             projector(list(zip(*cols)), roots, x))

    def test_weights(self):
        for n, base in [(2, 3), (5, 2), (7, 6), (8, 3)]:
            p = first_missing(base)
            k = (n+p-2)//p
            for tail in [[0]*k, [7, 7, 1]+[0]*k, [25]*(3*(n+k)+1)]:
                bits = [25]*n+tail
                D, factors, t = assess(n, base, bits)
                self.assertTrue(supported(D, base))
                self.assertGreater(t, 0)
                self.assertEqual(set(factors), set(range(
                    n if tail[0] == 25 else 0, len(bits))))
                verify(n, D, list(factors.values()))
                self.assertEqual(assess(n, base, [300]*(n-1)+[25]+tail)[:2],
                                 (D, factors))

    def test_rejection(self):
        for args in [(5, 2, [4]*6), (2, 1, [1]*3), (2, 2, [3, 1, 2]),
                     (2, 2, [3, 1, -1]), (2, 2, [1.5]*3)]:
            with self.assertRaises(ValueError):
                assess(*args)
        for args in [(1, 2, 1), (4, 2, 0), (3, 3, 4, -1)]:
            with self.assertRaises(ValueError):
                family(*args)


if __name__ == "__main__":
    main()
