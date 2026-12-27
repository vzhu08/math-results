"""Private binary link regressions, including an independent residual formula."""
import unittest

from balanced import balanced, distribute
from certificate import encode
from grid import product


class LinkTest(unittest.TestCase):
    def test_all_intervals(self):
        req = {(0, 4): 2430, (0, 2): 180, (1, 3): 100, (0, 1): 3, (2, 4): 31}
        moduli = distribute(4, req)
        for (s, r), d in req.items():
            self.assertEqual(product(moduli[s:r]) % d, 0)

    def test_binary(self):
        for n in range(2, 14):
            k = n//2
            for exponent in (k, k+2, k+14):
                q = 2**exponent
                terms, d, links = balanced(n, q)
                D, factors, energy = encode(n, terms)
                self.assertEqual(q*q % D, 0)
                self.assertEqual(len(factors), n+k)
                objective = sum(2**(4*j) for j in range(1, k+1))
                objective += sum((z-q*q)**2 for z in links)
                self.assertEqual(q**4*sum(energy[n:]), objective)
                self.assertTrue(all(abs(z-q*q) <= j for z, j in zip(links, d)))

    def test_example(self):
        terms, moduli, links = balanced(8, 2**16)
        self.assertEqual(moduli, [60, 240, 126])
        self.assertEqual([m-2**32 for m in links], [-16, -16, -4])
        self.assertEqual(sum(encode(8, terms)[2][8:])*2**64, 70432)
        for n, q in [(0, 8), (4, 0), (4, 17), (8, 8)]:
            with self.assertRaises(ValueError):
                balanced(n, q)


if __name__ == "__main__":
    unittest.main()
