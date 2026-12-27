"""Private regression checks on both rational and binary summands."""
import unittest
from fractions import Fraction as F

import grid
from certificate import encode, verify, split


class GridTests(unittest.TestCase):
    def test_every_budget(self):
        for n in range(2, 10):
            for k in range(1, n//2+1):
                sizes = grid.blocks(n, k)
                roots = list(grid.choose_roots(sizes, False))
                K = grid.unscaled(roots)
                all_roots = sum(roots, [])
                M = grid.lcm(x.denominator for a in all_roots
                             for row in grid.projector(K, all_roots, a) for x in row)
                d = max(2, (n+k-2)//k)
                self.assertEqual(max(sizes), d)
                for q in (1, 2, 5, 9):
                    D, factors, costs = encode(n, grid.formula(n, k, q))
                    self.assertEqual(len(factors), n+k)
                    self.assertEqual((M*q**d) % D, 0)
                    err = sum(F(c, q**(len(g)-j))**2 for g in roots
                              for j, c in enumerate(grid.polynomial(g)[:-1]))
                    self.assertEqual(sum(costs[n:]), err)
                    self.assertGreaterEqual(err*D**2, 1)

    def test_binary_grid(self):
        for n in range(2, 11):
            k = n//2
            groups = list(grid.choose_roots(grid.blocks(n, k), True))
            roots = sum(groups, [])
            K = grid.unscaled(groups)
            M = grid.lcm(x.denominator for a in roots
                         for row in grid.projector(K, roots, a) for x in row)
            s = max(k, (M.bit_length()+1)//2)
            for q in (2**s, 2**(s+1)):
                Q = q*q
                D, factors, costs = encode(n, grid.formula(n, k, q, True))
                self.assertEqual(len(factors), n+k)
                self.assertEqual(Q % D, 0)
                link_error = Q - ((Q+M//2)//M)*M
                bound = sum(2**(4*j) for j in range(1, k+1))
                self.assertEqual(Q**2*sum(costs[n:]),
                                 bound+(len(groups)-1)*link_error**2)

    def test_companion(self):
        for n in (2, 4, 6, 8):
            roots = list(range(1, n//2+1))+list(range(-n//2, 0))
            rows = [list(grid._terms([roots], q)) for q in (7, 21)]
            for (a, A), (b, B) in zip(*rows):
                self.assertTrue(a*A[0][-1])
                self.assertEqual(a*A[0][-1], 3**n*b*B[0][-1])

    def test_invalid(self):
        for args in ((3, 2, 8), (3, 1, 0), (3, 1, 7, True),
                     (8, 4, 16, True), (8, 1, 64, True)):
            with self.assertRaises(ValueError):
                grid.formula(*args)
        for groups in ([[3, -3]], [[1, 2, -3]]):
            with self.assertRaises(ValueError):
                list(grid._terms(groups, 8, True))
        with self.assertRaises(ValueError):
            split((1, 0, [[1, 0], [0, 1]]), 1)
        D, factors, _ = encode(3, grid.formula(3, 1, 8))
        factors[0][1][1] += 1
        with self.assertRaises(ValueError):
            verify(3, D, factors)


if __name__ == "__main__":
    unittest.main()
