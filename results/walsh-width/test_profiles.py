"""Boundary examples and independent regression checks for check_profiles.py."""
from collections import Counter, defaultdict
from itertools import product
from unittest import TestCase, main

import check_profiles as cp


def layout(row_uniform, col_uniform):
    """Produce labels only. No claim of a width-63 fit."""
    def cell(i, j):
        a, x, y = i//4, (i//2) % 2, i % 2
        b, z, w = j//4, (j//2) % 2, j % 2
        left = x if row_uniform else a % 2
        right = z if col_uniform else b % 2
        if left == right:
            tail = b if col_uniform else 2*(b//2)+z
            return 2*a+(y ^ w), 32*x+16*y+tail
        tail = a if row_uniform else 2*(a//2)+x
        return 32+2*b+(y ^ w), 32*z+16*w+tail

    return [[cell(i, j) for j in range(64)] for i in range(64)]


def plain_tail(tail, v, a, spare):
    """Maximum at every prefix by unpruned state propagation."""
    states = {spare: 0}
    for x in tail:
        after = {}
        for left, total in states.items():
            for k, s in enumerate(cp.S[x]):
                new = left+v-max(a, s)
                if new >= 0:
                    after[new] = max(after.get(new, 0), total+k)
        states = after
    return max(states.values())


class CertificateTests(TestCase):
    def test_pair_bound(self):
        self.assertEqual(cp.two_lines(),
                         {0: 272, 1: 296, 2: 1386, 3: 766, 4: 766, 5: 338})

    def test_pruning(self):
        tails = [(1,)*8, (16, 7, 7, 1, 1), (8, 5, 4, 3), (2,)*8]
        for tail, v, extra in product(tails, (21, 24, 32, 41), (0, 9, 27)):
            for a in (0, v//2, v):
                n = plain_tail(tail, v, a, extra)
                self.assertTrue(cp.can_finish(tail, v, a, n, extra))
                self.assertFalse(cp.can_finish(tail, v, a, n+1, extra))

    def test_single_line_is_insufficient(self):
        half = (32,)+(1,)*32
        paired = (16, 16)+(4,)*8
        self.assertFalse(any(cp.parameters(half, 32)))
        self.assertIn((0, 0, 11), list(cp.parameters(paired, 24)))
        self.assertIn((0, 0, 15), list(cp.parameters(paired, 32)))

    def test_four_layouts(self):
        for ru, cu in product((False, True), repeat=2):
            square = layout(ru, cu)
            labels = [cell for row in square for cell in row]
            self.assertEqual(set(labels), set(product(range(64), repeat=2)))
            for lines, offset, uniform in [(square, 0, cu), (zip(*square), 32, ru)]:
                for i, line in enumerate(lines):
                    groups = defaultdict(set)
                    for t, a in line:
                        groups[t].add(a)
                    big = offset+2*(i//4)
                    self.assertEqual(sorted(t for t in groups if len(groups[t]) >= 16),
                                     [big, big+1])
                    self.assertEqual(Counter(map(len, groups.values())),
                                     {16: 2, 1: 32} if uniform else {16: 2, 2: 16})
                    for t in list(groups):
                        def differences(values):
                            first = min(values)
                            return {x ^ first for x in values}
                        d = differences(groups[t])
                        self.assertEqual(d, differences(groups[t ^ 1]))
                        if t in (big, big+1):
                            self.assertEqual(d, set(range(16)))


if __name__ == "__main__":
    main()
