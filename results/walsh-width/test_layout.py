"""Examples where the mixed-line label constraint changes the answer."""
from itertools import product
from unittest import TestCase, main

from check_layout import screen
from test_profiles import layout


class LabelTests(TestCase):
    def test_examples(self):
        for u, v in product((False, True), repeat=2):
            self.assertIsNone(screen(layout(u, v)))

    def test_parity_beyond_the_local_shapes(self):
        square = layout(False, False)
        for i in (0, 2):
            square[i][0], square[i][8] = square[i][8], square[i][0]
        self.assertIsNone(screen(square, mixed=False))
        reason = screen(square)
        self.assertEqual(reason[0], "mixed row")
        self.assertEqual(reason[1], 0)
        self.assertEqual(reason[-1], 2)

    def test_reject_bad_inputs(self):
        with self.assertRaises(ValueError):
            screen([])
        square = layout(False, True)
        square[0][0] = square[0][1]
        with self.assertRaises(ValueError):
            screen(square)

    def test_bad_direction(self):
        square = layout(True, True)
        square[0][0], square[1][1] = square[1][1], square[0][0]
        self.assertEqual(screen(square), ("row", 0,
                         "character labels do not form a four-flat"))


if __name__ == "__main__":
    main()
