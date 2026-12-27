"""Check necessary conditions on a 64 by 64 Walsh-label permutation.

Input is JSON, an array of rows containing [shift, character] pairs. Encode
each six-bit vector as an integer from 0 to 63. This label test cannot certify
a real width-63 construction. Supply a filename or read standard input.
"""
from collections import Counter, defaultdict
import json
from sys import argv, stdin


def validate(square):
    if len(square) != 64 or any(len(row) != 64 for row in square):
        raise ValueError("expected 64 rows of 64 labels")
    seen = set()
    for line in square:
        for t, a in line:
            if not all(type(x) is int and 0 <= x < 64 for x in (t, a)):
                raise ValueError("each coordinate must be an integer from 0 to 63")
            seen.add((t, a))
    if len(seen) != 4096:
        raise ValueError("the shift-character labels must be bijective")


def direction(values):
    x = min(values)
    return {x ^ y for y in values}


def inspect_line(line, sigma):
    labels = defaultdict(set)
    for t, a in line:
        labels[t].add(a)
    big = sorted(t for t, group in labels.items() if len(group) == 16)
    if len(big) != 2 or any(len(g) not in (1, 2, 16) for g in labels.values()):
        return "group sizes"
    if big[0] ^ big[1] != sigma:
        return "different shift pairing"
    space = direction(labels[big[0]])
    if any(x ^ y not in space for x in space for y in space):
        return "character labels do not form a four-flat"
    for t, group in labels.items():
        if t ^ sigma not in labels or direction(group) != direction(labels[t ^ sigma]):
            return "paired labels have different sizes or directions"
    return big[0]


def mixed_violation(lines, marks, color):
    for i, line in enumerate(lines):
        visible = {color[t] for t, _ in line}
        positions = [(j, t == marks[i], a) for j, (t, a) in enumerate(line)
                     if color[t] == marks[i]]
        for h, other in enumerate(lines):
            sums = {}
            for j, first, a in positions:
                c = color[other[j][0]]
                if c not in visible:
                    # The two high bits record the parities on the two flats.
                    sums[c] = sums.get(c, 0) ^ (a | (64 if first else 128))
            for c, value in sums.items():
                if value:
                    return i, h, c, value
    return None


def screen(square, *, mixed=True):
    """Return the first obstruction, or None if these tests do not decide."""
    validate(square)
    big = [t for t, n in Counter(x for x, _ in square[0]).items() if n == 16]
    if len(big) != 2:
        return "row 0 group sizes"
    sigma = big[0] ^ big[1]
    color = [min(t, t ^ sigma) for t in range(64)]
    rows, cols = square, list(zip(*square))
    marks = [[], []]
    for side, lines in enumerate((rows, cols)):
        for i, line in enumerate(lines):
            result = inspect_line(line, sigma)
            if isinstance(result, str):
                return ("row" if side == 0 else "column", i, result)
            marks[side].append(result)
    if set(marks[0]) & set(marks[1]):
        return "a color distinguishes both rows and columns"
    if any(n != 4 for side in marks for n in Counter(side).values()):
        return "color multiplicities"
    for i, line in enumerate(rows):
        for j, (t, _) in enumerate(line):
            if color[t] not in (marks[0][i], marks[1][j]):
                return ("third color", i, j)
    for side, lines in enumerate((rows, cols)):
        counts = [Counter(color[t] for t, _ in line) for line in lines]
        for c in set(marks[1-side]):
            if sorted(d[c] for d in counts) not in ([2]*64, [0]*32+[4]*32):
                return ("transverse counts", side, c)
        if mixed:
            fail = mixed_violation(lines, marks[side], color)
            if fail:
                return ("mixed row" if side == 0 else "mixed column",) + fail
    return None


if __name__ == "__main__":
    if len(argv) == 2:
        with open(argv[1], encoding="utf-8") as stream:
            data = json.load(stream)
    elif len(argv) == 1:
        data = json.load(stdin)
    else:
        raise SystemExit("usage: python check_layout.py [labels.json]")
    reason = screen(data)
    if reason:
        print("Excluded", reason)
    else:
        print("Undecided")
