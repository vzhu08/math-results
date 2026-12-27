"""Check the two finite case splits in the triangle and prism arguments."""
from collections import Counter
from itertools import combinations, product

# Cyclic order: a, two base positions, b, bx position, xa position.
A, B = 0, 3
SLOTS = (1, 2, 4, 5)


def cross(first, second):
    x, y = sorted(first)
    z, t = sorted(second)
    return x < z < y < t or z < x < t < y


def compatible(chords, added):
    return all(
        not cross(e, f) for e in added for f in chords + added
    )


def pick(left, right, exits):
    for colors in product((A, B), repeat=len(exits)):
        here = list(zip(exits, colors))
        there = [(x, A + B - y) for x, y in here]
        if compatible(left, here) and compatible(right, there):
            return colors
    raise ValueError((left, right, exits))


def triangle():
    counts = Counter()
    # For each leg either no corner arc, or one in the left or right disk.
    for labels in product((0, 1, 2), repeat=2):
        arcs = list(zip(labels, [(4, A), (5, B)]))
        left = [c for label, c in arcs if label == 1]
        right = [c for label, c in arcs if label == 2]
        free = set(SLOTS) - {x for x, y in left + right}
        options = [(left, right)]
        for chord in combinations(sorted(free), 2):
            if chord != (1, 2):  # a pair of edges cannot meet twice
                options += [(left + [chord], right), (left, right + [chord])]
        for first, second in options:
            remaining = set(SLOTS) - {v for c in first + second for v in c}
            for size in range(1, len(remaining) + 1):
                for exits in combinations(sorted(remaining), size):
                    pick(first, second, exits)
                    counts[size] += 1
    if counts != {1: 60, 2: 32, 3: 8, 4: 1}:
        raise ValueError(counts)
    return dict(sorted(counts.items()))


def prism():
    counts = Counter()
    # Pairs on the same side are 01, 23, 45. Bottom pairs are 12, 34, 50.
    for different in product((0, 1), repeat=3):
        solutions = []
        for word in product((0, 1), repeat=6):
            if any(word[i] == word[(i + 1) % 6] for i in (1, 3, 5)):
                continue
            if tuple(word[i] ^ word[i + 1] for i in (0, 2, 4)) != different:
                continue
            if sum(word[i - 1] != word[i] for i in range(6)) < 4:
                raise ValueError(word)
            solutions.append(word)
        if solutions and solutions != [solutions[0], tuple(1 - x for x in solutions[0])]:
            raise ValueError(solutions)
        counts[len(solutions)] += 1
    if counts != {0: 4, 2: 4}:
        raise ValueError(counts)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    print("Triangle cases grouped by exits", triangle())
    print("Prism patterns grouped by number of colorings", prism())
