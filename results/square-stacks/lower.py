"""Check a width-by-width witness, with a different representation from the search."""
from pathlib import Path


def verify(n, expected, steps):
    full = (1 << n) - 1
    rows = [full]  # supporting floor
    taken = set()
    for token in steps:
        x, s = map(int, token.split("/"))
        if s in taken or s < 1 or x < 0 or x + s > n:
            raise ValueError(f"{n} invalid square {token}")
        taken.add(s)
        mask = ((1 << s) - 1) << x
        y = max(i for i, row in enumerate(rows) if row & mask)
        if rows[y] & mask != mask:
            raise ValueError(f"{n} unsupported square {token}")
        while len(rows) <= y + s:
            rows.append(0)
        for i in range(y + 1, y + s + 1):
            if rows[i] & mask:
                raise ValueError(f"{n} overlapping square {token}")
            rows[i] |= mask
    height = next(i for i, row in enumerate(rows[1:] + [0]) if row != full)
    if height != expected:
        raise ValueError(f"{n} height {height}, expected {expected}")
    return len(taken)


def main():
    path = Path(__file__).with_name("witnesses.txt")
    lines = path.read_text(encoding="ascii").splitlines()
    if len(lines) != 61:
        raise ValueError("Expected a record for each of 61 widths.")
    total = 0
    for n, line in enumerate(lines, 1):
        width, expected, *steps = line.split()
        if int(width) != n:
            raise ValueError(f"Wrong width at {n}")
        total += verify(n, int(expected), steps)
    print(f"Checked {len(lines)} admissible stacks with {total} squares.")


if __name__ == "__main__":
    main()
