"""Verify the surgery matrices for arbitrary positive rank in twisted.tex.

The labels use the binary coordinates and right actions in twisted_check.py.
Use the same determinant by permutations as the integral relation check.
"""
from twisted_check import POINTS, dual, inverse, linear, minor


def block(actions):
    # A unit signed crossing between sheets i and ig contributes also
    # the transpose. The diagonal is forced by zero row sum.
    a, b, c = actions
    entries = [[0] * 7 for _ in POINTS]
    for g, sign in ((a, -1), (b, 1), (c, 1)):
        for i in POINTS:
            j = g[i]
            if i != j:
                entries[i - 1][j - 1] += sign
                entries[j - 1][i - 1] += sign
                entries[i - 1][i - 1] -= sign
                entries[j - 1][j - 1] -= sign
    for i in POINTS:
        assert sum(entries[i - 1]) == 0
        for j in POINTS:
            delta = int(i == j)
            assert entries[i - 1][j - 1] == sum(
                w * (2 * delta - int(g[i] == j) - int(inverse(g)[i] == j))
                for g, w in ((a, 1), (b, -1), (c, -1))
            )
    return entries


def main():
    actions = (linear(2, 4, 3), linear(1, 2, 5), linear(1, 4, 2))
    for action in (actions, tuple(map(dual, actions))):
        entries = block(action)
        print("actions", *(g[1:] for g in action))
        for row in entries:
            print(*row)
        for k in range(7):
            rows = entries[:k] + entries[k + 1:]
            columns = [j for j in POINTS if j != k + 1]
            assert minor(rows, columns) == -1
        print("all seven principal cofactors equal -1")


if __name__ == "__main__":
    main()
