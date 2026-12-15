"""Test the proposed small-prime residue partition for Shallit 9."""


def check():
    images = dict(zip("1234", ("12", "23", "14", "32")))
    word = "1"
    while len(word) < 3000:
        word = "".join(images[c] for c in word)
    prev = [1]*3000
    curr = list(map(int, word[:3000]))
    found = {p: set() for p in (2, 3, 5, 7)}
    for n in range(1, 61):
        if not all(curr):
            raise ArithmeticError("zero integer determinant")
        for i, value in enumerate(curr):
            for p, hits in found.items():
                if value % p == 0:
                    hits.add((i % 16, n % 16))
        if n & (n-1) == 0:
            print(n, *(d % (2**61-1) for d in curr[:2]))
        row = []
        for i in range(len(curr)-2):
            q, r = divmod(curr[i]*curr[i+2]-curr[i+1]**2, prev[i+2])
            if r:
                raise ArithmeticError("nonintegral condensation")
            row.append(q)
        prev, curr = curr, row
    print({p: len(hits) for p, hits in found.items()})
    if any(len(hits) != 256 for hits in found.values()):
        raise ArithmeticError("missing residue pair")


if __name__ == "__main__":
    check()
