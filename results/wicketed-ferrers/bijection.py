"""The four Ferrers factors are returned without their framing E and N.

Call forward(P, H, a, b) on a legal diagram, and inverse(X, Y, Z, W, D)
on any four binary words and any Dyck word. The alphabet is E, N.
"""

SWAP = str.maketrans("EN", "NE")


def dual(s):
    return s[::-1].translate(SWAP)


def cut(s, height):
    parts = s[1:].split("E", height + 2)
    return parts[-1], list(map(len, parts[:-1]))


def join(word, runs):
    return "E" + "".join("N" * n + "E" for n in runs) + word


def encode(pairs):
    return "E" + "".join(p + q.translate(SWAP) for p, q in pairs) + "N"


def decode(word):
    body = word[1:-1]
    return list(zip(body[::2], body[1::2].translate(SWAP)))


def first_return(word):
    depth = 0
    for i, c in enumerate(word):
        depth += 1 if c == "E" else -1
        if not depth:
            return word[1:i], word[i+1:]
    raise ValueError("expected a nonempty Dyck word")


def split_at_minimum(pairs):
    # Find all new record descents, then scan backwards for last ascents.
    def records(indices, down):
        depth = 0
        for i in indices:
            if pairs[i] == down:
                if not depth:
                    yield i
                    continue
                depth -= 1
            elif pairs[i] == down[::-1]:
                depth += 1

    left, right = [], []
    start, end = 0, len(pairs)
    for j in records(range(end), ("N", "E")):
        left.append(encode(pairs[start:j]))
        start = j + 1
    for j in records(reversed(range(end)), ("E", "N")):
        right.append(encode(pairs[j+1:end]))
        end = j
    d, c = first_return(encode(pairs[start:end]))
    return left, right[::-1], d, c


def arm(blocks, runs):
    result = [""] * runs[0]
    for word, n in zip(blocks, runs[1:]):
        result.append(word)
        result.extend([""] * n)
    return result


def forward(p, h, a, b):
    lo = a + b + 1
    hi = lo + len(h) - 2
    i = b - 1 - p[:lo].count("N")
    j = p[:hi].count("E") - a - 1 - h.count("E")
    x, u = cut(p[:lo], i)
    y, v = cut(dual(p[hi:]), j)
    left, right, d, c = split_at_minimum(list(zip(p[lo:hi], h[1:-1])))
    k = i - len(left) + 1  # one more than the minimum
    z = "NE".join("E" * m + "N" * n for m, n in zip(u[:k], v[:k]))
    w = "".join(f + "N" for f in arm(left, u[k:])) + c
    w += "".join("E" + g for g in arm(right, v[k:]))
    return x, y, z, w, d


def unmatched(w):
    opens, closes = [], []
    for i, c in enumerate(w):
        if c == "E":
            opens.append(i)
        elif opens:
            opens.pop()
        else:
            closes.append(i)
    return closes, opens


def disarm(blocks):
    decoded, runs = [], [0]
    for word in blocks:
        if word:
            decoded.append(decode(word))
            runs.append(0)
        else:
            runs[-1] += 1
    return decoded, runs


def inverse(x, y, z, w, d):
    pieces = z.split("NE")
    u = [s.count("E") for s in pieces]
    v = [s.count("N") for s in pieces]
    closes, opens = unmatched(w)
    ends = [-1] + closes + opens + [len(w)]
    blocks = [w[i+1:j] for i, j in zip(ends, ends[1:])]
    k = len(closes)
    left, ur = disarm(blocks[:k])
    right, vr = disarm(blocks[k+1:])
    pairs = []
    for f in left:
        pairs.extend(f)
        pairs.append(("N", "E"))
    pairs.extend(decode("E" + d + "N" + blocks[k]))
    for g in right:
        pairs.append(("E", "N"))
        pairs.extend(g)
    prefix = join(x, u + ur)
    suffix = dual(join(y, v + vr))
    i = len(pieces) - 1 + len(left)
    a = prefix.count("E") - i - 2
    b = prefix.count("N") + i + 1
    p = prefix + "".join(c for c, _ in pairs) + suffix
    h = "E" + "".join(c for _, c in pairs) + "N"
    return p, h, a, b
