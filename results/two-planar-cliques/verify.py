"""Check the two K7 rotations used in the separator lemma, Python 3.7+.

The classification count is external. This checker reconstructs only the
two explicit drawings, their local crossing budgets and the separating arcs.
"""
from collections import Counter
from itertools import combinations

LABELS = "0123456ABCDEFGHI"
V = LABELS[:7]
ROTATIONS = (
    "3AC4D5 2BA3EG 1GH64B 05FE1A 0CB26D 0D6IF3 2HI5D4 "
    "031C 124C 0AB4 0465 13FG 35IE 1EH2 2GI6 56HF",
    "3AC4ED 2BA3FG 1GH64B 0D5F1A 0CB26E 3DI6HF 2H5IE4 "
    "031C 124C 0AB4 0I53 046I 135G 1FH2 2G56 5DE6",
)


def require(test):
    if not test:
        raise ValueError("invalid rotation or certificate")


def check(words):
    require(len(words.split()) == len(LABELS))
    rot = dict(zip(LABELS, words.split()))
    darts = set()
    for v, nbr in rot.items():
        require(len(nbr) == len(set(nbr)) == (6 if v in V else 4))
        require(v not in nbr and set(nbr) <= set(LABELS))
        for w in nbr:
            require(v in rot[w])
            darts.add((v, w))

    def turn(u, v, step):
        cycle = rot[v]
        return v, cycle[(cycle.index(u) + step) % len(cycle)]

    remaining = darts.copy()
    faces = 0
    while remaining:
        first = d = min(remaining)
        while True:
            remaining.remove(d)
            d = turn(*d, 1)
            if d == first:
                break
        faces += 1
    require(len(darts) == 78 and faces == 25)
    require(len(rot) - len(darts) // 2 + faces == 2)

    paths = {}
    meetings = {v: [] for v in LABELS[7:]}
    used = set()
    for v in V:
        for w in rot[v]:
            line = v + w
            while line[-1] not in V:
                _, x = turn(*line[-2:], 2)
                require(x not in line)
                line += x
            require(2 <= len(line) <= 4 and line[0] != line[-1])
            if line[0] > line[-1]:
                continue
            ends = line[0] + line[-1]
            require(ends not in paths)
            paths[ends] = line
            for e in zip(line, line[1:]):
                require(e not in used)
                used.update((e, e[::-1]))
            for x in line[1:-1]:
                meetings[x].append(ends)

    require(set(paths) == {"".join(p) for p in combinations(V, 2)})
    require(used == darts)  # all segments belong to this connected subdivision
    pairs = set()
    for pair in meetings.values():
        require(len(pair) == 2 and len(set("".join(pair))) == 4)
        pairs.add(tuple(sorted(pair)))
    require(len(pairs) == len(meetings))

    require(paths["02"] == "0CB2" and paths["34"] == "3AC4")
    require(paths["01"] == "0A1" and len(paths["23"]) == 4)
    cycle = "2BCA" + paths["23"][::-1]
    require(cycle[0] == cycle[-1] and len(set(cycle[:-1])) == len(cycle) - 1)
    require(set(cycle) & set(paths["01"]) == {"A"})
    # Through A the two paths follow different pairs of opposite rays.
    require(set(meetings["A"]) == {"01", "34"})
    counts = Counter(len(p) - 2 for p in paths.values())
    return faces, counts[2], cycle


if __name__ == "__main__":
    outputs = [check(words) for words in ROTATIONS]
    require(outputs == [(25, 7, "2BCA3EG2"), (25, 6, "2BCA3FG2")])
    for faces, saturated, cycle in outputs:
        print(f"{faces} faces, {saturated} twice-crossed edges, curve {cycle}")
