"""Direct algorithm of RANK.md. Vertices are 0..n-1."""


def parameters(n):
    h = max(1, n.bit_length()-1)
    a = max(1, (h-1).bit_length())
    b = max(1, (a-1).bit_length())
    cap = max(128, h//16)
    return n//(8*h), cap, (10*a+b-1)//b


def reserve(n, a, b, m):
    """Owner of the unordered pair, or -1 if not reserved."""
    period = n if n % 2 else n+1
    center = (a+b)*((period+1)//2) % period
    delta = (a-center) % period
    if center < n and min(delta, period-delta) <= m:
        return center
    return -1


def trimmed(X, m, cutoff):
    n = len(X)
    labels = list(range(n))
    parts = [[i] for i in range(n)]
    marked = bytearray(n)
    tree = [[] for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if not X[i][j]:
                continue
            v = reserve(n, i, j, m)
            if v >= 0:
                marked[v] = 1
                continue
            a, b = labels[i], labels[j]
            if a == b:
                continue
            tree[i].append(j)
            tree[j].append(i)
            if len(parts[a]) < len(parts[b]):
                a, b = b, a
            for x in parts[b]:
                labels[x] = a
            parts[a].extend(parts[b])
            parts[b] = []
    keep = [not marked[i] and len(t) <= cutoff for i, t in enumerate(tree)]
    return [[j for j in t if keep[j]] if keep[i] else [] for i, t in enumerate(tree)]


def split_forest(tree, cap, cutoff):
    """Yield (rooted parenthesis code, vertex preorder) for every piece."""
    threshold = 1+(cap-1)//cutoff
    n = len(tree)
    parent = [-1]*n
    pieces = [None]*n
    for root in range(n):
        if parent[root] != -1:
            continue
        parent[root] = root
        order = [root]
        for i in order:
            for j in tree[i]:
                if parent[j] == -1:
                    parent[j] = i
                    order.append(j)
        for i in reversed(order):
            kids = [pieces[j] for j in tree[i]
                    if parent[j] == i and pieces[j] is not None]
            kids.sort(key=lambda pair: pair[0])
            code = '('+''.join(w for w, _ in kids)+')'
            vertices = [i]
            for _, child in kids:
                vertices.extend(child)
            assert len(vertices) <= cap
            if i == root or len(vertices) >= threshold:
                yield code, vertices
            else:
                pieces[i] = (code, vertices)


def profile(X, params=None):
    m, cap, cutoff = parameters(len(X)) if params is None else params
    return sorted(split_forest(trimmed(X, m, cutoff), cap, cutoff),
                  key=lambda pair: pair[0])


def forest_match(X, Y, params=None):
    """Return a permutation and the number of edges certified by paired pieces."""
    n = len(X)
    assert len(Y) == n
    A, B = profile(X, params), profile(Y, params)
    i = j = certified = 0
    order = [-1]*n
    used = bytearray(n)
    while i < len(A) and j < len(B):
        a, left = A[i]
        b, right = B[j]
        if a < b:
            i += 1
        elif b < a:
            j += 1
        else:
            for u, v in zip(left, right):
                order[u] = v
                used[v] = 1
            certified += len(left)-1
            i += 1
            j += 1
    free = (i for i in range(n) if not used[i])
    return [a if a >= 0 else next(free) for a in order], certified
