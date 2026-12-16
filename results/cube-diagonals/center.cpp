// Exact search for semimagic cube arrays with opposite roots summing to 2M.
// Compile as C++17. No floating point or probabilistic tests.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I = int64_t;
using Row = array<int, 6>;

struct Triple {
    I key;
    int a, b, c, next;
};

struct Line {
    int norm;
    Row entries;
    bool operator<(const Line& other) const { return norm < other.norm; }
};

bool compatible(const Row& a, const Row& b) {
    int same = 0, opposite = 0;
    for (int x : a) for (int y : b) {
        same += (x == y);
        opposite += (x == -y);
    }
    return same == 1 && opposite == 1;
}

struct Counts {
    I centers = 0, lines = 0, groups = 0, edges = 0, survivors = 0;
    void show() const {
        cout << centers << " centers, " << lines << " lines, " << groups
             << " groups of size at least six, " << edges
             << " edges in those groups, " << survivors << " surviving lines\n";
    }
};

// Peel in a group of lines with the same squared norm.
void peel(const vector<Line>& lines, int start, int stop, Counts& totals) {
    int n = stop - start;
    if (n < 6) return;
    ++totals.groups;
    vector<vector<int>> edges(n);
    for (int i = 0; i < n; ++i) for (int j = 0; j < i; ++j) {
        if (!compatible(lines[start+i].entries, lines[start+j].entries)) continue;
        edges[i].push_back(j);
        edges[j].push_back(i);
        ++totals.edges;
    }
    vector<int> active(n, 1);
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < n; ++i) if (active[i]) {
            int degree = 0;
            for (int j : edges[i]) degree += active[j];
            if (degree < 3) {
                active[i] = 0;
                changed = true;
            }
        }
    }
    totals.survivors += accumulate(active.begin(), active.end(), 0);
}

// The table has a chain at each address. A match always checks the full key.
void center(int bound, I p, I q, Counts& totals) {
    ++totals.centers;
    vector<I> f(bound+1);
    for (I t = 1; t <= bound; ++t) f[t] = t*(3*p*p+q*q*t*t);
    int size = 1;
    int count = bound*(bound-1)*(bound-2)/6;
    while (size < count*2) size *= 2;
    vector<int> head(size, -1);
    vector<Triple> triples;
    triples.reserve(count);
    vector<Line> lines;
    auto bucket = [&](I key) {
        return int((uint64_t(key)*UINT64_C(11400714819323198485) >> 31) & (size-1));
    };

    auto query = [&](int x, int y, int z, I key, int smallest) {
        for (int j = head[bucket(key)]; j >= 0; j = triples[j].next) {
            const Triple& t = triples[j];
            if (t.key != key || t.a <= smallest) continue;
            bool clash = false;
            for (int h : {abs(x), abs(y), abs(z)}) {
                if (h == t.a || h == t.b || h == t.c) clash = true;
            }
            if (clash) continue;
            Row row{t.a, t.b, t.c, -x, -y, -z};
            int norm = 0;
            for (int h : row) norm += h*h;
            lines.push_back({norm, row});
        }
    };

    // Insert after querying, so a 3 versus 3 partition is counted once.
    for (int c = 3; c <= bound; ++c) for (int b = 2; b < c; ++b)
        for (int a = 1; a < b; ++a) {
            I key = f[a]+f[b]+f[c];
            query(a, b, c, key, 0);
            int i = bucket(key);
            triples.push_back({key, a, b, c, head[i]});
            head[i] = int(triples.size()) - 1;
        }
    // Three largest positive entries on the left. All negative right-side
    // entries have smaller magnitude than the smallest entry on the left.
    for (int c = 3; c <= bound; ++c) for (int b = 2; b < c; ++b)
        for (int a = 1; a < b; ++a) {
            I A = f[a], B = f[b], C = f[c];
            query(-a, b, c, C+B-A, a);
            query(a, -b, c, C+A-B, b);
            if (A+B > C) query(a, b, -c, A+B-C, c);
            if (C > A+B) query(-a, -b, c, C-A-B, b);
        }
    if (lines.size() > 1000000000U) abort();
    totals.lines += lines.size();
    sort(lines.begin(), lines.end());
    for (int i = 0, j; i < int(lines.size()); i = j) {
        for (j = i+1; j < int(lines.size()) && lines[i].norm == lines[j].norm; ++j) {}
        peel(lines, i, j, totals);
    }
}

int main(int argc, char** argv) {
    int H = argc == 2 ? atoi(argv[1]) : 200;
    if (H < 18 || H > 200) return 2;
    Counts free, finite;
    center(H, I(H)*H, 1, free);
    cout << "Universal lines at H=" << H << ": ";
    free.show();
    for (I q = 1; 5*q*q <= 6*H; ++q) {
        for (I p = 18*q+1; 2*p*p <= 3*I(H)*H*H; ++p) {
            if (gcd(p, q) != 1) continue;
            I b = min<I>(H, (p-1)/q);
            I r = 6*q*q/gcd(3*p*p+q*q, 6*q*q);
            if ((12*p*p+3*b*b*q*q)*r > 6*b*b*b*q*q) continue;
            center(int(b), p, q, finite);
        }
    }
    cout << "Finite list at H=" << H << ": ";
    finite.show();
    return free.survivors || finite.survivors;
}
