// Monotone binary trees. Build both versions and check every assigned set.
// Compile with assertions enabled, e.g. g++ -std=c++17 -O3 check.cpp -o check
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Enable assertions for the certificate check"
#endif
using std::size_t;
using U = std::uint32_t;
using Row = std::vector<U>;
using Tree = std::vector<Row>;

long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long x = 1;
    for (int i = 1; i <= k; ++i) x = x*(n+1-i)/i;
    return x;
}

// Choose one added bit on each edge out of the root. Every leaf
// hits that pair, even if the two required bits happen to coincide.
int lower(int d, bool weak) {
    for (int n = d; n <= 2*d; ++n) {
        long long capacity = 0;
        for (int i = d; i <= (weak ? n : d); ++i)
            capacity += binom(n,i)-binom(n-2,i);
        if (capacity >= (1LL << d)) return n;
    }
    return 0;
}

U low(U x) { return x & (0u-x); }

// For the greedy heuristic, score sharing supersets one or two ranks up.
template<class F> void above(U x, U all, bool two, F f) {
    for (U a = all^x; a; a -= low(a)) {
        U y = x+low(a);
        if (!two) f(y);
        else for (U b = a-low(a); b; b -= low(b)) f(y+low(b));
    }
}

// Match two slots per parent to distinct supersets by augmenting paths.
// When permitted, include all larger supersets, generated only as needed.
Row match(const Row& P, U all, const Tree& bits, bool weak) {
    int m = int(P.size());
    Row Q(2*m);
    std::unordered_map<U,int> owner;
    owner.reserve(3*m);
    std::vector<int> seen(2*m,-1), prev(2*m), queue;
    for (int start = 0; start < 2*m; ++start) {
        queue.clear();
        queue.push_back(start);
        seen[start] = start;
        prev[start] = -1;
        U target = 0;
        int a = -1;
        auto try_set = [&](U y) {
            auto it = owner.find(y);
            if (it == owner.end()) {
                target = y;
                return true;
            }
            int u = it->second;
            if (seen[u] != start) {
                seen[u] = start;
                prev[u] = a;
                queue.push_back(u);
            }
            return false;
        };
        for (size_t k = 0; !target && k < queue.size(); ++k) {
            a = queue[k];
            U p = P[a%m];
            for (U b : bits[a%m]) if (try_set(p+b)) break;
            if (weak && !target) {
                U free = all^p;
                for (U s = free; s; s = (s-1)&free)
                    if (s != low(s) && try_set(p+s)) break;
            }
        }
        if (!target) return {};
        while (a != -1) {
            owner[target] = a;
            std::swap(target,Q[a]);
            a = prev[a];
        }
    }
    return Q;
}

Row extend(const Row& P, U all, bool two, bool weak, U seed) {
    int m = int(P.size());
    U spare = all;
    for (U p : P) spare &= ~p;
    Row Q;
    for (int a = 0; a < 2*m && spare; ++a) {
        Q.push_back(P[a%m]+low(spare));
        spare -= low(spare);
    }
    if (int(Q.size()) == 2*m) return Q;
    Q.clear();
    Tree bits(m);
    for (int i = 0; i < m; ++i) {
        for (U b = all^P[i]; b; b -= low(b)) bits[i].push_back(low(b));
        for (size_t j = bits[i].size(); j > 1; --j) {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
            std::swap(bits[i][j-1],bits[i][seed%j]);
        }
    }
    if (!weak) {
        std::unordered_map<U,int> load;
        std::unordered_set<U> taken;
        for (int a = 0; a < 2*m; ++a) {
            U best = 0;
            int min_score = 0;
            for (U b : bits[a%m]) {
                U x = P[a%m]+b;
                if (taken.count(x)) continue;
                int score = 0;
                above(x,all,two,[&](U y) {
                    auto it = load.find(y);
                    if (it != load.end()) score += it->second;
                });
                if (!best || score < min_score) {
                    best = x;
                    min_score = score;
                    if (!score) break;
                }
            }
            if (!best) break;
            Q.push_back(best);
            taken.insert(best);
            above(best,all,two,[&](U y) { ++load[y]; });
        }
        if (int(Q.size()) == 2*m) return Q;
    }
    return match(P,all,bits,weak);
}

Tree build(int d, int n, bool weak) {
    assert(n > 0 && n < 32);
    Tree A{{0}};
    for (int i = 1; i <= d; ++i) {
        bool two = n >= 22 && n <= 24 && i < d-1;
        A.push_back(extend(A.back(),(1u<<n)-1,two,weak && i==d,31*i+1));
        if (A.back().empty()) return {};
    }
    return A;
}

void verify(const Tree& A, int d, int n, bool weak) {
    assert(int(A.size()) == d+1 && A[0] == Row{0});
    std::unordered_set<U> used;
    for (int i = 0; i <= d; ++i) {
        assert(A[i].size() == (1u<<i));
        for (size_t j = 0; j < A[i].size(); ++j) {
            U x = A[i][j];
            assert(x < (1u<<n) && used.insert(x).second);
            if (!i) continue;
            U p = A[i-1][j%A[i-1].size()];
            assert((x&p) == p && x != p);
            if (!weak || i < d) assert(low(x-p) == x-p);
        }
    }
    assert(used.size() == (1u<<(d+1))-1);
}

int main() {
    std::cout << "depth weak one-bit" << std::endl;
    for (int d = 1; d <= 20; ++d) {
        int n = lower(d,true), a = lower(d,false);
        auto tree = build(d,a,false);
        assert(n > 0 && n <= a);
        verify(tree,d,a,false);
        if (n < a) verify(build(d,n,true),d,n,true);
        std::cout << d << ' ' << n << ' ' << a << std::endl;
    }
}
