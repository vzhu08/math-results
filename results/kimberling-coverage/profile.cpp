// Kimberling 13(1), CDF comparisons. GCC or Clang, C++17, assertions on.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Word = unsigned long long;

// A set of unused nonnegative integers. A set bit on a higher level
// means the corresponding 64-bit word on the preceding level is nonempty.
// The caller must ensure a solution exists in the requested direction.
class Unused {
    std::vector<std::vector<Word>> levels;

public:
    bool used(int a) const { return !(levels[0][a/64] >> (a%64) & 1); }
    explicit Unused(int limit) {
        for (int size = limit + 128; size > 1; size = (size + 63) / 64)
            levels.emplace_back((size + 63) / 64, ~0ULL);
    }

    int find(int a, int direction = 1, unsigned depth = 0) const {
        int i = a / 64, j = a % 64;
        const auto &level = levels.at(depth);
        Word mask = direction > 0 ? (~0ULL << j) : (~0ULL >> (63 - j));
        Word b = level.at(i) & mask;
        if (!b) {
            i = find(i + direction, direction, depth + 1);
            b = level.at(i);
        }
        assert(b);
        return i * 64 + (direction > 0 ? __builtin_ctzll(b) : 63 - __builtin_clzll(b));
    }

    void erase(int a) {
        assert(a > 0);
        for (auto &v : levels) {
            int i = a / 64, j = a % 64;
            assert(v.at(i) >> j & 1);
            v[i] &= ~(1ULL << j);
            if (v[i]) break;
            a = i;
        }
    }
};

// At a block boundary x has been visited but has not yet been a source.
struct Walk {
    int x=1, p=1, q=1, t=2, count=0, steps=0;
    long long up=0;
    Unused targets, rises, falls;
    explicit Walk(int limit):targets(6*limit),rises(6*limit),falls(6*limit) {
        targets.erase(1);
    }

    void advance(int n) {
        while (true) {
            int y=0;
            for (int j=q; j<=x-t; ) {
                int z=targets.find(x-j,-1);
                if (z==x-j) { y=z; break; }
                j=falls.find(x-z);
            }
            if (y) {
                falls.erase(x-y);
                q=falls.find(q);
            } else {
                if (count==n) return;
                for (int j=p; ; ) {
                    int z=targets.find(x+j);
                    if (z==x+j) { y=z; break; }
                    j=rises.find(z-x);
                }
                rises.erase(y-x);
                p=rises.find(p);
                up+=y-x;
                ++count;
            }
            ++steps;
            assert(y<=2*steps && y<=6*count);
            targets.erase(y);
            t=targets.find(t);
            x=y;
        }
    }

    bool source(int j) const { return j!=x && targets.used(j); }
};

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    char* end;
    long bits=std::strtol(argv[1], &end, 10);
    if (*end || bits<1 || bits>24) return 2;
    int limit=3<<bits;
    Walk a(limit), b(limit/2), c(limit/3);
    std::puts("n steps sum_rises nD2 nD3");
    for (int n=6; n<=limit; n*=2) {
        a.advance(n);
        b.advance(n/2);
        c.advance(n/3);
        int x=0,y=0,z=0,m=0,l=0;
        for (int j=1; j<=6*n; ++j) {
            x+=a.source(j);
            if (j%2==0) y+=b.source(j/2);
            if (j%3==0) z+=c.source(j/3);
            m=std::max(m,std::abs(x-2*y));
            l=std::max(l,std::abs(x-3*z));
        }
        assert(x==a.steps && y==b.steps && z==c.steps);
        std::printf("%d %d %lld %d %d\n",n,x,a.up,m,l);
        std::fflush(stdout);
    }
}
