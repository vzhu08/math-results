// Kimberling 13, OEIS A131388. Positive targets, one-based steps.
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

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    char *end;
    long bound = std::strtol(argv[1], &end, 10);
    if (*end || bound < 2 || bound > 250000000) return 2;
    int n = int(bound);
    Unused targets(2*n), rises(2*n), falls(2*n);
    int x = 1, p = 1, q = 1, t = 2;
    int balance = 0, run = 0, first = 0;
    std::uint64_t digest = 0;
    targets.erase(1);
    for (int i = 2; i <= n; ++i) {
        int y = 0;
        // Intersect sorted streams by skipping to the next available
        // target, then the next unused step reaching at least that far.
        for (int j = q; j <= x - t; ) {
            int z = targets.find(x - j, -1);
            if (z == x - j) { y = z; break; }
            j = falls.find(x - z);
        }
        if (y) {
            falls.erase(x - y);
            q = falls.find(q);
            --balance;
            run = run > 0 ? -1 : run - 1;
        } else {
            for (int j = p; ; ) {
                int z = targets.find(x + j);
                if (z == x + j) { y = z; break; }
                j = rises.find(z - x);
            }
            rises.erase(y - x);
            p = rises.find(p);
            ++balance;
            run = run < 0 ? 1 : run + 1;
        }
        assert(y <= 2*i-2);
        targets.erase(y);
        t = targets.find(t);
        digest = 1000003 * digest + y;
        if (i >= 110 && !first && (balance < 2 || balance > 4)) first = i;
        if (i == n || i == first || i == 5000 || std::abs(run) >= 3)
            std::printf("%d x=%d y=%d balance=%d run=%d t=%d p=%d q=%d hash=%llu\n",
                        i, x, y, balance, run, t, p, q, Word(digest));
        if (std::abs(run) >= 3) return 1;
        x = y;
    }
}
