// Ascending-width proof of the upper bounds for OEIS A350417.
// Compile as C++17. No input, memoization, reflection cut or time limit.
#include <algorithm>
#include <cstdint>
#include <iostream>

constexpr int heights[] = {
    0,1,2,4,5,7,8,12,12,16,15,20,24,26,25,30,29,35,33,40,
    40,47,46,61,51,73,56,63,61,71,71,82,82,90,83,96,95,108,
    99,108,111,127,102,146,144,130,150,150,161,144,160,175,173,
    186,162,183,179,200,182,202,197,226
};
static_assert(sizeof heights / sizeof *heights == 62);

struct Profile {
    struct Run { int span, top; };
    Run runs[61];
    int count = 0;
    void append(int span, int top) {
        if (span == 0) return;
        if (count > 0 && runs[count-1].top == top)
            runs[count-1].span += span;
        else
            runs[count++] = {span, top};
    }
};

struct Search {
    int n, target;
    bool taken[62] = {};
    std::uint64_t nodes = 0;

    bool possible(const Profile& p) {
        ++nodes;
        int choice = -1;
        for (int i = 0; i < p.count; ++i) {
            auto [w, y] = p.runs[i];
            int wall = target;
            if (i > 0) wall = std::min(wall, p.runs[i-1].top);
            if (i+1 < p.count) wall = std::min(wall, p.runs[i+1].top);
            if (wall <= y) continue;
            // The first wall-y rows must fit into this width alone.
            if (w < n && wall-y + (taken[w] ? w : 0) > heights[w])
                return false;
            if (choice < 0 || w <= p.runs[choice].span) choice = i;
        }
        if (choice < 0) return true;
        auto [w, y] = p.runs[choice];
        for (int s = 1; s <= w; ++s) {
            if (taken[s]) continue;
            Profile next;
            for (int j = 0; j < p.count; ++j) {
                auto r = p.runs[j];
                if (j == choice) {
                    next.append(w-s, y);
                    next.append(s, y+s);
                } else {
                    next.append(r.span, r.top);
                }
            }
            taken[s] = true;
            bool ok = possible(next);
            taken[s] = false;
            if (ok) return true;
        }
        return false;
    }
};

int main() {
    std::uint64_t total = 0;
    for (int n = 1; n <= 61; ++n) {
        Profile start;
        start.append(n, n);
        Search search{n, heights[n]+1};
        search.taken[n] = true;
        if (search.possible(start)) {
            std::cerr << "Bound failed at " << n << '\n';
            return 1;
        }
        std::cout << n << ' ' << heights[n] << ' ' << search.nodes << '\n';
        total += search.nodes;
    }
    std::cout << "All 61 upper bounds passed in " << total << " calls.\n";
}
