// Enumerate 13 disjoint L trominoes with a blocker in each cardinal direction.
// Coordinates increase rightwards and upwards. Tile 28*y + 4*x + q has a
// 2 by 2 box based at (x,y), missing local cell (q%2,q/2).
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::uint64_t;
struct Band {
    int mask = 0, count = 0, tiles[5]{};
};
std::vector<Band> candidates[65536];

// Generate all disjoint subsets in one 2-row band. Index a subset by
// each compatible pair (already occupied cells, required cells) in row 0.
void build(Band b, int start) {
    int available = b.mask & 255;
    for (int old = 0; old < 256; ++old) {
        if (old & available) continue;
        for (int m = available; ; m = (m - 1) & available) {
            candidates[256 * old + m].push_back(b);
            if (!m) break;
        }
    }
    for (int i = start; i < 28; ++i) {
        int piece = (0x303 ^ (1 << (i % 2 + 8 * (i / 2 % 2)))) << (i / 4);
        if (piece & b.mask) continue;
        Band next = b;
        if (next.count >= 5) throw std::logic_error("band exceeds area");
        next.tiles[next.count++] = i;
        next.mask |= piece;
        build(next, i + 1);
    }
}

Word target[196][4];
void blockers() {
    for (int i = 0; i < 196; ++i) {
        Word cells = 0;
        for (int q = 0; q < 4; ++q) {
            int x = i / 4 % 7 + q % 2, y = i / 28 + q / 2;
            if (q != i % 4) cells |= Word(1) << (x + 8 * y);
        }
        for (int d = 0; d < 4; ++d) {
            Word shift = 0;
            bool wall = false;
            for (Word r = cells; r; r &= r - 1) {
                int a = std::countr_zero(r);
                int x = a % 8 + (d == 0) - (d == 1);
                int y = a / 8 + (d == 2) - (d == 3);
                if (x < 0 || x >= 8 || y < 0 || y >= 8) wall = true;
                else shift |= Word(1) << (x + 8 * y);
            }
            // Zero encodes a wall. Otherwise at least one target must fill.
            target[i][d] = wall ? 0 : shift & ~cells;
        }
    }
}

struct State {
    int count, previous, occupied, required;
    std::vector<int> pairs;
    auto operator<=>(const State&) const = default;
    void require(int cells) {
        if (std::has_single_bit(unsigned(cells))) required |= cells;
        else pairs.push_back(cells);
    }
    void simplify() {
        std::sort(pairs.begin(), pairs.end());
        std::erase_if(pairs, [&](int p) { return required & p; });
        pairs.erase(std::unique(pairs.begin(), pairs.end()), pairs.end());
    }
};

bool extend(int y, const State& a, const Band& p, State& b) {
    int filled = p.mask | a.occupied;
    // Required cells in row y were checked by the index into candidates.
    b = {a.count + p.count, filled & 255, filled >> 8,
         (a.required & ~filled) >> 8, {}};
    for (int cells : a.pairs) {
        if (cells & filled) continue;
        if (!(cells >> 8)) return false;
        b.require(cells >> 8);
    }
    Word window = Word(filled) << (8 * y);
    if (y) window |= Word(a.previous) << (8 * y - 8);
    for (int j = 0; j < p.count; ++j) {
        for (Word cells : target[28 * y + p.tiles[j]]) {
            if (!cells || (window & cells)) continue;
            int future = int(cells >> (8 * y + 8));
            if (!future) return false;
            b.require(future);
        }
    }
    b.simplify();
    return true;
}

std::map<State, Word> memo[7];
int prefix[13];

// A count pass caches suffix sizes. The output pass descends into
// nonempty suffixes only, once per actual prefix, including merged states.
Word visit(int y, const State& a, bool emit) {
    if (y == 7) {
        if (a.count != 13 || a.required || !a.pairs.empty()) return 0;
        if (emit) {
            for (int i = 0; i < 13; ++i)
                std::cout << prefix[i] << (i == 12 ? '\n' : ' ');
        }
        return 1;
    }
    auto [it, fresh] = memo[y].emplace(a, 0);
    if (!fresh && (!emit || !it->second)) return it->second;
    Word total = 0;
    for (const Band& p : candidates[256 * a.occupied + (a.required & 255)]) {
        int n = a.count + p.count;
        if (n > 13 || n + (6 - y) * 5 < 13) continue;
        State b;
        if (!extend(y, a, p, b)) continue;
        if (emit) for (int j = 0; j < p.count; ++j)
            prefix[a.count + j] = 28 * y + p.tiles[j];
        total += visit(y + 1, b, emit);
    }
    if (emit && (fresh || it->second != total))
        throw std::logic_error("count and output disagree");
    return it->second = total;
}
}

int main() {
    std::ios::sync_with_stdio(false);
    build({}, 0);
    blockers();
    Word count = visit(0, {}, false);
    std::cerr << "bands " << candidates[0].size() << ", sets " << count << '\n';
    for (auto& level : memo) std::cerr << level.size() << " ";
    std::cerr << '\n';
    if (count != visit(0, {}, true)) return 1;
    return !std::cout.flush();
}
