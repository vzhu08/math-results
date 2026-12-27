// Read the sorted placements from enumerate.cpp. Emit one colored witness
// per empty-cell partition. Progress and exact counts go to stderr.
#include "cone.hpp"
#include <bit>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <utility>

namespace {
using Set = std::array<int, 13>;
using Profile = std::vector<int>;
using Witness = std::pair<Set, Set>;
constexpr int wall = 13, empty = -1;
constexpr int dx[]{1, 0, -1, 0}, dy[]{0, 1, 0, -1};

Set transform(Set p, int g) {
    for (int& t : p) {
        int x = t / 4 % 7, y = t / 28, a = t % 2, b = t / 2 % 2;
        if (g & 1) { x = 6 - x; a ^= 1; }
        if (g & 2) { y = 6 - y; b ^= 1; }
        if (g & 4) { std::swap(x, y); std::swap(a, b); }
        t = 28 * y + 4 * x + 2 * b + a;
    }
    std::sort(p.begin(), p.end());
    return p;
}

struct Tray {
    int cell[10][10]{}, center[13][2]{};
    unsigned adj[13]{};
    Set paint{};
    int used[3]{};
    std::vector<rigid::Constraint> matrix;

    explicit Tray(const Set& p) {
        for (int a = 0; a <= 9; ++a)
            for (int b = 0; b <= 9; ++b)
                cell[a][b] = (!a || a == 9 || !b || b == 9) ? wall : empty;
        for (int i = 0; i < 13; ++i) {
            int x = center[i][0] = p[i] / 4 % 7 + 1;
            int y = center[i][1] = p[i] / 28 + 1;
            for (int q = 0; q < 4; ++q) if (q != p[i] % 4) {
                int& c = cell[x + q % 2][y + q / 2];
                if (c != empty) throw std::logic_error("overlap");
                c = i;
            }
        }
        // Cell (a,b) is [a-1,a] by [b-1,b]. Contacts between pieces
        // are taken once, facing right or up. Walls have zero velocity.
        unsigned seen[13]{};
        for (int a = 1; a <= 8; ++a) for (int b = 1; b <= 8; ++b) {
            int i = cell[a][b];
            if (i == empty) continue;
            for (int d = 0; d < 4; ++d) {
                int j = cell[a + dx[d]][b + dy[d]];
                if (j == i || j == empty) continue;
                seen[i] |= 1u << d;
                if (j != wall) {
                    adj[i] |= 1u << j;
                    if (d >= 2) continue;
                }
                for (int t = 0; t <= 1; ++t) {
                    rigid::Constraint row{};
                    auto part = [&](int r, int sign) {
                        int x = a - t - center[r][0], y = b - t - center[r][1];
                        row[3*r] = sign * dx[d];
                        row[3*r + 1] = sign * dy[d];
                        row[3*r + 2] = sign * (dy[d]*x - dx[d]*y);
                    };
                    part(i, 1);
                    if (j != wall) part(j, -1);
                    matrix.push_back(row);
                }
            }
        }
        for (unsigned s : seen) if (s != 15) throw std::logic_error("unblocked");
    }

    bool color(unsigned left, int bound, int colors = 0) {
        if (!left) return true;
        int select = -1, score = -1;
        unsigned allowed = 0;
        for (unsigned q = left; q; q &= q - 1) {
            int j = std::countr_zero(q);
            unsigned mask = 7;
            for (unsigned h = adj[j] & ~left; h; h &= h - 1)
                mask &= ~(1u << paint[std::countr_zero(h)]);
            if (!mask) return false;
            int weight = 20 * (3 - std::popcount(mask)) + std::popcount(adj[j]);
            if (weight > score) { select = j; score = weight; allowed = mask; }
        }
        for (int c = 0; c <= std::min(colors, 2); ++c) {
            if (!(allowed & (1u << c)) || used[c] >= bound) continue;
            ++used[c];
            paint[select] = c;
            if (color(left ^ (1u << select), bound, std::max(colors, c+1))) return true;
            --used[c];
        }
        return false;
    }

    int flood(int x, int y) {
        if (cell[x][y] != empty) return 0;
        cell[x][y] = 14;
        int count = 1;
        for (int d = 0; d < 4; ++d) count += flood(x + dx[d], y + dy[d]);
        return count;
    }

    Profile profile() {
        Profile sizes;
        for (int i = 1; i <= 8; ++i) for (int j = 1; j <= 8; ++j)
            if (cell[i][j] == empty) sizes.push_back(flood(i, j));
        std::sort(sizes.begin(), sizes.end());
        if (std::accumulate(sizes.begin(), sizes.end(), 0) != 25)
            throw std::logic_error("wrong free area");
        return sizes;
    }
};
}

int main() {
    std::ios::sync_with_stdio(false);
    std::set<Set> sets;
    Set p{};
    while (std::cin >> p[0]) {
        for (int i = 1; i < 13; ++i)
            if (!(std::cin >> p[i])) throw std::logic_error("partial record");
        if (!std::is_sorted(p.begin(), p.end()) || p.front() < 0 || p.back() >= 196)
            throw std::logic_error("invalid tile index");
        if (!sets.insert(p).second) throw std::logic_error("duplicate placement");
    }
    if (!std::cin.eof()) throw std::logic_error("invalid input");
    std::cerr << "blocked sets " << sets.size() << '\n';
    rigid::Stats stats;
    int orbits[2][9]{}, raw[2]{}, extra = 0;
    std::map<Profile, Witness> gallery;
    while (!sets.empty()) {
        p = *sets.begin();
        std::set<Set> orbit;
        for (int g = 0; g < 8; ++g) orbit.insert(transform(p,g));
        for (const auto& q : orbit)
            if (sets.erase(q) != 1) throw std::logic_error("missing orbit member");
        Tray tray(p);
        rigid::certify(tray.matrix, stats);
        bool valid = tray.color(8191, 7);
        ++orbits[valid][orbit.size()];
        raw[valid] += int(orbit.size());
        if (valid) {
            // Seven of one color cannot cover all thirteen pieces.
            // If only two colors were needed, use the third on one tile.
            if (!tray.used[2]) tray.paint[0] = 2;
            gallery.try_emplace(tray.profile(), p, tray.paint);
        } else if (tray.color(8191, 13)) ++extra;
    }
    for (int c : {0, 1}) {
        std::cerr << "colorable " << c << ", sets " << raw[c] << ", orbits by size";
        for (int i : {1, 2, 4, 8}) std::cerr << ' ' << i << '=' << orbits[c][i];
        std::cerr << '\n';
    }
    std::cerr << "extra orbits without stock limit " << extra << '\n'
              << "profiles " << gallery.size() << '\n'
              << "largest coefficient " << stats.largest << ", most pivots "
              << stats.most << ", total pivots " << stats.total << '\n';
    for (const auto& [parts, w] : gallery) {
        for (int i = 0; i < 13; ++i) std::cout << w.first[i] << ' ';
        for (int c : w.second) std::cout << c;
        for (int size : parts) std::cout << ' ' << size;
        std::cout << '\n';
    }
    return !std::cout.flush();
}
