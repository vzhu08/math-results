// Exact certificate for a homogeneous system Cx <= 0 with 39 columns.
// A successful run proves that the only possible x is zero.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace rigid {
using Integer = std::int64_t;
constexpr int n = 39;
using Constraint = std::array<int, n>;
struct Stats {
    Integer largest = 1;
    int most = 0;
    long long total = 0;
};

// Each dictionary row means d * basic + a * nonbasic = 0.
// The objective row has basic variable -sum(slacks).
struct Row {
    Integer d = 1;
    std::array<Integer, n> a{};
    int basic = -1;

    void substitute(int col, const Row& pivot, Stats& stats) {
        Integer c = a[col];
        if (!c) return;
        a[col] = 0;
        d *= pivot.d;
        Integer g = d;
        for (int j = 0; j < n; ++j) {
            a[j] = pivot.d * a[j] - c * pivot.a[j];
            if (g > 1 && a[j]) g = std::gcd(g, a[j]);
        }
        d /= g;
        stats.largest = std::max(stats.largest, d);
        for (auto& t : a) {
            t /= g;
            stats.largest = std::max(stats.largest, std::abs(t));
        }
        // The next difference of products has magnitude at most 2*10^18.
        if (stats.largest > 1'000'000'000)
            throw std::overflow_error("dictionary coefficient exceeds bound");
    }
};

inline void certify(const std::vector<Constraint>& matrix, Stats& stats) {
    int m = int(matrix.size());
    if (m > 208) throw std::logic_error("too many contacts");
    std::vector<Row> rows(m);
    Row objective;
    std::array<int, n> free;
    std::iota(free.begin(), free.end(), 0);
    for (int i = 0; i < m; ++i) {
        rows[i].basic = n + i;
        for (int j = 0; j < n; ++j) {
            if (matrix[i][j] < -1 || matrix[i][j] > 1)
                throw std::logic_error("invalid endpoint coefficient");
            rows[i].a[j] = matrix[i][j];
            objective.a[j] -= matrix[i][j];
        }
    }
    auto pivot = [&](int p, int col) {
        Row& r = rows[p];
        std::swap(free[col], r.basic);
        std::swap(r.d, r.a[col]);
        if (r.d < 0) {
            r.d = -r.d;
            for (auto& t : r.a) t = -t;
        }
        if (!r.d) throw std::logic_error("zero pivot");
        for (int i = 0; i < m; ++i)
            if (i != p) rows[i].substitute(col, r, stats);
        objective.substitute(col, r, stats);
    };
    // Exchange each unrestricted variable for a distinct slack.
    for (int j = 0; j < n; ++j) {
        int p = j;
        while (p < m && !rows[p].a[j]) ++p;
        if (p == m) throw std::logic_error("insufficient column rank");
        std::swap(rows[p], rows[j]);
        pivot(j, j);
    }
    // The first n rows determine the velocities. All other variables
    // are slacks. Use the least index for both choices on a tie.
    for (int k = 0; k <= 2000; ++k) {
        int col = -1;
        for (int j = 0; j < n; ++j)
            if (objective.a[j] > 0 && (col < 0 || free[j] < free[col])) col = j;
        if (col < 0) {
            stats.most = std::max(stats.most, k);
            stats.total += k;
            return;
        }
        int p = -1;
        for (int i = n; i < m; ++i)
            if (rows[i].a[col] > 0 && (p < 0 || rows[i].basic < rows[p].basic)) p = i;
        if (p < 0) throw std::logic_error("nonzero velocity possible");
        pivot(p, col);
    }
    throw std::logic_error("pivot cap exceeded");
}
}
