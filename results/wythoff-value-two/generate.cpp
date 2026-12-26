// Generate a candidate table. Verify it separately with verify.py.
// The finite proof uses the output table, not any prediction assumption.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using namespace std;
using Letter = array<int, 3>;  // auxiliary state, lower and difference errors
using Word = array<Letter, 94>;
constexpr Letter blank{-1, 0, 0};
constexpr int none = -10000;
constexpr int seed[][4] = {
    {0,1,0,1}, {0,-1,2,165}, {0,1,3,4}, {-1,1,5,6}, {-2,-2,7,165},
    {1,0,8,9}, {0,0,10,165}, {0,1,11,12}, {-1,1,13,14}, {-2,-2,15,165},
    {-1,0,16,17}, {-1,1,18,19}, {-2,1,20,165}, {1,-2,21,22}, {0,0,23,165},
    {0,1,24,25}, {0,-1,26,19}, {-1,1,27,165}, {-1,1,28,29}, {-1,1,5,165},
    {0,-3,30,31}, {0,0,32,33}, {-1,1,34,165}, {-1,1,35,36}, {-1,1,37,38},
    {-2,-3,39,165}, {0,1,40,4}, {-1,-2,30,31}, {-1,1,41,42}, {-1,-1,7,165},
    {0,0,10,43}, {-1,1,44,165}, {-1,1,45,46}, {-1,1,47,165}, {-1,-3,48,49},
    {-1,1,50,51}, {0,-1,52,165}, {1,0,53,54}, {0,0,55,165}, {0,1,56,57},
    {-1,1,58,6}, {-1,1,59,60}, {0,-2,61,165}, {-1,1,18,165}, {-1,1,3,62},
    {-1,1,63,64}, {0,1,65,165}, {1,-4,21,22}, {0,0,23,66}, {-1,1,67,165},
    {-1,1,68,69}, {-1,1,70,165}, {0,-3,71,72}, {-1,1,73,19}, {-2,1,74,165},
    {-1,1,75,76}, {-1,-3,77,78}, {-2,0,79,165}, {1,0,80,9}, {-1,1,63,81},
    {0,1,82,165}, {0,-4,83,17}, {-1,-3,84,165}, {-1,0,85,86}, {-1,1,87,165},
    {0,-1,88,31}, {-1,1,37,165}, {-1,-3,89,90}, {-1,1,91,92}, {-1,-1,93,165},
    {1,0,94,95}, {0,0,63,96}, {-1,1,73,165}, {-1,1,3,97}, {0,-3,30,72},
    {1,0,98,99}, {0,0,63,165}, {0,1,100,101}, {0,-1,102,165}, {0,1,103,104},
    {-1,1,105,106}, {0,0,107,165}, {0,1,108,109}, {0,-1,110,19}, {0,1,111,101},
    {0,-1,102,112}, {-1,1,113,165}, {-1,1,114,115}, {0,-2,116,43}, {0,0,55,117},
    {-1,1,63,165}, {-1,1,118,119}, {0,-2,120,165}, {0,1,8,9}, {-1,1,121,76},
    {-2,-2,77,165}, {-1,1,122,165}, {-1,-3,7,165}, {-1,1,123,124}, {-2,-2,125,165},
    {-1,1,126,90}, {-2,1,127,165}, {0,-2,128,69}, {-1,1,129,130}, {-2,1,131,165},
    {1,-2,48,49}, {0,0,132,165}, {-1,1,103,133}, {-1,1,134,106}, {-2,-3,15,165},
    {0,1,135,136}, {-1,1,137,90}, {-1,1,129,165}, {-1,1,138,69}, {-1,1,129,139},
    {0,1,15,165}, {0,-4,16,17}, {-1,-3,77,165}, {-1,1,122,19}, {0,-1,74,165},
    {0,1,53,12}, {1,0,135,95}, {-1,1,140,141}, {1,-2,93,142}, {0,0,143,165},
    {0,1,144,101}, {-1,1,140,117}, {1,2,145,146}, {0,-4,23,92}, {-1,0,83,147},
    {-1,1,148,165}, {0,-1,149,150}, {-1,1,151,119}, {0,1,131,165}, {1,-4,48,49},
    {-1,1,152,76}, {-2,-2,153,165}, {-1,1,28,154}, {-1,1,148,92}, {0,0,148,165},
    {-1,1,70,76}, {-1,-3,153,165}, {-1,1,121,165}, {-1,-2,71,72}, {-1,1,44,90},
    {0,0,107,155}, {-1,1,156,165}, {-1,1,157,165}, {-1,1,53,119}, {0,-2,120,158},
    {-1,1,159,165}, {-1,1,160,19}, {1,0,40,161}, {0,1,118,12}, {-1,-1,84,165},
    {-1,1,134,165}, {-1,-3,162,49}, {-1,-2,30,72}, {-1,1,13,165}, {-1,-2,48,49},
    {-1,1,163,29}, {-2,-2,84,165}, {0,0,132,66}, {-1,1,87,164}, {0,-2,116,165}
};
constexpr Letter initial[] = {
    {0,0,2}, {1,-1,-1}, {2,0,-1}, {3,0,0}, {4,-1,1},
    {5,-1,1}, {6,-1,1}, {7,-1,-3}, {8,-1,2}, {9,0,-1},
    {10,1,-1}, {11,0,0}, {12,-1,1}, {13,-1,1}, {14,-2,-2},
    {15,0,2}, {16,-1,-1}, {17,-1,-1}, {18,-1,0}
};

void require(bool ok) {
    if (!ok) throw runtime_error("Invalid candidate data");
}
int length(int s) {
    require(0 <= s && s < 165);
    return 1 + (seed[s][3] != 165);
}
template<class T> struct Tape {
    array<T, 1024> data{};
    T& operator[](int k) { return data.at(512 + k); }
};

// Expand one state. Positions in a parent word are numbered -75,...,18.
// Child positions are relative to the first child of the middle letter.
array<Word, 2> expand(const Word& w) {
    int h0 = -75;
    while (w.at(h0 + 75) == blank) ++h0;
    int first = 0;
    for (int h = h0; h < 0; ++h) first -= length(w.at(h + 75)[0]);
    int origin = h0 == -75 ? none : first;
    Tape<int> state, base, zero, one, upper, below;
    zero.data.fill(none);
    one.data.fill(none);
    int j = first;
    for (int h = h0; h <= 18; ++h) {
        auto [s,a,d] = w.at(h + 75);
        ++upper[j + h + a + d];
        for (int t = 0; t < length(s); ++t) {
            int z = seed[s][2+t];
            require(0 <= z && z < 165);
            state[j] = z;
            base[j] = j + h + t;
            if (j == origin) zero[base[j]] = j;
            if (j > first) zero[base[j-1] + 1] = j;
            one[base[j] + seed[z][0]] = j + seed[z][1];
            ++j;
        }
    }
    for (int y = -260; y <= 80; ++y) below[y+1] = below[y] + upper[y];

    int start = max(-109, origin), stop = 17 + length(w[75][0]);
    require(first <= start && stop < j);
    Tape<bool> diff, column;
    int least = start;
    array<Letter,95> block;
    block.fill(blank);
    for (int x = start; x <= stop; ++x) {
        int y = base[x] - 2;
        if (x == origin) y = base[x];
        else if (x == origin + 1) y = base[x] - 1;
        else {
            while (y <= base[x]+2 && (upper[y] || y - h0 + 1 - below[y] != x)) ++y;
            require(y <= base[x]+2);
        }
        while (diff[least]) ++least;
        int d = least;
        while (diff[d] || column[y+d] || zero[y] == d || one[y] == d) ++d;
        diff[d] = column[y+d] = true;
        if (x >= -75) block.at(x+75) = {state[x], y-base[x], d-x};
    }
    array<Word, 2> result;
    for (int t = 0; t < 2; ++t)
        copy_n(block.begin()+t, 94, result[t].begin());
    return result;
}

struct WordHash {
    size_t operator()(const Word& w) const noexcept {
        size_t result = 0;
        for (auto [s,a,d] : w)
            result = result * 65537u + (s+1)*256 + (a+2)*16 + (d+6);
        return result;
    }
};

int main() {
    Word root;
    root.fill(blank);
    copy_n(initial, 19, root.begin()+75);
    unordered_map<Word, int, WordHash> ids;  // exact word equality
    vector<const Word*> states;
    vector<array<int, 2>> edges;
    auto intern = [&](const Word& w) {
        auto [it, added] = ids.emplace(w, int(ids.size()));
        if (added) states.push_back(&it->first);
        return it->second;
    };
    intern(root);
    for (size_t i = 0; i < states.size(); ++i) {
        require(states.size() <= 357953);
        const auto& w = *states[i];
        auto kids = expand(w);
        int left = intern(kids[0]);
        int right = length(w[75][0]) == 2 ? intern(kids[1]) : -1;
        edges.push_back({left, right});
    }
    require(states.size() == 357953 && edges[0][0] == 0);

    // Merge equal labeled descendant trees. Number colors by first appearance.
    int n = int(states.size());
    vector<int> color(n, 0), next(n), reps;
    for (int round = 0; ; ++round) {
        require(round < 25);
        map<array<int, 5>, int> index;
        reps.clear();
        for (int i = 0; i < n; ++i) {
            auto [s,a,d] = states[i]->at(75);
            auto [l,r] = edges[i];
            array<int, 5> key{s,a,d,color[l],r < 0 ? -1 : color[r]};
            auto [it, added] = index.emplace(key, int(index.size()));
            if (added) reps.push_back(i);
            next[i] = it->second;
        }
        if (next == color) break;
        swap(next, color);
    }
    require(reps.size() == 6711);
    for (int i : reps) {
        auto [s,a,d] = states[i]->at(75);
        auto [l,r] = edges[i];
        cout << seed[s][0] << ' ' << seed[s][1] << ' ' << a << ' ' << d
             << ' ' << color[l] << ' ' << (r < 0 ? -1 : color[r]) << '\n';
    }
}
