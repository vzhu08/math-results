// Shallit 9. Exact finite-order certificate for all shifts.
// g++ -std=c++17 -O3 -Wall -Wextra hankel.cpp -o hankel
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <set>
#include <string>
#include <vector>

using U = unsigned long long;
constexpr U prime = (1ULL << 61) - 1;
constexpr int B = 8192;

inline U reduce(U x) { return x >= prime ? x - prime : x; }

inline U mul(U x, U y) {
    __uint128_t z = __uint128_t(x) * y;
    return reduce((U(z) & prime) + U(z >> 61));
}

U inverse(U x) {
    U result = 1;
    for (U exponent = prime - 2; exponent; exponent >>= 1, x = mul(x, x))
        if (exponent & 1) result = mul(result, x);
    return result;
}

std::string expand(const std::string &input) {
    static const char *code[4] = {"12", "23", "14", "32"};
    std::string output;
    for (char c : input) output += code[c - '1'];
    return output;
}

std::set<std::string> triples(const std::string &s) {
    std::set<std::string> output;
    for (size_t i = 2; i < s.size(); ++i) output.insert(s.substr(i-2, 3));
    return output;
}

int main() {
    std::string word = "1";
    while (word.size() < 50) word = expand(word);
    word.resize(50);
    const auto legal = triples(word);
    if (legal.size() != 15) return 2;
    for (const auto &t : legal)
        for (const auto &u : triples(expand(t)))
            if (!legal.count(u)) return 2;
    for (int k = 1; k < B; k *= 2) word = expand(word);
    int length = int(word.size());
    std::vector<U> a(length, 1), b(length), c(length), prefix(length+1, 1);
    for (int i = 0; i < length; ++i) b[i] = word[i] - '0';

    for (int n = 2; n <= B; ++n) {
        length -= 2;
        // a, b and c are the rows of orders n-2, n-1 and n.
        for (int i = 0; i < length; ++i) {
            prefix[i+1] = mul(prefix[i], a[i+2]);
            c[i] = reduce(prime + mul(b[i], b[i+2]) - mul(b[i+1], b[i+1]));
        }
        // Check the batch inverse before dividing out the denominators.
        U t = inverse(prefix[length]);
        if (mul(prefix[length], t) != 1) return 2;
        for (int i = length-1; i >= 0; --i) {
            c[i] = mul(c[i], mul(prefix[i], t));
            if (!c[i]) {
                std::printf("zero residue at order %d shift %d\n", n, i);
                return 1;
            }
            t = mul(t, a[i+2]);
        }
        if (t != 1) return 2;
        a.swap(b);
        b.swap(c);
        if (!(n & (n-1))) std::printf("%d %llu %llu\n", n, b[0], b[1]);
    }
}
