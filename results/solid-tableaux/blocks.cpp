// g++ -O3 -std=c++17 blocks.cpp -o blocks && ./blocks
// One core. About 300 MB peak. No input.
#include <cstdint>
#include <iostream>
#include <vector>

using Row = std::vector<std::uint32_t>;

Row diagonal(int nmax, std::uint32_t modulus) {
    int m = nmax + 1;
    Row f(m * m * (m + 1) / 2);
    Row result;
    // f is the layer x1=n, updated in place from layer n-1.
    for (int n = 0; n <= nmax; ++n) {
        for (int i = 0; i <= n; ++i) {
            for (int j = 0; j <= i; ++j) {
                auto p = &f[(i * (i + 1) / 2 + j) * m];
                std::uint32_t carry = (n == 0);
                for (int k = 0; k <= n; ++k) {
                    auto t = carry + p[k];
                    if (i > j) t += p[k - i * m];
                    if (j) t += p[k - m];
                    if (t >= 2 * modulus) t -= 2 * modulus;
                    if (t >= modulus) t -= modulus;
                    p[k] = carry = t;
                }
            }
        }
        result.push_back(f[(n * (n + 1) / 2 + n) * m + n]);
    }
    return result;
}

int block_det(const Row& values, int p) {
    std::vector<int> a;
    for (int i = 0; i < p * p; ++i) a.push_back(values.at(i) % p);
    int result = 1;
    for (int i = 0; i < p; ++i) {
        int j = i;
        while (j < p && !a[j * p + i]) ++j;
        if (j == p) return 0;
        if (j != i) {
            for (int k = i; k < p; ++k) std::swap(a[i*p+k], a[j*p+k]);
            result = p - result;
        }
        int t = a[i * p + i], inv = 1;
        while ((t * inv) % p != 1) ++inv;
        result = result * t % p;
        for (int h = i + 1; h < p; ++h) {
            int c = (p - a[h * p + i]) * inv % p;
            for (int k = i; k < p; ++k)
                a[h*p+k] = (a[h*p+k] + c * a[i*p+k]) % p;
        }
    }
    return result;
}

int main() {
    auto small = diagonal(84, 256);
    if (small.at(84) != 128) return 1;
    const int primes[] = {2, 3, 5, 7, 11, 13, 17, 19, 23};
    std::uint32_t mod = 1;
    for (int p : primes) mod *= p;
    auto a = diagonal(23 * 23 - 1, mod);
    for (int p : primes) std::cout << p << " " << block_det(a, p) << "\n";
}
