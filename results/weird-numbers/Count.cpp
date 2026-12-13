// Local numerical companion to COUNTING.md. C++17 with 128-bit integer support.
// Run as ./count 1 20. The first two arguments specify inclusive bounds on k.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using I = std::int64_t;
using Pair = std::pair<I,I>;
using List = std::vector<Pair>;

I mulmod(I x, I y, I n) {
    return I((__int128(x) * y) % n);
}

// Seven prime bases are deterministic for n < 341550071728321.
bool prime(I n) {
    if (n < 2) return false;
    if (n >= 341550071728321LL) throw std::range_error("primality test range");
    for (I p : {2,3,5,7,11,13,17,19,23,29,31,37})
        if (n % p == 0) return n == p;
    I u = n-1;
    int s = 0;
    while (u % 2 == 0) u /= 2, ++s;
    for (I p : {2,3,5,7,11,13,17}) {
        I x = 1;
        for (I b = p, r = u; r; r /= 2, b = mulmod(b,b,n))
            if (r % 2) x = mulmod(x,b,n);
        if (x == 1 || x == n-1) continue;
        for (int i = 1; i < s && x != n-1; ++i) x = mulmod(x,x,n);
        if (x != n-1) return false;
    }
    return true;
}

std::vector<bool> sieve(I n) {
    std::vector<bool> ok(n+1,true);
    ok[0] = ok[1] = false;
    for (I i=2; i*i<=n; ++i) if (ok[i])
        for (I x=i*i; x<=n; x+=i) ok[x]=false;
    return ok;
}

// Independent reference test: direct interval for every q and every residue.
List reference(I M) {
    auto ok = sieve(M*(M+3)/2);
    List found;
    for (I p=M+2; p<2*M; p+=2) if (ok[p]) {
        for (I q=p+2; q*(p-M)<M*(p+1); q+=2) if (ok[q]) {
            I x=M*(p+1)-(p-M)*q;
            while (x>=0 && x%p>M) x-=q;
            if (x<0) found.emplace_back(p,q);
        }
    }
    return found;
}

List enumerate(I M) {
    const auto ok = sieve(4*M);
    List found;
    auto candidate = [&](I d, I K, I J, I m) {
        const I p = M+d;
        if (d<2 || d>=M || !ok[p] || K<0 || K>=M) return;
        const I q = (M-K)*p/d;
        if (q<=p || q%2==0) return;
        const I y = (M-K)*p-d*q;
        if (y==0) return;
        const I a = M+K*p+y;
        if (a/q!=J) return;
        if (J>0) {
            const I s = q-m*p;
            if (s==0 || s<=-d || s>=d) return;
            const I last = y-J*s;
            if (last<=0 || last>=d) return;
        }
        if (q<=4*M ? ok[q] : prime(q)) {
            if (3*a>=M*(M+3)) throw std::logic_error("excess check failed");
            found.emplace_back(p,q);
        }
    };
    for (I d=2; d<M; d+=2) if (ok[M+d])
        for (I K=0; K*d<M+1; ++K) candidate(d,K,0,0);
    for (I J=1; J*J<M; ++J) {
        for (I m=1; (m-1)*(m-1)*J<M; ++m) {
            const I D = m==1 ? M : M/(m-1);
            // An upper bound on |z| is (D^2/J+D)/(M+D).
            const I Z = (D*D/J+D)/(M+D);
            for (I z=-Z; z<=Z; ++z) if (z) {
                const I d = (M-z)/m-J;
                if (d%2 || d<=J || d>=M) continue;
                const I K = M-z-m*d;
                candidate(d,K,J,m);
            }
        }
    }
    std::sort(found.begin(),found.end());
    if (std::adjacent_find(found.begin(),found.end())!=found.end())
        throw std::logic_error("duplicate parameterization");
    return found;
}

int main(int argc, char** argv) {
    if (argc!=3) return 2;
    int first=std::stoi(argv[1]), last=std::stoi(argv[2]);
    if (first<1 || first>last || last>23) return 2;
    std::cout << "k,count,J_zero,largest_J,max_excess,p_at_max,q_at_max\n";
    for (int k=first;k<=last;++k) {
        const I M=(I(1)<<(k+1))-1;
        const auto pairs=enumerate(M);
        if (k<=10 && pairs!=reference(M))
            throw std::logic_error("disagreement with exhaustive check");
        I zeros=0, largest=0, max_a=0, max_p=0, max_q=0;
        for (auto [p,q] : pairs) {
            const I a=M*(1+p)-(p-M)*q;
            zeros+=a<q;
            largest=std::max(largest,a/q);
            if (a>max_a) max_a=a, max_p=p, max_q=q;
        }
        std::cout << k << ',' << pairs.size() << ',' << zeros << ',' << largest
                  << ',' << max_a << ',' << max_p << ',' << max_q << std::endl;
    }
}
