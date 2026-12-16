// Compile this file alone. Reuse the two public interfaces, no internal helpers.
#define main middle_main
#include "middle.cpp"
#undef main
#include <cassert>
#include <cstdint>
#include <random>

int main() {
    long long total=0;
    for (int n=1; n<=11; ++n) {
        int m=2*n+1;
        int expected=1;
        for (int j=1; j<=n; ++j) expected=expected*(m+1-j)/j;
        expected*=2;
        string w;
        for (int i=0; i<n; ++i) w+="10";
        w+='0';
        const string start=w;
        vector<bool> seen(1u<<m);
        int visited=0;
        do {
            auto v=block(w);
            assert(int(v.size())==2*m);
            for (int i:v) {
                unsigned index=0;
                int weight=0;
                for (char c:w) {
                    assert(c=='0' || c=='1');
                    weight+=c-'0';
                    index=2*index+c-'0';
                }
                assert(weight==n || weight==n+1);
                assert(!seen[index]);
                seen[index]=true;
                ++visited;
                assert(0<=i && i<m && nextFlip(w)==i);
                w[i]=(w[i]=='0'?'1':'0');
            }
        } while (w!=start);
        assert(visited==expected);
        cout<<n<<" "<<visited<<" OK\n";
        total+=visited;
    }
    cout<<"Exhaustive total "<<total<<"\n";
    // Stress the shifted matching reconstruction on large complete blocks.
    mt19937 gen(20261216);
    for (int n:{12,31,64,101,257,512}) {
        string w(n,'1');
        w+=string(n+1,'0');
        for (int trial=0; trial<30; ++trial) {
            auto v=block(w);
            for (int i:v) {
                assert(nextFlip(w)==i);
                w[i]^=1;
            }
            assert(w.back()=='0');
            int h=0;
            for (int i=0; i<2*n; ++i) {
                h+=(w[i]=='1'?1:-1);
                assert(h>=0);
            }
            assert(!h);
            // Resample blocks by independent adjacent balanced swaps.
            for (int i=1; i<2*n-1; i+=2)
                if (gen()%2) swap(w[i],w[i+1]);
        }
    }
    cout<<"Large blocks OK\n";
    // The smaller side is canonical. Equal sides have a tied signature.
    auto arms=[](int a) {
        string s;
        while (a--) s+="10";
        return s;
    };
    for (int a:{1,2,7,31,128,256}) for (int b:{a,a+1}) {
        string x="1"+arms(a)+"0"+arms(b)+"0";
        string z="101"+arms(a-1)+"0"+arms(b)+"0";
        int j=2*a+1;
        auto run=[](string w, vector<int> prefix, const string& end) {
            auto v=block(w);
            assert(v.size()==2*w.size());
            assert(equal(prefix.begin(),prefix.end(),v.begin()));
            for (int i:v) {
                assert(i>=0 && i<int(w.size()) && nextFlip(w)==i);
                w[i]^=1;
            }
            assert(w==end);
        };
        run(x,{2},"11"+arms(a-1)+"0"+arms(b)+"00");
        run(z,{j,0,1,2,0,1},arms(a)+"1"+arms(b)+"00");
    }
    cout<<"Paired blocks OK\n";
}
