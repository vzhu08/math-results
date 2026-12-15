// Candidate lines in the complementary row construction.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
struct Pt{uint64_t a,b; U h,m,p;};
struct Pair{U sum;short i,j;};
struct Node{U sum;short i,j,k;};
struct Line{U r;array<int,6> idx;};
int main(int argc,char** argv){
#ifdef NDEBUG
#error "Use assertions for coverage checks"
#endif
    assert(argc==2);
    string dir=argv[1];
    ifstream in(dir+".dat");
    vector<Pt> pts;
    for(Pt x;in>>x.a>>x.b>>x.h>>x.m>>x.p;)pts.push_back(x);
    int n=pts.size();
    assert(in.eof() && n==3648);
    int bits=0, size=1<<20;
    while(U(n)*n*n/6 > (U(size)*3/5<<bits))++bits;
    auto start=chrono::steady_clock::now();
    cerr<<"labels "<<n<<" buckets "<<(1<<bits)<<"\n";
    vector<Pair> pairs;
    for(short i=0;i<n;i++) for(short j=i+1;j<n;j++)
        pairs.push_back({pts[i].h+pts[j].h,i,j});
    sort(pairs.begin(),pairs.end(),[](auto& x,auto& y){return x.sum<y.sum;});
    // Direct access to short slices of the sorted pair array.
    constexpr int idxbits=21;
    vector<int> first_pair((1<<idxbits)+1);
    for(int i=0;i<int(pairs.size());++i)
        ++first_pair[1+(pairs[i].sum>>(64-idxbits))];
    for(int i=1;i<int(first_pair.size());++i)first_pair[i]+=first_pair[i-1];
    vector<U> filter(size);
    vector<Node> table(size);
    vector<Line> result;
    auto add=[&](const Node& a,short i,short j,short k,bool neg){
        // In the four-versus-two case k is the greatest of the four.
        if(neg && k<a.k)return;
        if(a.i==i||a.j==i||a.k==i||a.i==j||a.j==j||a.k==j||
           a.i==k||a.j==k||a.k==k)return;
        U r=pts[a.i].p+pts[a.j].p+pts[a.k].p+pts[i].m+pts[j].m+
           (neg?pts[k].p:pts[k].m);
        result.push_back({r,{a.i+1,a.j+1,a.k+1,-i-1,-j-1,neg?k+1:-k-1}});
    };
    U tpos=0,tneg=0;
    for(int b=0;b<(1<<bits);++b){
        fill(filter.begin(),filter.end(),U(0));
        U lo=bits?U(b)<<(64-bits):0,hi=bits?U(b+1)<<(64-bits):0;
        for(bool neg:{false,true}) for(short k=0;k<n;++k){
            U shift=neg?-pts[k].h:pts[k].h;
            auto bound=[&](U x){
                U wanted=x-shift;
                int t=first_pair[wanted>>(64-idxbits)];
                while(t<int(pairs.size()) && pairs[t].sum<wanted)++t;
                return pairs.begin()+t;
            };
            auto process=[&](auto p,auto last){
                for(;p!=last;++p){
                    if(neg?(p->i==k||p->j==k):(p->j>=k))continue;
                    U h=p->sum+shift;
                    unsigned slot=h&(size-1);
                    U tag=h|1;
                    while(filter[slot]){
                        if(filter[slot]==tag && table[slot].sum==h)
                            add(table[slot],p->i,p->j,k,neg);
                        slot=(slot+1)&(size-1);
                    }
                    if(!neg){filter[slot]=tag;table[slot]={h,p->i,p->j,k};++tpos;}
                    else ++tneg;
                }
            };
            auto first=bound(lo),last=bound(hi);
            if(lo-shift<hi-shift)process(first,last);
            else {process(first,pairs.end());process(pairs.begin(),last);}
        }
    }
    assert(tpos==U(n)*(n-1)*(n-2)/6 && tneg==3*tpos);
    sort(result.begin(),result.end(),[](auto& u,auto& v){return u.r<v.r;});
    ofstream out(dir+".lines");
    assert(out);
    int maxr=0,num=0,multi=0;
    for(size_t i=0;i<result.size();){
        size_t j=i+1;
        while(j<result.size() &&result[i].r==result[j].r)++j;
        ++num;maxr=max(maxr,int(j-i));
        if(j>=i+3)++multi;
        {
            for(size_t l=i;l<j;++l){
                out<<result[l].r;
                for(int x:result[l].idx)out<<" "<<x;
                out<<"\n";
            }
        }
        i=j;
    }
    out.close();
    assert(out);
    cerr<<"lines "<<result.size()<<" products "<<num<<" max "<<maxr
        <<" at least 3 "<<multi<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s\n";
}
