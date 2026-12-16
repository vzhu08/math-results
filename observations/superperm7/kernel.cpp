// g++ -O3 -std=c++17 kernel.cpp -o kernel && ./kernel
// Enumerate single chains and test ordinary six-way cycle splices.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;

using Word = array<int,7>;
using Edge = array<int,6>;
using Partition = array<int,720>;
struct Move { int next, extra; };
int reversal[5040][5];
int necklace[5040], port[5040], advance2[5040];
vector<Move> moves[5040];
Edge edge[840];

void setup() {
    map<Word,int> id, vertex, group;
    Word p{0,1,2,3,4,5,6};
    do { id.emplace(p, id.size()); } while (next_permutation(p.begin(), p.end()));
    int counts[840]{};
    for (auto [key,i] : id) {
        Word word=key;
        Word a=word, b=word;
        rotate(a.begin(), min_element(a.begin(), a.end()), a.end());
        rotate(b.begin(), min_element(b.begin(), b.end()-1), b.end()-1);
        necklace[i]=vertex.emplace(a, vertex.size()).first->second;
        int g=port[i]=group.emplace(b, group.size()).first->second;
        assert(counts[g]<6);
        edge[g][counts[g]++]=necklace[i];
        b=word;
        rotate(b.begin(), b.begin()+1, b.end()-1);
        advance2[i]=id.at(b);
        // The last permutation visited in this necklace is rotate-right(word).
        rotate(word.begin(), word.end()-1, word.end());
        for (int w : {3,4}) {
            Word t=word;
            rotate(t.begin(), t.begin()+w, t.end());
            reverse(t.end()-w,t.end());
            reversal[i][w]=id.at(t);
            sort(t.end()-w,t.end());
            do { moves[i].push_back({id.at(t),w-3}); }
            while (next_permutation(t.end()-w,t.end()));
        }
    }
    assert(vertex.size()==720 && group.size()==840);
    for (int i=0;i<5040;i++) assert(port[i]==port[advance2[i]]);
}

bool usable(const Partition &p, int g) {
    for (int i=1;i<6;i++) for (int j=0;j<i;j++)
        if (p[edge[g][i]]==p[edge[g][j]]) return false;
    return true;
}

// Labels are least vertices. Inside a contraction only further merges occur.
bool connected(Partition p, vector<int> available) {
    int count[720]{};
    auto last=remove_if(available.begin(),available.end(),
        [&](int g){ return !usable(p,g); });
    available.erase(last,available.end());
    for (int g : available) for (int x : edge[g]) count[p[x]]++;
    int v=-1;
    for (int i=1;i<720;i++) if (p[i]==i && (v<0 || count[i]<count[v])) v=i;
    if (v<0) return true;
    if (!count[v]) return false;
    vector<int> rest=available;
    for (int g : available) {
        bool member[720]{};
        int low=720;
        for (int x : edge[g]) { member[p[x]]=true; low=min(low,p[x]); }
        if (!member[v]) continue;
        auto q=p;
        for (int &x : q) if (member[x]) x=low;
        rest.erase(find(rest.begin(),rest.end(),g)); // first chosen edge through v
        if (connected(q,rest)) return true;
    }
    return false;
}

bool used[720];
int unavailable[840];
bool complete() {
    Partition p;
    iota(p.begin(),p.end(),0);
    assert(used[0]);
    for (int i=0;i<720;i++) if (used[i]) p[i]=0;
    vector<int> a;
    for (int g=0;g<840;g++) if (!unavailable[g]) a.push_back(g);
    return connected(p,a);
}

constexpr int cap=48;
int upper[cap+1];
uint64_t tested[cap+1];
bool found;
int goal;

// Enter at permutation i. Charge 1 per run and w-3 extra for each bridge.
// Budget and score before this run include any incoming bridge surcharge.
void enumerate(int i,int budget,int score,int limit,bool probe) {
    int g=port[i];
    ++unavailable[g];
    ++budget;
    score-=5;
    int path[6],n=0;
    while (n<6 && !used[necklace[i]]) {
        used[necklace[i]]=true;
        path[n++]=i;
        i=advance2[i];
    }
    while (n) {
        int end=path[n-1], total=score+n;
        if (total>=goal) {
            if (probe) found=true;
            else if (total%5==0) {
                ++tested[budget];
                assert(!complete());
            }
        }
        if (!found && budget<limit && total+upper[limit-budget]>=goal) {
            for (auto [next,extra] : moves[end]) {
                int b=budget+extra;
                if (b>=limit || total-5*extra+upper[limit-b]<goal) break;
                if (!used[necklace[next]]) enumerate(next,b,total-5*extra,limit,probe);
                if (found) break;
            }
        }
        used[necklace[path[--n]]]=false;
    }
    --unavailable[g];
}

void control() {
    string k="4666446666-6666466636666-666646646666-666646646666-6666366646666-6666446664";
    int i=0,last=0;
    for (char c : k) {
        if (c=='-') { last=4; continue; }
        if (last) i=reversal[i][last];
        last=3;
        ++unavailable[port[i]];
        for (int r=0;r<c-'0';r++) {
            if (r) i=advance2[i];
            assert(!used[necklace[i]]);
            used[necklace[i]]=true;
        }
    }
    assert(count(used,used+720,true)==390 && complete());
    fill_n(used,720,false);
    fill_n(unavailable,840,0);
}

int main() {
    setup();
    control();
    for (int k=1;k<=cap;k++) {
        goal=upper[k-1]+1;
        found=false;
        if (k<=40) enumerate(0,0,0,k,true);
        upper[k]=goal-(k<=40 && !found);
        for (int i=1;i<k;i++) for (int d=2;d<=4 && i+d<k;d++)
            assert(upper[i]+upper[k-i-d]-5*d < (k<=40 ? goal : 20));
        cout<<upper[k]<<(k==cap?'\n':' ');
    }
    found=false;
    goal=20;
    enumerate(0,0,0,cap,false);
    for (int k=1;k<=cap;k++) if (tested[k]) cout<<k<<" "<<tested[k]<<endl;
}
