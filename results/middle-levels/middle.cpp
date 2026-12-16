#include <algorithm>
#include <climits>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

// w is a Dyck word followed by a spare zero.
vector<int> pairsOf(const string& w) {
    vector<int> p(w.size()), stack;
    for (int i=0; i+1<int(w.size()); ++i)
        if (w[i]=='1') stack.push_back(i);
        else {
            int j=stack.back();
            stack.pop_back();
            p[i]=j;
            p[j]=i;
        }
    return p;
}

// Return the closing index of the chosen branch, or 0.
int chosen(const string& w) {
    int L=w.size()-1;
    auto p=pairsOf(w);
    if (p[0]==1 || p[0]>L/2) return 0;

    vector<int> d(L);
    for (int i=0; i<L; ++i) {
        d[i]=(p[i]-i+L)%L;
        if (d[i]==1) d[i]=L+1;
    }
    // Is d minimal among its cyclic shifts?
    for (int j=1; j<L; ) {
        int k=0;
        while (k<L && d[k]==d[(j+k)%L]) ++k;
        if (k==L) break;
        if (d[k]>d[(j+k)%L]) return 0;
        j+=k+1;
    }
    return p[0];
}

// Exceptional prefix of the block starting at w.
vector<int> change(string w) {
    bool pulled=w.compare(0,3,"101")==0;
    if (pulled) swap(w[1],w[2]);
    if (w.compare(0,3,"110")!=0) return {};
    int j=chosen(w);
    if (!j) return {};
    if (pulled) return {j,0,1,2,0,1};
    return {2};
}

// One block of 2m flips, including its last transition.
vector<int> block(string w) {
    int m=w.size();
    auto prefix=change(w);
    if (!prefix.empty()) swap(w[1],w[2]);
    auto p=pairsOf(w);
    vector<int> flips;
    for (int i=0; i<m; ++i) {
        int j=p[i], t=(i+m-1)%m;
        flips.push_back(j);
        flips.push_back(i);
        p[j]=t;
        p[t]=j;
    }
    copy(prefix.begin(),prefix.end(),flips.begin());
    return flips;
}

// First balanced interval in a specified direction on the circle.
int mate(const string& w, int i, int step) {
    int h=0, m=w.size();
    for (;; i=(i+m+step)%m) {
        h+=w[i]=='1'?1:-1;
        if (!h) return i;
    }
}

// Standalone successor on either middle level.
int nextFlip(string w) {
    int m=w.size(), h=0, low=0, first=0, last=0;
    for (int i=1; i<=m; ++i) {
        h+=w[i-1]=='1'?1:-1;
        if (h<low) low=h, first=i;
        if (h==low) last=i;
    }
    bool upper=h>0;
    int s=upper?(last+1)%m:first%m;
    int normal=upper?last:mate(w,s,1);
    int t=2*s-upper;
    if (t<0 || t>5 || m<7) return normal;

    // Return to the start of the unmodified block.
    for (int r=t; r>0; --r) {
        if (r%2) {
            w[mate(w,(s+m-2)%m,-1)]^=1;
            --s;
        } else w[s-1]^=1;
    }
    auto v=change(w);
    if (v.empty()) return normal;
    if (!t) return v[0];
    return v.size()==1 ? (5-t)%3 : normal;
}

int main(int argc, char** argv) {
    if (argc==2) {
        string w=argv[1];
        if (w.size()<3 || w.size()>INT_MAX/3 || w.size()%2==0 ||
            w.find_first_not_of("01")!=string::npos) return 1;
        int k=count(w.begin(),w.end(),'1'), n=w.size()/2;
        if (k<n || k>n+1) return 1;
        cout<<nextFlip(w)<<'\n';
        return 0;
    }
    int n;
    if (!(cin>>n) || n<1 || n>INT_MAX/8) return 1;
    string start;
    for (int i=0;i<n;++i) start+="10";
    start+='0';
    string w=start;
    do {
        for (int i:block(w)) {
            cout<<i<<'\n';
            w[i]^=1;
        }
    } while (w!=start);
    return 0;
}
