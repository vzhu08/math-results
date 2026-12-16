// Six positive cubes per line. Test opposite pairs of diagonal cells.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using M = uint64_t;
using Block = array<M, 4>;
using Edge = vector<M>;
int pc(M m) { return __builtin_popcountll(m); }
int index_of(M m) { if (!m) abort(); return __builtin_ctzll(m); }
bool one(M m) { return m && !(m & (m-1)); }
M pick(M& m) { M v=m&-m; m-=v; return v; }
M pairs_total=0,visits[3]={};

struct Search {
    Edge edge[64][64];
    Block chosen[3];
    M rows[3][2], cols[3][2];
    M D,E;
    bool extend(M d, M e, int depth) {
        if (depth == 3) {
            if (d || e) abort();
            report();
            return true;
        }
        if (pc(d)!=6-2*depth || pc(e)!=6-2*depth) abort();
        M a=pick(d);
        for(M i=d;i;){
            M b=pick(i);
            for(M j=e;j;){
                M c=pick(j);
                const auto& A=edge[index_of(a)][index_of(c)];
                const auto& B=edge[index_of(b)][index_of(c)];
                if (A.empty() || B.empty()) continue;
                for(M k=e-c;k;){
                    M f=pick(k);
                    const auto& C=edge[index_of(a)][index_of(f)];
                    const auto& F=edge[index_of(b)][index_of(f)];
                    if (C.empty() || F.empty()) continue;
                    for(M l:A)for(M r:B)if(!(l&r))
                    for(M t:C)if(!((l|r)&t))for(M u:F)if(!((l|r|t)&u)){
                        Block z={l,u,t,r}; bool ok=true;
                        for(int s=0;s<depth && ok;s++)for(int h=0;h<4;h++)
                            for(int v=0;v<4;v++){
                                M common=chosen[s][h]&z[v];
                                if ((h<2)==(v<2) ? common!=0 : !one(common)) ok=false;
                            }
                        if (!ok) continue;
                        chosen[depth]=z;
                        rows[depth][0]=l|a|c; rows[depth][1]=u|b|f;
                        cols[depth][0]=t|a|f; cols[depth][1]=r|b|c;
                        visits[depth]++;
                        if(extend(d-b,e-c-f,depth+1))return true;
                    }
                }
            }
        }
        return false;
    }
    void report(){
        for(int i=0;i<6;i++){
            int p=min(i,5-i);
            for(int j=0;j<6;j++){
                int q=min(j,5-j);
                cout<<index_of(rows[p][i>2]&cols[q][j>2])+1<<" ";
            }
            cout<<endl;
        }
    }
    bool test(const vector<M>& lines){
        if(lines.size()<14)return false;
        M support=0; for(M v:lines)support|=v;
        if (pc(support)<36)return false;
        for(size_t i=0;i<lines.size();i++)for(size_t j=0;j<i;j++){
            D=lines[i]; E=lines[j]; if(D&E)continue;
            pairs_total++;
            M used=0;
            for(M v:lines){
                M x=v&D, y=v&E;
                if(!one(x)||!one(y))continue;
                used|=v;
                edge[index_of(x)][index_of(y)].push_back(v-x-y);
            }
            if(pc(used)>=36&&(used&(D|E))==(D|E)&&extend(D,E,0))return true;
            for(M x=D;x;){
                int a=index_of(pick(x));
                for(M y=E;y;)edge[a][index_of(pick(y))].clear();
            }
        }
        return false;
    }
};
int cube(int n){return n*n*n;}
int main(int argc,char**argv){
    int N=argc==2?atoi(argv[1]):46;
    if(N<36||N>48)return 2;
    int a=0,b=0;
    for(int i=1;i<=36;i++)a+=cube(i),b+=cube(N+1-i);
    a=(a+5)/6; b/=6;
    vector<vector<M>> sets(b-a+1);
    for(int i=1;i<=N;i++)for(int j=1;j<i;j++)
    for(int k=1;k<j;k++)for(int l=1;l<k;l++)for(int s=1;s<l;s++)for(int t=1;t<s;t++){
        int w=cube(i)+cube(j)+cube(k)+cube(l)+cube(s)+cube(t);
        if(w<a)continue;
        if(w>b)break;
        M m=0;for(int v:{i,j,k,l,s,t})m|=M(1)<<(v-1);
        sets[w-a].push_back(m);
    }
    Search search;
    M ct=0;
    for(const auto& v:sets){
        ct+=v.size();
        if(search.test(v))return 1;
    }
    cout<<"N "<<N<<" range "<<a<<" "<<b<<" sets "<<ct<<" pairs "<<pairs_total
        <<" live blocks "<<visits[0]<<" "<<visits[1]<<" "<<visits[2]<<endl;
}
