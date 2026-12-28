// Lemma 5 (two ends) and Lemma 4 on graphs of larger girth: a random out-tree with out-degree <= 3 and a few tags that respect
// the breadth-first condition; all cycle lengths are computed by exhaustive search.
#include "leafa.h"
#include <random>
#include <set>
#include <functional>
#include <ctime>
typedef vector<vector<int>>Gr;static mt19937 rng(97531);
static bool cycles(const Gr&G,set<int>&C,long lim){int n=G.size();vector<char>in(n,0);long cnt=0;bool over=false;C.clear();for(int s=0;s<n&&!over;s++){function<void(int,int)>go=[&](int v,int l){if(++cnt>lim){over=true;return;}for(int u:G[v]){if(u==s&&l>=3)C.insert(l);if(u>s&&!in[u]){in[u]=1;go(u,l+1);in[u]=0;if(over)return;}}};in[s]=1;go(s,1);in[s]=0;}return !over;}
int main(int ac,char**av){double sec=ac>1?atof(av[1]):30;clock_t t0=clock();long bad=0,n1=0,n2=0,ng=0;double r1=0,r2=0;
  while((clock()-t0)/1e6<sec){int g0=5+rng()%8,D=3+rng()%6,n=1;vector<int>pa={-1},d={0};vector<int>kids={0};Gr G(1);double br=0.15+0.8*(rng()%100)/100;for(int v=0;v<n&&n<130;v++){if(d[v]>=D+3)continue;int k=v==0?3:1+(rng()%100<br*100)+(rng()%100<br*60);for(int i=0;i<k;i++){pa.push_back(v);d.push_back(d[v]+1);kids.push_back(0);kids[v]++;G.push_back({});G[v].push_back(n);G[n].push_back(v);n++;}}
    vector<int>out=kids;vector<array<int,3>>tags;int want=1+rng()%7,al=rng()%2?g0+rng()%6:0;for(int tr=0;tr<4000&&(int)tags.size()<want;tr++){int x=rng()%n,y=rng()%n;if(x==y||out[x]>=3||d[y]>d[x]+1||find(G[x].begin(),G[x].end(),y)!=G[x].end())continue;vector<int>ds(n,-1),q={x};ds[x]=0;for(size_t i=0;i<q.size();i++)for(int u:G[q[i]])if(ds[u]<0){ds[u]=ds[q[i]]+1;q.push_back(u);}if(ds[y]+1<g0)continue;int a=x,b=y,l=1;while(a!=b){if(d[a]<d[b])swap(a,b);a=pa[a];l++;}if(al&&l!=al)continue;tags.push_back({x,y,l});out[x]++;G[x].push_back(y);G[y].push_back(x);}
    set<int>C;if(tags.empty()||!cycles(G,C,3000000)||C.empty())continue;ng++;int g=*C.begin();for(int z100:{146,166,196,236,276}){double z=z100/100.,W=0;map<int,double>L;for(int v=1;v<n;v++)W+=pow(z,-d[v]);for(auto&t:tags)L[t[2]]+=pow(z,-d[t[0]]);for(auto&x:L){int a=x.first,b=0;for(int c:C)if(c%2==0&&c<2*a)b++;double k1=K1U(z,a,b),k2=K2U(z,z,a,b,g);n1++;r1=max(r1,x.second/W/k1);if(k2<1e200){n2++;r2=max(r2,x.second/W/k2);}if(x.second>W*min(k1,k2)*(1+1e-9)){bad++;printf("TAG a %d b %d g %d z %.2f L/W %.4f K1 %.4f K2 %.4f\n",a,b,g,z,x.second/W,k1,k2);}}}}
  printf("graphs %ld one-end tests %ld (largest ratio %.4f) two-end tests %ld (largest ratio %.4f) failures %ld\n",ng,n1,r1,n2,r2,bad);return bad?1:0;}
