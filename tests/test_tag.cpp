// Random tests of the circumference test, the density certificate and the tag estimates on real graphs.
#include "leafa.h"
#include <random>
#include <set>
#include <functional>
#include <ctime>
typedef vector<vector<int>>Gr;static mt19937 rng(2468);
static bool cycles(const Gr&G,set<int>&C,long lim){int n=G.size();vector<char>in(n,0);long cnt=0;bool over=false;C.clear();for(int s=0;s<n&&!over;s++){function<void(int,int)>go=[&](int v,int l){if(++cnt>lim){over=true;return;}for(int u:G[v]){if(u==s&&l>=3)C.insert(l);if(u>s&&!in[u]){in[u]=1;go(u,l+1);in[u]=0;if(over)return;}}};in[s]=1;go(s,1);in[s]=0;}return !over;}
static void edge(Gr&G,int a,int b){G[a].push_back(b);G[b].push_back(a);}
static bool adj(const Gr&G,int a,int b){return find(G[a].begin(),G[a].end(),b)!=G[a].end();}
int main(int ac,char**av){double sec=ac>1?atof(av[1]):30;clock_t t0=clock();auto el=[&]{return (clock()-t0)/1e6;};long c1=0,c1n=0,bad=0,c1s=0,c1u=0,gave=0;
  // (a) circumference
  while(el()<sec/3){int n=14+rng()%45;Gr T(n);vector<int>pa(n,-1),dp(n,0);double back=rng()%3==0?0.3:0.06;for(int i=1;i<n;i++){int p=(rng()%1000)/1000.<back?(int)(rng()%i):i-1;pa[i]=p;dp[i]=dp[p]+1;edge(T,p,i);}
    auto dist=[&](int a,int b){int d=0;while(a!=b){if(dp[a]<dp[b])swap(a,b);a=pa[a];d++;}return d;};int k=2+rng()%5;Gr G=T;vector<array<int,3>>ch;for(int i=0;i<k;i++){int a=rng()%n,b=rng()%n;if(a==b||adj(G,a,b))continue;ch.push_back({a,b,dist(a,b)+1});edge(G,a,b);}if(ch.empty())continue;
    set<int>fl;for(auto&c:ch)fl.insert(c[2]);vector<int>f(fl.begin(),fl.end());int a=f[rng()%f.size()];Gr H=T;for(auto&c:ch)if(c[2]<=a)edge(H,c[0],c[1]);set<int>C;if(!cycles(H,C,3000000)||C.empty())continue;int circ=*C.rbegin();set<int>S=C;if(rng()%2){int e=rng()%3;while(e--)S.insert(*C.begin()+rng()%(2*n));}
    if(!S.count(a)){bad++;puts("fundamental length missing");}Spec s;s.g=*S.begin();s.N=600;if(s.g>a||*S.rbegin()>250)continue;s.st.assign(s.N,0);int und=rng()%3;for(int c:S){s.st[c]=c!=a&&und&&(int)(rng()%4)<und?2:1;if(s.st[c]==1)s.P.push_back(c);}s.rhoU=s.rho0U=1; // the lengths in S are present or undecided, all others below 600 are absent
    int j=0;while(s.P[j]!=a)j++;vector<int>P1;if(!closure(s,j+1,P1)){gave++;continue;}c1++;if(circ>a)c1n++;if(P1.size()<S.size())c1s++;if(und)c1u++;if(P1.back()<circ){bad++;printf("CIRCUMFERENCE a %d circ %d closure %d:",a,circ,P1.back());for(int c:S)printf(" %d",c);puts("");}}
  // (b) density
  long d1=0,d2=0;double close=0;auto den=[&](const Gr&G){set<int>C;if(!cycles(G,C,5000000)||C.empty()||C.size()>12)return;int n=G.size(),m=0;for(auto&v:G)m+=v.size();m/=2;int cy=m-n+1;if(rng()%3==0){int e=1+rng()%3;while(e--)C.insert(3+rng()%(2*n));}vector<int>P(C.begin(),C.end());int b=(1000*cy-1)/(n-1);d1++;if(b>0&&dens::run(P,b,100000,10000)==0){bad++;printf("DENSITY n %d m %d b %d:",n,m,b);for(int c:P)printf(" %d",c);puts("");}
      // least provable value on a coarse grid
      for(int q=b+1;q<3000;q+=60)if(dens::run(P,q,4000,300)==0){close=max(close,(b+1.)/q);d2++;break;}};
  {Gr P(10);for(int i=0;i<5;i++){edge(P,i,(i+1)%5);edge(P,i,i+5);edge(P,5+i,5+(i+2)%5);}den(P);Gr H(14);for(int i=0;i<14;i++)edge(H,i,(i+1)%14);for(int i=0;i<14;i+=2)edge(H,i,(i+5)%14);den(H);for(int a=2;a<=4;a++)for(int b=a;b<=7;b++){Gr K(a+b);for(int i=0;i<a;i++)for(int j=0;j<b;j++)edge(K,i,a+j);den(K);}for(int k=3;k<7;k++){Gr K(k);for(int i=0;i<k;i++)for(int j=0;j<i;j++)edge(K,i,j);den(K);}}
  while(el()<2*sec/3){int n=5+rng()%12;Gr G(n);for(int i=1;i<n;i++)edge(G,i,rng()%i);int k=1+rng()%(n);for(int i=0;i<k;i++){int a=rng()%n,b=rng()%n;if(a!=b&&!adj(G,a,b))edge(G,a,b);}if(rng()%3==0){// subdivide every edge once
        Gr S(n);for(int a=0;a<n;a++)for(int b:G[a])if(a<b){int v=S.size();S.push_back({});edge(S,a,v);edge(S,v,b);}G=S;}den(G);}
  // (c) one end and two ends: random graph, out-degree at most 3, breadth-first tree of the orientation
  long e1=0;double t1=0,t2=0;while(el()<sec){int n=8+rng()%16;Gr G(n);vector<vector<int>>O(n);int m=2*n+rng()%n;for(int i=0;i<m;i++){int a=rng()%n,b=rng()%n;if(rng()%2)b=(a+1+rng()%4)%n;if(a==b||adj(G,a,b)||O[a].size()>=3)continue;edge(G,a,b);O[a].push_back(b);}set<int>C;if(!cycles(G,C,4000000)||C.empty())continue;int g=*C.begin(),root=rng()%n;
    vector<int>d(n,-1),pa(n,-1),q={root};d[root]=0;for(size_t i=0;i<q.size();i++)for(int u:O[q[i]])if(d[u]<0){d[u]=d[q[i]]+1;pa[u]=q[i];q.push_back(u);}for(int z100:{146,176,206,266}){double z=z100/100.,W=0;map<int,double>L;for(int v:q)if(v!=root)W+=pow(z,-d[v]);if(W==0)continue;for(int v:q)for(int u:O[v])if(pa[u]!=v){int a=v,b=u,l=1;while(a!=b){if(d[a]<d[b])swap(a,b);a=pa[a];l++;}L[l]+=pow(z,-d[v]);}
      for(auto&x:L){int a=x.first,b=0;for(int c:C)if(c%2==0&&c<2*a)b++;double k1=K1U(z,a,b),k2=a/2>1&&g>4?K2U(z,z,a,b,g):1e300;e1++;t1=max(t1,x.second/W/k1);if(k2<1e200)t2=max(t2,x.second/W/k2);if(x.second>W*min(k1,k2)*(1+1e-9)){bad++;printf("TAG a %d b %d z %.2f L/W %.4f K1 %.4f K2 %.4f\n",a,b,z,x.second/W,k1,k2);}}}}
  printf("circumference tests %ld (longer than a: %ld, closure proper: %ld, with undecided lengths: %ld, given up: %ld)  density tests %ld (closest proved %.4f of %ld)  tag tests %ld (largest ratio one end %.4f two ends %.4f)  failures %ld\n",c1,c1n,c1s,c1u,gave,d1,close,d2,e1,t1,t2,bad);return bad?1:0;}
