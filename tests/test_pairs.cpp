// Direct test of the pair counting: for random graphs, start x with allowed first edges A, end y, length h, enumerate all pairs
// of paths, apply the meeting rule, and compare the probability of every class with its bound computed from the true M_h.
// Also tests the disagreement lower bounds on the tables that occur and on random tables.
#include <cstdio>
#include <vector>
#include <random>
#include <set>
#include <map>
#include <functional>
#include <algorithm>
#include <cmath>
using namespace std;typedef vector<vector<int>>Gr;static mt19937 rng(777);
static double DA(double R){double e=max(0.,3*R-1);return R<=.5?2./3*(1-e*e):R<1?2*R*(1-R):0;}
static double DBf(double R){double e=max(0.,3*R-1);return R<=.5?4./9*(1-2.5*e*e):0;}
static Gr rnd(int n,int d){for(;;){vector<int>st;for(int i=0;i<n;i++)for(int k=0;k<d+(int)(rng()%5==0);k++)st.push_back(i);if(st.size()%2)continue;for(int tr=0;tr<300;tr++){shuffle(st.begin(),st.end(),rng);set<pair<int,int>>E;for(size_t i=0;i<st.size();i+=2){int a=st[i],b=st[i+1];if(a==b)continue;E.insert({min(a,b),max(a,b)});}Gr G(n);for(auto&e:E){G[e.first].push_back(e.second);G[e.second].push_back(e.first);}bool ok=true;for(auto&v:G)if(v.size()<4)ok=false;if(ok)return G;}}}
static Gr Kab(int a,int b){Gr G(a+b);for(int i=0;i<a;i++)for(int j=0;j<b;j++){G[i].push_back(a+j);G[a+j].push_back(i);}return G;}
static Gr pg(int q){int n=q*q+q+1;vector<int>D=q==3?vector<int>{0,1,3,9}:vector<int>{0,1,4,14,16};Gr G(2*n);for(int i=0;i<n;i++)for(int d:D){int l=(i+d)%n;G[i].push_back(n+l);G[n+l].push_back(i);}return G;}
int main(int ac,char**av){int T=ac>1?atoi(av[1]):200;long ev=0,bad=0,pairs=0,tab=0;double tight=0,tD=9;
  // random tables: r rows, columns capped by R
  for(int i=0;i<200000;i++){int r=3+rng()%5,c=3+rng()%5;vector<vector<double>>p(r,vector<double>(c));double s=0;int mode=rng()%3;for(auto&v:p)for(double&x:v){x=mode==0?rng()%100:mode==1?(rng()%4==0?1+rng()%3:0):1+0.2*(rng()%100)/100.;s+=x;}if(s==0)continue;double x2=0,y2=0,p2=0,mx=0,my=0;for(int a=0;a<r;a++){double q=0;for(int b=0;b<c;b++){p[a][b]/=s;q+=p[a][b];p2+=p[a][b]*p[a][b];}x2+=q*q;mx=max(mx,q);}for(int b=0;b<c;b++){double q=0;for(int a=0;a<r;a++)q+=p[a][b];y2+=q*q;my=max(my,q);}
    double nu=3./r,eta=(3-nu)/2,R=max(max(mx/nu,my),1./3);tab++;if(R<1&&1-x2<eta*DA(R)-1e-12){bad++;printf("table A r %d R %.4f\n",r,R);}if(R<=.5&&1-x2-y2+p2<eta*DBf(R)-1e-12){bad++;printf("table B r %d R %.4f\n",r,R);}if(R<=.5)tD=min(tD,(1-x2-y2+p2)/(eta*DBf(R)));}
  for(int tr=0;tr<T;tr++){Gr G=tr%10==0?Kab(4,4+rng()%2):tr%10==1?pg(3):rnd(8+rng()%8,4);int n=G.size();int H=tr%10==1?7:8;
    vector<double>M(H+1,0);M[0]=1;struct P{vector<int>v;double w;};map<pair<int,int>,vector<P>>paths;int x0=rng()%n;long work=0;int girth=99;
    for(int s=0;s<n;s++){vector<int>d(n,-1),pa(n,-1),q={s};d[s]=0;for(size_t i=0;i<q.size();i++)for(int u:G[q[i]]){if(d[u]<0){d[u]=d[q[i]]+1;pa[u]=q[i];q.push_back(u);}else if(u!=pa[q[i]])girth=min(girth,d[u]+d[q[i]]+1);}}
    for(int x=0;x<n;x++){int dg=G[x].size();vector<vector<vector<double>>>p(H+1,vector<vector<double>>(n,vector<double>(dg,0)));vector<char>in(n,0);in[x]=1;vector<int>st={x};
      function<void(int,int,double)>go=[&](int h,int e,double w){int v=st.back();work++;p[h][v][e]+=w;if(x==x0)paths[{h,v}].push_back({st,w});if(h==H)return;double q=w/(G[v].size()-1);for(int u:G[v])if(!in[u]){in[u]=1;st.push_back(u);go(h+1,e,q);st.pop_back();in[u]=0;}};
      for(int e=0;e<dg;e++){int u=G[x][e];in[u]=1;st.push_back(u);go(1,e,1);st.pop_back();in[u]=0;}
      for(int h=1;h<=H;h++)for(int y=0;y<n;y++){double s=0;for(double q:p[h][y])s+=q;M[h]=max(M[h],s/dg);for(double q:p[h][y])M[h]=max(M[h],(s-q)/(dg-1));}}
    for(int rep=0;rep<30;rep++){int y=rng()%n,h=2+rng()%(H-1);if(y==x0)continue;auto it=paths.find({h,y});if(it==paths.end())continue;int drop=rng()%2?G[x0][rng()%G[x0].size()]:-1;int r=G[x0].size()-(drop>=0);vector<P>L;double W=0;for(auto&p:it->second)if(p.v[1]!=drop){L.push_back(p);W+=p.w/r;}if(L.size()>700||L.empty())continue;
      auto f=[&](int a){return min(M[a],(1-1./r)*M[a-1]);};map<pair<int,int>,double>A;map<array<int,3>,double>B;double dA=0,dB=0;map<int,double>fe,le;for(auto&p:L){fe[p.v[1]]+=p.w/r/W;le[p.v[h-1]]+=p.w/r/W;}
      double R=max(1./3,M[h-1]/(3*W));for(auto&q:fe)if(q.second>3./r*R+1e-9)bad++,printf("first edge bound\n");for(auto&q:le)if(q.second>R+1e-9)bad++,printf("last edge bound\n");
      for(auto&p:L)for(auto&q:L){pairs++;double w=p.w*q.w/(r*r*W*W);vector<int>pos(n,-1);for(int i=0;i<=h;i++)pos[q.v[i]]=i;bool fd=p.v[1]!=q.v[1],ld=p.v[h-1]!=q.v[h-1];
        if(fd){dA+=w;int bt=99,bi=0,bj=0;for(int i=1;i<=h;i++){int j=pos[p.v[i]];if(j>0&&min(i,j)<bt){bt=min(i,j);bi=i;bj=j;}}int t=min(bi,bj),j=max(bi,bj);if(t==h)A[{h,h}]+=w;else{set<int>u(p.v.begin(),p.v.begin()+bi+1);u.insert(q.v.begin(),q.v.begin()+bj+1);if((int)u.size()!=t+j||t+j<girth||j>h-1||(t<j&&2*h-t-j<girth)){bad++;printf("meeting rule A t %d j %d h %d\n",t,j,h);}A[{t,j}]+=w;}}
        if(fd&&ld){dB+=w;int bt=99,bk=0,bm=0;for(int i=1;i<h;i++){int j=pos[p.v[i]];if(j<=0||j>=h)continue;int a=min(i,h-i),b=min(j,h-j);if(min(a,b)<bt){bt=min(a,b);bk=((2*i<=h)==(2*j<=h))||2*i==h||2*j==h;bm=max(a,b);int c=bk?a+b:h-abs(a-b);/* cycle length */bool ok=true;(void)ok;if(c<girth){bad++;printf("meeting rule B\n");}}}B[{bt==99?99:bk,bt==99?0:bt,bm}]+=w;}}
      if(dA<(3-3./r)/2*DA(R)-1e-9||(R<=.5&&dB<(3-3./r)/2*DBf(R)-1e-9)){bad++;printf("disagreement bound r %d h %d R %.4f dA %.5f need %.5f dB %.5f need %.5f nfe %zu nle %zu\n",r,h,R,dA,(3-3./r)/2*DA(R),dB,(3-3./r)/2*DBf(R),fe.size(),le.size());}
      for(auto&q:A){int t=q.first.first,j=q.first.second;if(t==h)continue;ev++;double b=t==j?f(t)*M[h-t]/W:2*min(min(f(j)*M[h-j]/W,f(t)*M[h-t]/W),M[t+h-j]*M[h-t]*f(j)/(W*W));tight=max(tight,q.second/b);if(q.second>b*(1+1e-9)){bad++;printf("A bound t %d j %d h %d %.5f > %.5f\n",t,j,h,q.second,b);}}
      for(auto&q:B){int k=q.first[0],t=q.first[1],m=q.first[2];if(k==99)continue;ev++;double nr=f(m)*M[h-m]/W,fr=M[m]*f(h-m)/W,b;bool ce=2*m==h;if(ce&&t==m)b=min(nr,fr);else if(k==1)b=(t<m?2:1)*(nr+fr);else b=(t<m?2:1)*(t+m<h?min(nr,M[t+m]*M[h-m]*f(h-t)/(W*W))+min(fr,M[t+m]*M[h-t]*f(h-m)/(W*W)):nr+fr);tight=max(tight,q.second/b);if(q.second>b*(1+1e-9)){bad++;printf("B bound kind %d t %d m %d h %d %.5f > %.5f\n",k,t,m,h,q.second,b);}}}}
  printf("tables %ld (least ratio B %.4f) pairs %ld class bounds %ld largest probability/bound %.4f failures %ld\n",tab,tD,pairs,ev,tight,bad);return bad?1:0;}
