// Checker A: reads a certificate and verifies every leaf with leafa.h
#include "leafa.h"
#include <set>
#include <ctime>
static void die(const char*m,const Spec*s=nullptr){printf("REJECTED: %s",m);if(s)for(int c:s->P)printf(" %d",c);puts("");exit(1);}
int main(int ac,char**av){if(ac<2)die("usage");FILE*f=fopen(av[1],"r");if(!f)die("file");char k[8];int g;if(fscanf(f,"%7s %d",k,&g)!=2||(k[0]!='G'&&k[0]!='A')||g<5)die("header");
  Spec s0;s0.g=g;s0.N=g;s0.st.assign(g,0);if(k[0]=='G'){s0.st.push_back(1);s0.N++;}vector<Spec>stk={s0};long nr=0;long nw=0,nt=0,nb=0,nx=0;map<vector<int>,int>seen;double least=9;char k0=k[0];bool V=ac>2;
  while(!stk.empty()){Spec s=stk.back();stk.pop_back();bool nonneg=mkSpec(s);char t[8];if(fscanf(f,"%7s",t)!=1)die("certificate ends early",&s);
    if(t[0]=='X'){if(nonneg)die("budget not exceeded",&s);nx++;}
    else if(t[0]=='B'||t[0]=='R'){int u,v;if(fscanf(f,"%d",&u)!=1||u<g||u>100000)die("branch",&s);v=u;if(t[0]=='R'&&(fscanf(f,"%d",&v)!=1||v<=u||v>100000))die("range",&s);if(s.bv||!nonneg)die("branch in a block",&s);
      while(s.N<=v){s.st.push_back(2);s.N++;}Spec q=s;for(int c=u;c<=v;c++)q.st[c]=q.st[c]==1?1:0;if(t[0]=='B'){if(s.st[u]!=2)die("branch on a decided length",&s);s.st[u]=1;}else{s.bu=u;s.bv=v;}stk.push_back(q);stk.push_back(s);nb++;}
    else if(t[0]=='S'){int m;if(fscanf(f,"%d",&m)!=1||!s.bv||!nonneg||m<s.bu||m>=s.bv)die("split",&s);Spec q=s;for(int c=s.bu;c<=m;c++)q.st[c]=q.st[c]==1?1:0;q.bu=m+1;s.bv=m;stk.push_back(q);stk.push_back(s);nr++;}
    else if(t[0]=='T'){int z,j,b;if(fscanf(f,"%d %d %d",&z,&j,&b)!=3||j<0||b<0||j>(int)s.P.size()||!nonneg)die("tag numbers",&s);if(j>0){vector<int>P1;if(!closure(s,j,P1))die("closure",&s);auto i=seen.find(P1);if(i==seen.end()||b<i->second){if(dens::run(P1,b,30000000,60000)!=0)die("density",&s);seen[P1]=b;}}if(!(tagSlack(s,z,j,b)>0))die("tag",&s);nt++;}
    else if(t[0]=='W'){WPar q;if(fscanf(f,"%d %d %d %d %d %d %d %d %d",&q.h0,&q.T4,&q.a1,&q.a2,&q.B4,&q.E1,&q.MM,&q.E2,&q.E3)!=9||!nonneg||s.bv||q.h0<4||q.h0>=HXA)die("walk numbers",&s);prefixA(s,q.h0);if(!tailA(s,q))die("walk",&s);least=min(least,WS);if(V)printf("%.5f\n",WS);nw++;}
    else die("unknown line",&s);}
  char t[8];if(fscanf(f,"%7s",t)!=1||t[0]!='E'||fscanf(f,"%7s",t)==1)die("trailing data");
  printf("ACCEPTED %c %d branches %ld splits %ld tag %ld walk %ld over budget %ld density lists %zu least walk slack %.2e time %.1f\n",k0,g,nb,nr,nt,nw,nx,seen.size(),least,clock()/1e6);}
