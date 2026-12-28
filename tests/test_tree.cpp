// The logic of the certificates: a random finite set C of cycle lengths with reciprocal sum <= 5/12 and least element g is followed through the
// tree. The leaf reached must be compatible with C, and the quantities used by the tag test must bound the true ones for C.
// usage: test_tree seconds cert1 cert2 ...
#include "leafa.h"
#include <random>
#include <set>
#include <string>
#include <ctime>
static mt19937 rng(8642);
struct Ln{char k;int a,b,c;size_t skip;};
int main(int ac,char**av){double sec=ac>1?atof(av[1]):20;long bad=0,sets=0,blocks=0,tags=0,walks=0,over=0;double r1=0;int nf=ac-2;if(nf<1)return 2;
  for(int fi=2;fi<ac;fi++){FILE*f=fopen(av[fi],"r");if(!f)return 2;char k[8],line[200];int g;if(fscanf(f,"%7s %d\n",k,&g)!=2)return 2;vector<Ln>T;while(fgets(line,200,f)){Ln l={line[0],0,0,0,0};sscanf(line+1,"%d %d %d",&l.a,&l.b,&l.c);T.push_back(l);}fclose(f);
    if(k[0]!='G'||T.back().k!='E')return 2;{vector<size_t>st;for(size_t i=T.size()-1;i-->0;){size_t e=i+1;if(T[i].k=='B'||T[i].k=='R'||T[i].k=='S'){if(st.size()<2)return 2;st.pop_back();T[i].skip=st.back();st.pop_back();}st.push_back(i);(void)e;}if(st.size()!=1)return 2;}
    clock_t t0=clock();while((clock()-t0)/1e6<sec/nf){ // skip: index of the second child
      set<int>C={g};double left=5./12-1./g;int mode=rng()%3;for(int tr=0;tr<200&&left>1e-6;tr++){double lo=max(g+1.,1/left);double q=mode==0?lo*(1+(rng()%1000)/300.):mode==1?lo+rng()%12:lo*exp((rng()%1000)/250.);int c=(int)ceil(q);if(rng()%2)c+=c&1;if(c>100000)break;if(1./c<=left-1e-12&&!C.count(c)){C.insert(c);left-=1./c;}if(rng()%25==0)break;}
      sets++;Spec s;s.g=g;s.N=g+1;s.st.assign(g+1,0);s.st[g]=1;size_t i=0;while(true){bool ok=mkSpec(s);const Ln&l=T[i];string why;if(!ok)why="state said to be impossible";
        if(!ok){bad++;printf("%s, girth %d line %zu\n",why.c_str(),g,i);break;}
        if(l.k=='B'){while(s.N<=l.a){s.st.push_back(2);s.N++;}bool in=C.count(l.a);s.st[l.a]=in;i=in?i+1:l.skip;continue;}
        if(l.k=='R'){while(s.N<=l.b){s.st.push_back(2);s.N++;}bool in=false;for(int c=l.a;c<=l.b;c++)if(s.st[c]==2&&C.count(c))in=true;if(in){s.bu=l.a;s.bv=l.b;i++;}else{for(int c=l.a;c<=l.b;c++)if(s.st[c]==2)s.st[c]=0;i=l.skip;}continue;}
        if(l.k=='S'){bool in=false;for(int c=s.bu;c<=l.a;c++)if(s.st[c]==2&&C.count(c))in=true;if(in){s.bv=l.a;i++;}else{for(int c=s.bu;c<=l.a;c++)if(s.st[c]==2)s.st[c]=0;s.bu=l.a+1;i=l.skip;}continue;}
        // leaf: compatible with C?
        bool fine=l.k!='X';if(l.k=='X')over++;for(int c:C)if(!s.A(c))fine=false;for(int c:s.P)if(!C.count(c))fine=false;double rest=0;int inb=0,big=0;for(int c:C)if(s.S(c)==2){rest+=1./c;if(s.bv&&s.inB(c)){inb++;big=c;}}if(s.bv){blocks++;if(!inb)fine=false;else rest-=1./big;}if(rest>s.rhoU+1e-12)fine=false;
        if(l.k=='W'){walks++;if(s.bv)fine=false;}
        if(l.k=='T'&&fine){tags++;EvenCount bc(s);double z=l.a/100.;int a0=l.b?s.P[l.b-1]:0;double tot=0;for(int a:C){int b=0;for(int c:C)if(c%2==0&&c<2*a)b++;if(bc(a)<b)fine=false;if(a>a0&&a<3000)tot+=min(K1U(z,a,b),K2U(z,z,a,b,g));}
          if(l.b){double be=l.c/1000.;tot+=be/(1-be*(1-1/z));vector<int>Q;if(!closure(s,l.b,Q))fine=false;for(int c:C)if(c<=a0&&!binary_search(Q.begin(),Q.end(),c))fine=false;}
          r1=max(r1,tot/(3-z));if(tot>=3-z)fine=false;}
        if(!fine){bad++;printf("leaf not compatible, girth %d line %zu, C:",g,i);for(int c:C)printf(" %d",c);puts("");}break;}}}
  printf("sets of lengths %ld: tag leaves %ld, walk leaves %ld, leaves with a block %ld, over budget %ld, largest payment/(3-z) %.4f, failures %ld\n",sets,tags,walks,blocks,over,r1,bad);return bad?1:0;}
