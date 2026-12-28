// Search for a certificate: a binary tree over "length c is / is not a cycle length" whose leaves pass the verified tests of leafa.h
#include "leafa.h"
#include <ctime>
#include <string>
static double ZL[80];static int NZ=0;static int ZMIN=146;static void initz(){if(NZ)return;for(int z=ZMIN;z<293;z+=z<170?4:6){ZL[NZ++]=z/100.0;}}
static double K1r(int iz,int a,int b);static double K1i(int iz,int a,int b){static vector<float>tb(80*2400*40,0);if(a>=2400||b>=40)return K1r(iz,a,b);float&x=tb[((size_t)iz*2400+a)*40+b];if(x==0)x=K1r(iz,a,b);return x;}
static double K1r(int iz,int a,int b){double z=ZL[iz];int H=(a-3)/2;if(b>H+1)b=H+1;double q=z/3,s=(1-pow(q,b))/(3-z);if(H>=b)s+=(exp(min((H+1)*log(z)-b*1.0986122886681098,600.0))-pow(q,b))/(z-1);return 1/s;}
static double K2r(double z,int a,int b,int g);static double K2f(double z,int a,int b,int g){static vector<float>tb(300*2400,0);int iz=lround(z*100);if(a>=2400||iz>=300)return K2r(z,a,b,g);float&x=tb[iz*2400+a];if(x==0)x=K2r(z,a,0,g);return x*pow(3.0,b);}
static double K2r(double z,int a,int b,int g){int s=a/2,A0=(a-1)/2;double best=1e9;for(int w=1;w<s&&2*w+2<g;w++){auto H=[&](int r){double t=0;for(int h=max(0,s-w);h<=s&&h<r;h++)t+=pow(z,h);return t;};double D=min(H(s+1),H(A0)+pow(z,2*A0-a+1)*H(a-1-A0));if(D>0)best=min(best,pow(3.0,b)/D);}return best;}
struct Bc{int good=1000000,bad=0,bad2=0;};static map<vector<int>,Bc>DC;static long f3n=0,f3l=0,misT=0;
static long big=0,bigok=0,LM1=100000,LM2=10000;static double TR[3];static long NR[3];static void tryD(const vector<int>&P,int b,Bc&c,int N){if(b>=c.good)return;if(b>c.bad){f3n++;clock_t q0=clock();int r=dens::run(P,b,LM1,LM2);if(getenv("DL")){double e=(clock()-q0)/1e6;TR[r]+=e;NR[r]++;if(e>0.2){fprintf(stderr,"SLOW %.2f b %d r %d:",e,b,r);for(int x:P)fprintf(stderr," %d",x);fputs("\n",stderr);}}if(r==0){c.good=b;return;}c.bad=b;if(r==2)f3l++;else c.bad2=max(c.bad2,b);}
  if(N<0&&b>c.bad2){big++;int r=dens::run(P,b,1000000,6000);if(r==0){c.good=b;bigok++;}else c.bad2=b;if(getenv("DL")){fprintf(stderr,"LARGE N %d b %d r %d:",N,b,r);for(int x:P)fprintf(stderr," %d",x);fputs("\n",stderr);}}}
static double TC[4];struct TL{int z,j,b,block;};
static size_t MXP=26;
static bool tagLeaf(const Spec&s,TL&res){initz();int g=s.g,N=s.N;double rho=s.rhoU;res.block=0;const auto&P=s.P;int np=P.size();const int amax=2000;
  int be=0;if(s.bv)for(int c=s.bu;c<=s.bv&&!be;c++)if(c%2==0&&s.st[c]==2)be=c;
  // number of even lengths below 2a that can occur: prefix sums and two pointers
  int top=2*(max(amax,N+100)+200);static vector<int>ev;static vector<double>ps;static vector<int>cnt,pv;ev.clear();ps.assign(1,0);for(int c=g+(g&1);c<top;c+=2)if(s.A(c)==2){ev.push_back(c);ps.push_back(ps.back()+1.0/c);}cnt.assign(top/2+1,0);pv.assign(top/2+1,0);{size_t k=0,lo=0;int pk=0;size_t ip=0;for(int a=1;2*a<=top;a++){while(ip<P.size()&&P[ip]<2*a){pk+=P[ip]%2==0;ip++;}while(k<ev.size()&&ev[k]<2*a){k++;while(ps[k]-ps[lo]>rho+1e-15)lo++;}cnt[a]=pk+(int)(k-lo)+(be&&be<2*a?1:0);}}
  auto bk=[&](int a){return 2*a<=top?cnt[a]:cnt[top/2];};
  vector<int>bp(np);for(int i=0;i<np;i++)bp[i]=bk(P[i]);vector<pair<int,int>>un,bl;if(s.bv)for(int a=s.bu;a<=s.bv;a++)if(s.st[a]==2)bl.push_back({a,bk(a)});
  for(int a=g;a<N;a++)if(s.S(a)==2&&a*rho>=EPSD)un.push_back({a,bk(a)});int step=1;for(int a=N;a<max(amax,N+100);a+=step){if(s.A(a)==2)un.push_back({a,bk(a)});step=1+(a-N)/10;}
  clock_t c0=clock();vector<int>fu(np+1,0),good(np+1,1);vector<vector<int>>ext(np+1);for(int j=1;j<=np;j++)good[j]=closure(s,j,ext[j],&fu[j],MXP)&&ext[j].size()<=MXP;
  TC[0]+=(clock()-c0)/1e6;c0=clock();vector<double>need(np+1,-1),nz(np+1,0);int ns=un.size();static vector<double>sup;
  for(int iz=0;iz<NZ;iz++){double z=ZL[iz],lim=(3-z)/max(rho,1e-12);{bool no=false;int m=P.empty()?0:P.back(),k=0;for(int i=0;i<ns&&k<6;i++)if(un[i].first>m){k++;if(un[i].first*K1i(iz,un[i].first,un[i].second)>=lim){no=true;break;}}if(no)continue;}sup.assign(ns+1,0);int lo=0;for(int i=ns-1;i>=0;i--){sup[i]=max(sup[i+1],un[i].first*K1i(iz,un[i].first,un[i].second));if(sup[i]>=lim){lo=i+1;break;}}
    double suf=0;int q0=ns;for(int j=np;j>=0;j--){if(j<np)suf+=min(K1i(iz,P[j],bp[j]),K2f(z,P[j],bp[j],g));int a0=j?P[j-1]:0;while(q0>0&&un[q0-1].first>a0)q0--;if(q0<lo)break;double S=3-z-sup[q0]*rho-suf;if(S<=0){if(suf>=3-z)break;continue;}double w=0;for(auto&x:bl)if(x.first>a0)w=max(w,min(K1i(iz,x.first,x.second),K2f(z,x.first,x.second,g)));
      double q=S-w-1e-5;if(q<=0)continue;int z1=(int)lround(z*100);if(j==0){if(tagSlack(s,z1,0,0)>0){res={z1,0,0,0};return true;}misT++;continue;}double be=q/(1+q*(1-1/z));if(be>need[j]){need[j]=be;nz[j]=z1;}}}
  TC[1]+=(clock()-c0)/1e6;vector<int>ord;for(int j=1;j<=np;j++)if(need[j]>0)ord.push_back(j);
  sort(ord.begin(),ord.end(),[&](int x,int y){size_t a=good[x]?ext[x].size():999,b=good[y]?ext[y].size():999;return a<b||(a==b&&need[x]>need[y]);});
  for(int pass=0;pass<(N>=800&&!s.bv?2:1);pass++){vector<int>*prev=nullptr;for(int j:ord){if(!good[j])continue;auto&P1=ext[j];if(pass){if(prev&&*prev==P1)continue;prev=&P1;}int b=min(1500,(int)floor(need[j]*1000));if(b<100)continue;auto&c=DC[P1];tryD(P1,b,c,pass?-1:1);
    if(b>=c.good){if(tagSlack(s,nz[j],j,c.good)>0){res={(int)nz[j],j,c.good,0};return true;}misT++;}}}
  // suggest a branching length that would unblock a prefix; the prefix must have a chance: test the density of its present part
  if(!s.bv)for(int j:ord)if(fu[j]){int b=min(1500,(int)floor(need[j]*1000));if(b<100)continue;vector<int>Q(P.begin(),P.begin()+j);if(Q.size()>MXP)continue;auto&c=DC[Q];tryD(Q,b,c,1);if(b>=c.good&&(!res.block||fu[j]<res.block))res.block=fu[j];}
  return false;}
static double wlow=0;
struct Cf{int hi,E,MM,T8,a1,a2,B4;};static vector<Cf>cs[2];
static const int EP[7][3]={{0,0,0},{1,0,0},{0,2,0},{1,2,0},{7,6,6},{31,30,30},{1023,1022,1022}};static const double ER[7]={1,1,1,1,0.15,0.08,0.02};
static void initc(){for(int MM:{120,360})for(int E=0;E<7;E++)for(int T8:{4,6,8})for(auto a:vector<array<int,2>>{{5,6},{4,6},{6,8}})cs[0].push_back({0,E,MM,T8,a[0],a[1],8});for(int hi=0;hi<3;hi++)for(int E:{6,5,4,3,0})for(int B4:{6,8})for(int T8:{4,6})for(auto a:vector<array<int,2>>{{5,6},{4,5}})cs[1].push_back({hi,E,120,T8,a[0],a[1],B4});}
static long callNo=0;static double tPre=0;
static long nTry=0,nFailTry=0;static double tFail=0;
static bool walkLeaf(const Spec&s,WPar&o){int hm=(s.N+1)/2;vector<int>hs;if(hm<=55)hs={hm};else{hs={min(hm,85),min(hm,130),min(hm,190)};while(hs.size()>1&&hs[hs.size()-1]==hs[hs.size()-2])hs.pop_back();}
  // parameter sets are kept in order of their (decaying) success counts
  static vector<double>sc[2];auto&cf=cs[hm>55];auto&S=sc[hm>55];if(S.empty())S.assign(cf.size(),0);clock_t a0=clock();long n0=nTry;int cur=-1;HINT=0;double top=-9;int cnt=0;
  vector<int>od(cf.size());for(size_t i=0;i<od.size();i++)od[i]=i;stable_sort(od.begin(),od.end(),[&](int x,int y){return S[x]>S[y];});
  ++callNo;int lim=s.N>=2500||callNo%(s.N>=500?8:40)==0?1000:hm>55?6:8;if(hm>55){ // the best sets for every h0 first
    vector<int>o2,used(cf.size(),0);for(int h=(int)hs.size()-1;h>=0;h--){int k=0;for(int q:od)if(cf[q].hi==h&&s.rhoU<=ER[cf[q].E]&&k<4){o2.push_back(q);used[q]=1;k++;}}for(int q:od)if(!used[q])o2.push_back(q);od=o2;}
  for(int q:od){Cf c=cf[q];int hi=c.hi;if(hi>=(int)hs.size()||s.rhoU>ER[c.E])continue;if(cur!=hi){clock_t p0=clock();prefixA(s,hs[hi],cur<0);tPre+=(clock()-p0)/1e6;cur=hi;HINT=0;}
    WPar w={hs[hi],hs[hi]*c.T8,c.a1,c.a2,c.B4,EP[c.E][0],max(c.MM,hs[hi]+5),EP[c.E][1],EP[c.E][2]};if(w.T4<4*w.h0)w.T4=4*w.h0;nTry++;bool ok=tailA(s,w);if(WH)HINT=WH;cnt++;top=max(top,WH?WS:-9);
    if(ok&&WS>0.002){o=w;for(double&x:S)x*=0.99;S[q]+=1;HINT=0;return true;}if(cnt>=lim)break;}
  HINT=0;nFailTry+=nTry-n0;tFail+=(clock()-a0)/1e6;return false;}
static FILE*out=nullptr;static long nodes=0,wl=0,tl=0,failn=0,wc=0,bl=0;static double wt=0,tt=0;static int PROBE=0,NMAX=6000;static clock_t t0;static double donew=0,lastp=0,est=0;
static void pr(const Spec&s,const char*t){fprintf(stderr,"%s N=%d rho %.5f:",t,s.N,s.rhoU);for(int c:s.P)fprintf(stderr," %d",c);fprintf(stderr," | und");for(int c=s.g;c<s.N;c++)if(s.A(c)==2)fprintf(stderr," %d",c);fputs("\n",stderr);}
static void fin(double w,const Spec&s){if(PROBE){est+=1/w;return;}donew+=w;double t=(clock()-t0)/1e6;if(t>lastp+20){lastp=t;fprintf(stderr,"# t %.0f progress %.6f nodes %ld (tries %ld, of these in failed calls %ld, time %.1f, prefix %.1f) W %ld T %ld fail %ld wtime %.1f wc %ld ttime %.1f f3 %ld lim %ld (large %ld, proved %ld) mis %ld lists %zu ",t,donew,nodes,nTry,nFailTry,tFail,tPre,wl,tl,failn,wt,wc,tt,f3n,f3l,big,bigok,misT,DC.size());pr(s,"at");if(getenv("DL"))fprintf(stderr,"density: ok %ld %.1f s, bad %ld %.1f s, limit %ld %.1f s; closure %.1f need %.1f\n",NR[0],TR[0],NR[1],TR[1],NR[2],TR[2],TC[0],TC[1]);}}
static vector<string>RS;static size_t rp=0; // lines of an earlier, unfinished run
static double GROW=1.3,WMAX=24;static double wd[64];static long rn=0,rok=0,sp=0;static int lastT=0;
static void go(Spec s,double w,int lastW){nodes++;lastT=0;if(!mkSpec(s)){if(rp<RS.size())rp++;if(out)fprintf(out,"X\n");fin(w,s);lastT=1;return;}
  if(rp<RS.size()){string l=RS[rp++];if(l[0]=='T'||l[0]=='W'){fprintf(out,"%s\n",l.c_str());l[0]=='T'?tl++:wl++;fin(w,s);lastT=1;return;}
    if(l[0]=='B'||l[0]=='R'){int c=atoi(l.c_str()+2),v=c;if(l[0]=='R')v=atoi(strchr(l.c_str()+2,' '));
      while(s.N<=v){s.st.push_back(2);s.N++;}fprintf(out,"%s\n",l.c_str());Spec q=s;if(l[0]=='B')q.st[c]=1;else{q.bu=c;q.bv=v;}go(q,w/2,lastW);for(int x=c;x<=v;x++)if(s.st[x]==2)s.st[x]=0;go(s,w/2,lastW);return;}
    if(l[0]=='S'){int m=atoi(l.c_str()+2);fprintf(out,"%s\n",l.c_str());Spec q=s;q.bv=m;go(q,w/2,lastW);for(int x=s.bu;x<=m;x++)if(s.st[x]==2)s.st[x]=0;s.bu=m+1;go(s,w/2,lastW);return;}}
  TL r;clock_t a=clock();bool k=tagLeaf(s,r);tt+=(clock()-a)/1e6;if(k){tl++;if(out)fprintf(out,"T %d %d %d\n",r.z,r.j,r.b);fin(w,s);lastT=1;return;}
  if(s.bv){vector<int>u;for(int c=s.bu;c<=s.bv;c++)if(s.st[c]==2)u.push_back(c);int m=u[u.size()/2-1];sp++;if(out)fprintf(out,"S %d\n",m);if(PROBE){if(rand()&1)s.bv=m;else{for(int x=s.bu;x<=m;x++)if(s.st[x]==2)s.st[x]=0;s.bu=m+1;}go(s,w/2,lastW);return;}
    Spec q=s;q.bv=m;go(q,w/2,lastW);for(int x=s.bu;x<=m;x++)if(s.st[x]==2)s.st[x]=0;s.bu=m+1;go(s,w/2,lastW);lastT=0;return;}
  static double sr=1;static long sk=0;if(s.N>=lastW*(s.N>260?1.5:1.15)&&(s.N>=2500||sr>0.05||++sk%(sr>0.005?5:25)==0)){a=clock();WPar o;bool q=walkLeaf(s,o);wt+=(clock()-a)/1e6;wc++;sr=0.98*sr+(q?0.02:0);if(q){wl++;if(out)fprintf(out,"W %d %d %d %d %d %d %d %d %d\n",o.h0,o.T4,o.a1,o.a2,o.B4,o.E1,o.MM,o.E2,o.E3);fin(w,s);return;}lastW=s.N;}
  if(s.N>=NMAX){failn++;if(failn<20)pr(s,"FAIL");if(out)fprintf(out,"F\n");fin(w,s);return;}
  int c=0;if(r.block){c=r.block;bl++;}else{for(int q=s.g+1;q<s.N;q++)if(s.A(q)==2){c=q;break;}if(!c)c=s.N;}
  int np=min(63,(int)s.P.size());if(wd[np]==0)wd[np]=1;int wi=max(1,(int)wd[np]),v=c+wi-1;if(v>=NMAX)v=NMAX-1;if(v<c)v=c;
  while(s.N<=v){s.st.push_back(2);s.N++;}{int n=0;for(int x=c;x<=v;x++)n+=s.A(x)==2;if(n<2)v=c;}
  if(PROBE){if(rand()&1){if(v>c)s.bu=c,s.bv=v;else s.st[c]=1;}else for(int x=c;x<=v;x++)if(s.st[x]==2)s.st[x]=0;go(s,w/2,lastW);return;}
  if(out)v>c?fprintf(out,"R %d %d\n",c,v):fprintf(out,"B %d\n",c);Spec q=s;if(v>c)q.bu=c,q.bv=v;else q.st[c]=1;go(q,w/2,lastW);if(v>c)rn++;if(lastT){if(v>c)rok++;wd[np]=min(GROW*max(wd[np],1.0),WMAX);}else wd[np]=max(1.0,wd[np]*0.7);
  for(int x=c;x<=v;x++)if(s.st[x]==2)s.st[x]=0;go(s,w/2,lastW);lastT=0;}
int main(int ac,char**av){t0=clock();initc();if(getenv("MXQ"))MXP=atoi(getenv("MXQ"));if(getenv("LM1"))LM1=atol(getenv("LM1"));if(getenv("LM2"))LM2=atol(getenv("LM2"));if(getenv("GROW"))GROW=atof(getenv("GROW"));if(getenv("WMAX"))WMAX=atof(getenv("WMAX"));int g=atoi(av[1]);{int r=g/2;ZMIN=101;while(pow(ZMIN/100.,r)<3.0000001)ZMIN++;if(getenv("ZM"))ZMIN=atoi(getenv("ZM"));}double sec=atof(av[3]);PROBE=sec>0;Spec s;s.g=g;s.N=g+1;s.st.assign(g+1,0);s.st[g]=1;{char*e=getenv("ST");if(e){char b[2000];strcpy(b,e);for(char*q=strtok(b," ");q;q=strtok(nullptr," ")){int c=atoi(q);while(s.N<=c){s.st.push_back(0);s.N++;}s.st[c]=1;}}}
  if(PROBE){srand(atoi(av[2]));double tot=0,mx=0;for(int i=1;;i++){est=0;go(s,1,0);tot+=est;mx=max(mx,est);double t=(clock()-t0)/1e6;if(t>sec){printf("g %d probes %d est leaves %.3g max %.3g fail %ld W %ld T %ld nodes %ld wtime %.1f ttime %.1f f3 %ld lim %ld (large %ld, proved %ld) mis %ld lists %zu\n",g,i,tot/i,mx,failn,wl,tl,nodes,wt,tt,f3n,f3l,misT,DC.size());return 0;}}}
  if(ac>4){FILE*f=fopen(av[4],"r");char b[300];string all;size_t n;while(f&&(n=fread(b,1,300,f))>0)all.append(b,n);if(f)fclose(f);size_t p=all.find('\n');while(p!=string::npos){size_t q=all.find('\n',p+1);if(q==string::npos)break;RS.push_back(all.substr(p+1,q-p-1));p=q;}fprintf(stderr,"# resume with %zu lines\n",RS.size());}
  out=fopen(av[2],"w");fprintf(out,"G %d\n",g);go(s,1,0);fprintf(out,"E\n");fclose(out);fprintf(stderr,"DONE g %d ranges %ld ok %ld splits %ld nodes %ld W %ld T %ld fail %ld block %ld time %.1f wtime %.1f ttime %.1f lists %zu mis %ld\n",g,rn,rok,sp,nodes,wl,tl,failn,bl,(clock()-t0)/1e6,wt,tt,DC.size(),misT);return failn?2:0;}
