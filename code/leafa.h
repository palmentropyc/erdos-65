// Verified leaf tests, see PROOF.md, Sections 3 to 5.
// Real numbers are handled as one-sided bounds in IEEE double precision: every sum, product, quotient and
// square root is followed by an outward factor 1 +- 2^-49, which exceeds the error of the operation and of the factor.
#pragma once
#include <vector>
#include <array>
#include <map>
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
static const double EPSU=1+0x1p-49,EPSD=1-0x1p-49;
static inline double up(double x){return x*EPSU;}
static inline double dn(double x){return x*EPSD;}
static inline double addU(double a,double b){return up(a+b);}
static inline double mulU(double a,double b){return up(a*b);}
static inline double divU(double a,double b){return up(a/b);}
static inline double addD(double a,double b){return dn(a+b);}
static inline double mulD(double a,double b){return dn(a*b);}
static inline double divD(double a,double b){return dn(a/b);}
static inline double subD(double a,double b){double r=a-b;return r>0?dn(r):r*EPSU;}  // lower bound of a-b
static inline double subU(double a,double b){double r=a-b;return r>0?up(r):r*EPSD;}  // upper bound of a-b
// x^(k/2), k = integer number of halves, upper / lower bounds, x >= 0
static double powU(double x,int k2){double r=1;for(int i=0;i<k2/2;i++)r=mulU(r,x);if(k2&1)r=mulU(r,up(sqrt(x)));return r;}
static double powD(double x,int k2){double r=1;for(int i=0;i<k2/2;i++)r=mulD(r,x);if(k2&1)r=mulD(r,dn(sqrt(x)));return r;}
static double expU(double t){double s=1,q=1;for(int i=1;i<=24;i++){q=divU(mulU(q,t),i);s=addU(s,q);}return addU(s,2*q);} // 0<=t<=8, remainder < 2*last term
// ---------------------------------------------------------------- spectrum state
// Block: if bv>0, at least one undecided length in [bu,bv] is a cycle length (bv<N). rho0U bounds the reciprocal sum of all undecided lengths in C,
// rhoU the reciprocal sum of those that remain when one length of the block is set aside. Without block both are equal.
struct Spec{int g,N;vector<char>st;double rhoU;vector<int>P;int bu=0,bv=0;double rho0U=0; // st: 0 absent 1 present 2 undecided, all c>=N undecided
  int S(int c)const{return c<g?0:c<N?st[c]:2;}
  bool inB(int c)const{return c>=bu&&c<=bv;}
  int A(int c)const{int s=S(c);return s==2&&c*(inB(c)?rho0U:rhoU)<EPSD?0:s;}};      // a length whose reciprocal exceeds the budget cannot occur
static bool mkSpec(Spec&s){while(true){s.P.clear();for(int c=s.g;c<s.N;c++)if(s.st[c]==1)s.P.push_back(c);double q=0;for(int c:s.P)q=addD(q,divD(1,c));s.rho0U=s.rhoU=subU(up(5.0/12),q);if(s.rhoU<0)return false;if(!s.bv)break;
    int n=0,l=0;for(int c=s.bu;c<=s.bv;c++){s.st[c]=s.A(c);if(s.st[c]==2)n++,l=c;}if(!n)return false;if(n>1){s.rhoU=subU(s.rho0U,divD(1,l));if(s.rhoU<0)return false;break;}s.st[l]=1;s.bu=s.bv=0;}
  for(int c=s.g;c<s.N;c++)s.st[c]=s.A(c); // lengths that no longer fit are absent
  while(s.N*s.rhoU<EPSD&&s.N<6002){s.st.push_back(0);s.N++;}return true;}
// ---------------------------------------------------------------- walk leaf
struct WPar{int h0,T4,a1,a2,B4,E1,MM,E2,E3;}; // T=T4/4, exponents a1/2,a2/2, B=T*B4/4, MM truncation; excluded unknown lengths:
// E1 bit e: h-e;  E3 bit e (e>=1): h+e;  E2 bit k (k>=1): 2h-2k
static const int HXA=1200;static double MA[HXA],fA[HXA];
struct PI_{double key,v,ic;};
static double knapU(vector<PI_>&it,double rho){double mass=0;for(auto&x:it)mass+=x.ic;double price=0;
  if(mass>rho){size_t n=it.size(),done=0;double left=rho;bool fin=false;while(done<n&&!fin){size_t k=min(n,done+32);partial_sort(it.begin()+done,it.begin()+k,it.end(),[](const PI_&a,const PI_&b){return a.key>b.key;});for(;done<k;done++){left-=it[done].ic;if(left<=0){price=it[done].key;fin=true;break;}}}}
  // for any price >= 0: sum over a set of cost <= rho of v is at most rho*price + sum (v - price*cost)^+
  double t=mulU(rho,price);for(auto&x:it){double q=mulD(price,x.ic);if(x.v>q)t=addU(t,subU(x.v,q));}return t;}
static double DAlow(double R){if(R>=1)return 0;if(R<=0.5){double e=max(0.0,subU(mulU(3,R),1));return mulD(dn(2.0/3),subD(1,mulU(e,e)));}return mulD(2*R*EPSD,subD(1,R));}
static double DBlow(double R){if(R>0.5)return 0;double e=max(0.0,subU(mulU(3,R),1));return mulD(dn(4.0/9),subD(1,mulU(2.5,mulU(e,e))));}
static bool admiss(int s,int d,int g){int u=(g-1)/2,dm=g/2+1;return (s==d&&d<dm&&d<=u)||s>=max(d,g-d);}
static vector<PI_> ITA;
// lower bound of the largest margin D - total (over the two modes) for M_h <= th M_{h-1}; positive: certified
static double stepMargin(const Spec&s,int h,double th){double res=-9;int g=s.g,dm=g/2+1;double p=MA[h-1],WD=mulD(th,p),R=divU(1,mulD(3,th));static vector<array<double,24>>w;w.resize(2*h+2);
  for(int mode=0;mode<2;mode++){double D=mode==0?DAlow(R):DBlow(R);if(D<=0)continue;int cm=mode==0?2*h-2:h;for(int c=g;c<=cm;c++)if(s.S(c))w[c].fill(0);
    auto add=[&](int c,int q,double v){if(q>=g)w[c][0]=addU(w[c][0],v);else for(int d=1;d<=dm;d++)if(admiss(q,d,g))w[c][d]=addU(w[c][d],v);};
    auto Q=[&](int k){return divU(MA[k],WD);};
    if(mode==0){for(int t=1;t<h;t++)for(int j=t;j<h;j++){int c=t+j;if(c<g||!s.S(c)||(t<j&&2*h-c<g))continue; // the two end pieces have different lengths h-t, h-j, so they close a cycle
      double a=mulU(fA[j],Q(h-j));if(t<j)a=2*min(min(a,mulU(fA[t],Q(h-t))),mulU(MA[t+h-j],mulU(Q(h-t),divU(fA[j],WD))));add(c,t+h-j,a);}}
    else for(int m=1;2*m<=h;m++)for(int t=1;t<=m;t++){double o=t<m?2:1,x=mulU(fA[m],Q(h-m)),y=mulU(fA[h-m],Q(m));if(t+m>=g&&s.S(t+m))w[t+m][0]=addU(w[t+m][0],(2*m==h&&t==m)?min(x,y):o*addU(x,y));if(2*m==h)continue; // central position: both descriptions are the same event
        int c=h-m+t;if(c>=g&&s.S(c)){if(t+m<h){double q=mulU(MA[t+m],mulU(Q(h-t),divU(fA[h-m],WD)));double q2=mulU(MA[t+m],mulU(divU(fA[h-t],WD),Q(h-m)));x=min(x,q2);y=min(y,q);}add(c,t+m,o*addU(x,y));}}
    double mg=9;for(int d=1;d<=dm&&mg>res;d++){double tot=0;ITA.clear();for(int c=g;c<=cm;c++){int q=s.S(c);if(!q)continue;double v=addU(w[c][0],w[c][d]);if(v<=0)continue;if(q==1)tot=addU(tot,v);else ITA.push_back({c*v,v,EPSD/c});}
      if(!ITA.empty())tot=addU(tot,knapU(ITA,s.rhoU));mg=min(mg,subD(D,tot));}
    res=max(res,mg);}
  return res;}
static bool stepOK(const Spec&s,int h,double th){return stepMargin(s,h,th)>0;}
// upper bounds MA[h] of M_h for h < h0; only the comparison at the final value th is needed for the proof, the root finding is a heuristic
static int preH=0; // MA, fA are known below preH for the current state
static void prefixA(const Spec&s,int h0,bool fresh=true){if(fresh)preH=0;if(preH==0){MA[0]=1;fA[0]=1;preH=1;}static double last[2]={0.6,0.6};
  for(int h=preH;h<h0;h++){double p=MA[h-1];if(s.S(2*h))MA[h]=p;else if(h<s.g)MA[h]=divU(p,3);else{double th=1,hi=1-1e-9,fh=stepMargin(s,h,hi);
      if(fh>0){double lo=1/3.,fl=stepMargin(s,h,lo);if(fl>0)hi=lo;else{int side=0;double g0=last[h&1];for(int k=0;k<30&&hi-lo>5e-5;k++){double c=k==0&&g0>lo&&g0<hi?g0:k==1?(fh>0&&hi<1-1e-6?max(lo+(hi-lo)*0.01,hi-0.02):min(hi-(hi-lo)*0.01,lo+0.02)):k>12?(lo+hi)/2:lo+(hi-lo)*(-fl)/(fh-fl)+(side>0?-2e-5:2e-5);c=min(max(c,lo+1e-5),hi-1e-5);double f=stepMargin(s,h,c);if(f>0){hi=c;fh=f;if(side==1)fl/=2;side=1;}else{lo=c;fl=f;if(side==-1)fh/=2;side=-1;}}}th=hi;last[h&1]=hi;}MA[h]=mulU(p,th);}
    fA[h]=min(MA[h],mulU(up(2.0/3),p));}preH=max(preH,h0);}
static bool DBG=false;static int HINT=0; // HINT: a value of h that is tested first (saves time in the search, no effect on the result)
static double WS=0,WZ=1;static int WH=0; // slack information; WZ = z^(1/8) of the last call of tailA (read by tests/test_large.cpp only)
static bool tailA(const Spec&s,const WPar&q0){ // needs prefixA(s,h0)
  int g=s.g,N=s.N,h0=q0.h0,E1=q0.E1,E2=q0.E2,E3=q0.E3,MM=q0.MM,k1=q0.a1,k2=q0.a2;if(MM>400||MM<40||MM<h0||2*h0>N+1||h0<4||k2<=4||k1<4||k2<k1||E1<0||E2<0||E3<0||E1>=(1<<30)||E2>=(1<<30)||E3>=(1<<30)||(E2&1)||(E3&1))return false;double T=q0.T4/4.0,B=T*q0.B4/4;if(T<h0||q0.B4<5)return false;double rho=s.rhoU,mu=MA[h0-1];WS=9;WH=0;
  int dm=g/2+1;if(E3&&N<62)return false;
  double wgt=2+2*__builtin_popcount(E2)+__builtin_popcount(E1);for(int e=1;e<30;e++)if(E3>>e&1)wgt=addU(wgt,divU(N,N-e));
  double tau=mulU(mulU(wgt,rho),divU(h0,h0-1));if(tau>8)return false;double p=divD(1,expU(tau));for(int c=2*h0;c<N;c++)if(c%2==0&&s.S(c)==1)p=mulD(p,subD(1,divU(2,c)));
  auto PhiU=[&](double U){if(U<=T)return 1.0;if(U<=B)return min(1.0,powU(divU(T,U),k1));return min(1.0,mulU(powU(divU(T,B),k1),powU(divU(B,U),k2)));};
  int A=(int)ceil(T/p*(1+1e-12))+1;double eps=-1;
  for(double e=1e-9;e<0.2;e*=1.3){double iv=divU(1,subD(1,e));double sum=0,mx=0,pw=1;for(int i=0;i<g-1;i++)pw=mulU(pw,iv);for(int a=g;a<N;a++,pw=mulU(pw,iv)){if(pw>1e30)break;int q=s.S(a);if(!q)continue;double v=mulU(a-1<h0?MA[a-1]:mu,pw);if(q==1)sum=addU(sum,v);else mx=max(mx,mulU(a,v));}
    if(!(pw<1e30))break;double pA=1,bb=iv;for(int k=A;k;k>>=1){if(k&1)pA=mulU(pA,bb);bb=mulU(bb,bb);if(!(pA<1e30))break;}mx=max(mx,mulU(mulU(A+1,mu),pA));if(addU(sum,mulU(rho,mx))<e*EPSD){eps=e;break;}}
  if(eps<0)return false;
  // z = w^8 with z^p (1-eps) >= 1, tested as w^(8k) (1-eps)^1024 >= 1, k <= 1024 p
  int kk=(int)floor(1024*p*EPSD);if(kk<1)return false;double w;{w=1+eps/(8*p)*1.002+1e-12;for(int tr=0;;tr++){double x=1,b=w;for(int k=8*kk;k;k>>=1){if(k&1)x=mulD(x,b);b=mulD(b,b);}double y=1;b=subD(1,eps);for(int k=1024;k;k>>=1){if(k&1)y=mulD(y,b);b=mulD(b,b);}if(mulD(x,y)>=1)break;if(tr>40)return false;w=1+(w-1)*1.01;}}WZ=w;
  int NW=8*max(MM,(int)ceil(T))+16;static vector<double>wu,wi;wu.assign(NW+1,1);wi.assign(NW+1,1);double iw=divU(1,w);for(int i=1;i<=NW;i++){wu[i]=mulU(wu[i-1],w);wi[i]=mulU(wi[i-1],iw);}
  auto zU=[&](double x){int i=(int)ceil(8*x*EPSU);if(i<0)i=0;return i<=NW?wu[i]:1e300;};      // upper bound of z^x
  auto zIU=[&](double x){if(x<=0)return 1.0;int i=(int)floor(8*x*EPSD);return wi[min(i,NW)];}; // upper bound of z^-x
  double f1=min(1.0,mulU(mulU(up(2.0/3),zU(1)),max(powU(addU(1,divU(1,T)),k1),powU(addU(1,divU(1,B-1)),k2))));
  static vector<double>nr,fr,fp,rt,F;nr.assign(MM+2,0);fr.assign(MM+2,0);fp.assign(MM+2,0);rt.assign(MM+2,0);F.assign(2*MM+2,0);
  static vector<double>sA,sB,top,un;static vector<array<double,24>>op,oB; // op[e+mm], oB[e]
  int Hs=N<=150?max(2*N+10,(int)(1.5*T)):max(2*h0,(int)(T+30));double PB=powU(divU(T,B),k1);
  // status of the lengths c in [lo,hi]: bit 0 some present, bit 1 some undecided, bit 2 some undecided that is not excluded
  auto win=[&](int lo,int hi,bool ex){int r=0;for(int c=max(lo,g);c<=hi;c++){int q=c<N?s.st[c]:2;if(q==1)r|=1;else if(q==2){r|=2;if(c<N||!ex)r|=4;}if(c>=N)break;}return r;};
  bool probe=HINT>(int)floor(T);for(int H1=probe?HINT:(int)floor(T)+1;;){int H2=H1<Hs?H1:(int)(H1*1.05);bool inf=H1>=8*N&&H1>=4*B&&H1>=2*MM&&H1>=N+400;
   again:; int mm=min(inf?MM:H2/2,MM);bool okH=true;double slH=9;
    double xa=inf?p:max(p,divD(T,H2));if(xa>1)xa=1;const int XG=H1<=T*1.05?1:max(1,(int)ceil(-log(xa)/0.15));double ynext=xa;
    for(int xi=0;xi<XG&&okH;xi++){double y1=ynext,y2=xi==XG-1?1.0:min(1.0,xa*pow(1/xa,(xi+1.0)/XG));if(y2<y1)y2=y1;ynext=y2;
    for(int m=1;m<=2*mm;m++)F[m]=m<h0?MA[m]:mulU(mulU(mu,PhiU(mulD(y1,m))),zIU(subD(mulD(y1,m),T)));
    double lo=max(T,mulD(H1,y1)),hi=max(T,mulU(H2,y2)),cz=max(0.0,subU(hi,T));double iPhi=inf?0:divU(1,hi<=B?powD(divD(T,hi),k1):mulD(powD(divD(T,B),k1),powD(divD(B,hi),k2)));
    auto rX=[&](double X,int m){double r=divU(addU(X,m),X);r=min(r,2*m<=H1?divU(H1,H1-m):2.0);r=min(r,2.0);if(!inf)r=min(r,divU(hi,X));if(lo>m)r=min(r,divU(lo,subD(lo,m)));return max(1.0,r);};
    for(int m=1;m<=mm;m++){int k=H1-m;double q;if(inf||H1>=2*h0||(H1==H2&&k>=h0))q=mulU(mulU(powU(rX(T,m),k1),powU(rX(B,m),k2-k1)),zU(inf?m:min((double)m,cz)));else{if(H1!=H2)return false;q=mulU(mulU(divU(MA[k],mu),iPhi),zU(cz));}rt[m]=q;
      double fm=m<h0?fA[m]:mulU(f1,F[m]),fk=k<h0&&!inf&&H1==H2?divU(fA[k],MA[k]):f1;if(k<h0&&!inf&&H1!=H2)fk=1;fp[m]=mulU(q,fk);nr[m]=mulU(fm,q);fr[m]=mulU(F[m],fp[m]);}
    // rt[m] >= M_{h-m}/M_h, fp[m] >= f(h-m)/M_h, nr[m] >= f(m) M_{h-m}/M_h, fr[m] >= M_m f(h-m)/M_h
    double R=divU(rt[1],3);
    double far=0;if(inf||H2/2>MM){int X=max(mm,(int)ceil(divU(B,y1)));double c0=mulU(mulU(8*f1,mu),mulU(powU(2,k2),zU(T)));if(!(c0<1e30))return false;double a=X>mm?up(up(X*(double)(X+1))/2):0;double b=divU(mulU(PB,powU(divU(B,y1),k2)),mulD(powD(X,k2-4),(k2-4)/2.0));far=mulU(c0,addU(a,b));}
    bool pass=false;double best=-9;static int pref=0;
    for(int mm_=0;mm_<2&&!(pass&&best>0.02);mm_++){int mode=mm_?1-pref:pref;
      if(mode==0){ // first edges different
        double D=DAlow(R);if(D<=0)continue;sA.assign(2*mm+1,0);top.assign(2*mm+1,0);op.assign(2*mm+1,array<double,24>{});
        // op[e+mm]: c=h-e with e=k-t; top[u]: c=2h-u; sA[c]: c=t+j
        static vector<char>st1;st1.assign(2*mm+1,0);for(int e=-mm+1;e<mm;e++){bool ex=e>=0?(e<30&&(E1>>e&1)):(-e<30&&(E3>>-e&1));st1[e+mm]=inf?(ex?0:1):win(H1-e,H2-e,ex);}
        for(int j=1;j<=mm;j++){double v=nr[j],v2=2*v;sA[2*j]=addU(sA[2*j],v);for(int t=1;t<j;t++)sA[t+j]=addU(sA[t+j],v2);double f=(H1==H2&&2*j==H1)?0:fr[j];top[2*j]=addU(top[2*j],f);for(int k=max(1,g-j);k<j;k++)top[k+j]=addU(top[k+j],2*f);}
        for(int k=1;k<=mm;k++)if(!(H1==H2&&2*k==H1))for(int t=1;t<=mm;t++){int e=k-t;if(!(st1[e+mm]&5))continue;double v=min(fr[k],nr[t]);if(t+k<H1)v=min(v,mulU(F[t+k],mulU(rt[t],fp[k])));v=2*v;auto&o=op[e+mm];if(t+k>=g)o[0]=addU(o[0],v);else for(int d=1;d<=dm;d++)if(admiss(t+k,d,g))o[d]=addU(o[d],v);}
        double cert=far;for(int c=g;c<N&&c<=2*mm;c++)if(s.st[c]==1)cert=addU(cert,sA[c]);
        static vector<PI_>base;base.clear();
        for(int u=2;u<=2*mm;u++){if(top[u]<=0)continue;bool ex=u%2==0&&u/2<30&&(E2>>(u/2)&1);int w1=inf?(ex?0:1):win(2*H1-u,2*H2-u,ex);if(w1&1)cert=addU(cert,top[u]);else if(w1&4){if(2*H1-u<=max(2*mm,H2+mm)){un.clear();cert=addU(cert,top[u]);}else base.push_back({(2.*H2-u)*top[u],top[u],EPSD/(2*H2-u)});}}
        double De=subD(D,cert);if(De<=0){best=max(best,De);continue;}
        // undecided lengths: sA alone for c <= H1-mm, joint with op for the windows h-e
        int cl=inf?2*mm:min(H2-mm,2*mm);for(int c=g;c<=cl;c++)if((c<N?s.st[c]:2)==2&&sA[c]>0)base.push_back({c*sA[c],sA[c],EPSD/c});
        bool all=true;double wst=9;for(int d=1;d<=dm&&all;d++){double tot=0;ITA=base;for(int e=-mm+1;e<mm;e++){int q=st1[e+mm];if(!q)continue;double o=addU(op[e+mm][0],op[e+mm][d]);if(q&1)tot=addU(tot,o);if(q&2){double v=0;if(H1-e<=2*mm)for(int c=max(g,H1-e);c<=min(2*mm,H2-e);c++)if((c<N?s.st[c]:2)==2)v=max(v,sA[c]);if((q&5)==4)v=addU(v,o);if(v>0)ITA.push_back({(H2-e)*v,v,EPSD/(H2-e)});}}
          tot=addU(tot,knapU(ITA,rho));double sl=subD(De,tot);wst=min(wst,sl);if(!(sl>0))all=false;}
        if(all&&wst>best)pref=0;best=max(best,wst);pass=pass||all;if(DBG)printf("   A D %.3f cert %.3f far %.3f slack %.3f",D,cert,far,wst);
      }else{ // first and last edges different
        double D=DBlow(R);if(D<=0)continue;sB.assign(2*mm+1,0);oB.assign(mm,array<double,24>{});static vector<char>st1;st1.assign(mm,0);for(int e=0;e<mm;e++){bool ex=e<30&&(E1>>e&1);st1[e]=inf?(ex?0:1):win(H1-e,H2-e,ex);}
        for(int m=1;m<=mm;m++){double v=addU(nr[m],fr[m]);bool ce=H1==H2&&2*m==H1;sB[2*m]=addU(sB[2*m],ce?min(nr[m],fr[m]):v);v*=2;for(int t=1;t<m;t++)sB[t+m]=addU(sB[t+m],v);
          if(!ce)for(int t=1;t<=m;t++){int e=m-t;if(!(st1[e]&5))continue;double x=nr[m],y=fr[m];if(t+m<H1){x=min(x,mulU(F[t+m],mulU(fp[t],rt[m])));y=min(y,mulU(F[t+m],mulU(rt[t],fp[m])));}double c=addU(x,y);if(t<m)c*=2;auto&o=oB[e];if(t+m>=g)o[0]=addU(o[0],c);else for(int d=1;d<=dm;d++)if(admiss(t+m,d,g))o[d]=addU(o[d],c);}}
        double cert=far;for(int c=g;c<N&&c<=2*mm;c++)if(s.st[c]==1)cert=addU(cert,sB[c]);double De=subD(D,cert);if(De<=0){best=max(best,De);continue;}
        static vector<PI_>base;base.clear();int cl=inf?2*mm:min(H2-mm,2*mm);for(int c=g;c<=cl;c++)if((c<N?s.st[c]:2)==2&&sB[c]>0)base.push_back({c*sB[c],sB[c],EPSD/c});
        bool all=true;double wst=9;for(int d=1;d<=dm&&all;d++){double tot=0;ITA=base;for(int e=0;e<mm;e++){int q=st1[e];if(!q)continue;double o=addU(oB[e][0],oB[e][d]);if(q&1)tot=addU(tot,o);if(q&2){double v=0;if(H1-e<=2*mm)for(int c=max(g,H1-e);c<=min(2*mm,H2-e);c++)if((c<N?s.st[c]:2)==2)v=max(v,sB[c]);if((q&5)==4)v=addU(v,o);if(v>0)ITA.push_back({(H2-e)*v,v,EPSD/(H2-e)});}}
          tot=addU(tot,knapU(ITA,rho));double sl=subD(De,tot);wst=min(wst,sl);if(!(sl>0))all=false;}
        if(all&&wst>best)pref=1;best=max(best,wst);pass=pass||all;if(DBG)printf("   B D %.3f cert %.3f far %.3f slack %.3f",D,cert,far,wst);}
    }if(DBG)puts("");
    okH=pass;slH=min(slH,best);
    }
    if(DBG)printf("  H %d-%d%s slack %.4f\n",H1,H2,inf?" inf":"",slH);
    if(inf&&!okH&&H1<120*N){inf=false;goto again;}
    if(slH<WS){WS=slH;WH=H1;}if(!okH){WH=H1;return false;}if(probe){probe=false;H1=(int)floor(T)+1;continue;}if(inf)return true;if(H1>=120*N)return false;H1=H2+1;}
}
// ---------------------------------------------------------------- density certificate (integers only)
namespace dens{
typedef unsigned long long ull;
struct State{vector<int>s;vector<ull>p;int v;ull m=0;}; // m: signature of (s,p), used to skip comparisons
struct Acc{vector<int>s;vector<ull>in,via;int v;};
static vector<char>inP;static int maxP;
static inline bool okc(int c){return c<=maxP&&inP[c];}
static inline ull pk(int a,int b,int d){if(a>b)swap(a,b);return ((ull)a<<37)|((ull)b<<10)|(ull)d;}
static inline void upk(ull c,int&a,int&b,int&d){a=c>>37;b=(c>>10)&((1<<27)-1);d=c&1023;}
static inline int L_(int m){return m>>12;}static inline int H_(int m){return m&4095;}static inline int Y_(int m){return (m>>12)-1-(m&4095);}
static bool two(const vector<int>&A,const vector<int>&B){for(int a:A)for(int b:B)if(!okc(2+H_(a)+H_(b)+abs(Y_(a)-Y_(b))))return false;return true;}
static bool three(const vector<ull>&A,const vector<int>&B){for(ull c:A){int a1,a2,d;upk(c,a1,a2,d);int y1=Y_(a1),y2=Y_(a2);if(y1==y2)continue;if(y1>y2)swap(y1,y2);for(int b:B){int z=Y_(b);if(y1<z&&!okc(3+H_(b)+y1+d+abs(y2-z)))return false;}}return true;}
static bool four(const vector<ull>&A,const vector<ull>&B){for(ull c:A){int a1,a2,d;upk(c,a1,a2,d);int y1=Y_(a1),y2=Y_(a2);for(ull e:B){int b1,b2,f;upk(e,b1,b2,f);int z1=Y_(b1),z2=Y_(b2);for(int r=0;r<2;r++){int l1=min(y1,z1),h1=max(y1,z1),l2=min(y2,z2),h2=max(y2,z2);if((h1<l2||h2<l1)&&!okc(4+d+f+h1-l1+h2-l2))return false;swap(z1,z2);}}}return true;}
static bool comp(const Acc&X,const State&C){return two(X.s,C.s)&&three(X.in,C.s)&&three(C.p,X.s)&&four(X.in,C.p)&&four(X.via,C.p);}
template<class T>static void uni(vector<T>&a){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}
static ull sig(const State&a){ull m=0;for(int x:a.s)m|=1ull<<((unsigned)x*2654435769u>>27);for(ull x:a.p)m|=1ull<<(32+(x*0x9E3779B97F4A7C15ull>>59));return m;}
static bool subs(const State&a,const State&b){return !(a.m&~b.m)&&a.s.size()<=b.s.size()&&a.p.size()<=b.p.size()&&includes(b.s.begin(),b.s.end(),a.s.begin(),a.s.end())&&includes(b.p.begin(),b.p.end(),a.p.begin(),a.p.end());}
struct Ent{State t,c;char fresh;}; // a state, the same state one step further from the root (heights plus 1), and whether it is new
// 0: every graph with all cycle lengths in P has cyclomatic number <= b/1000 (v-1);  1: rejected;  2: size limit
static int run(const vector<int>&P,int b,long LIM,size_t MAXS){maxP=P.back();if(maxP>500)return 2;inP.assign(maxP+1,0);for(int x:P)inP[x]=1;int nP=P.size();
  vector<State>ch;for(int x:P)ch.push_back({{x*4096},{},1000}); // the back edges that can start at v itself
  vector<Ent>T; // no member dominates another one
  auto shift=[](const State&x){State c;c.v=x.v;for(int m:x.s)c.s.push_back(m+1);for(ull q:x.p){int a1,a2,d;upk(q,a1,a2,d);c.p.push_back(pk(a1+1,a2+1,d));}uni(c.s);uni(c.p);return c;};
  // Rounds. An ordinary round forms the combinations with at least one new state. When there is no new state, a complete round forms all
  // combinations; the answer 0 is given only if everything that a complete round produces is dominated by a member of T.
  for(int it=1;it<3000;it++){bool any=it==1;for(auto&x:T)if(x.fresh)any=true;bool full=!any;
    stable_sort(T.begin(),T.end(),[](const Ent&a,const Ent&b){return a.fresh!=b.fresh?a.fresh>b.fresh:a.t.v>b.t.v;});int n=T.size(),nNew=0;while(nNew<n&&T[nNew].fresh)nNew++;vector<const State*>C;for(auto&x:T)C.push_back(&x.c);for(auto&x:ch)C.push_back(&x);
    map<pair<vector<int>,vector<ull>>,int>R;long cnt=0;int bad=0;
    auto add=[&](const Acc&X){int v=X.v-b;if(v<=0)return;pair<vector<int>,vector<ull>>k;for(int m:X.s)if(Y_(m)>=2)k.first.push_back(m);auto pp=[&](ull q){int a1,a2,d;upk(q,a1,a2,d);if(Y_(a1)>=2&&Y_(a2)>=2)k.second.push_back(q);};for(ull q:X.in)pp(q);for(ull q:X.via)pp(q);uni(k.first);uni(k.second);auto i=R.find(k);if(i==R.end())R[k]=v;else if(i->second<v)i->second=v;};
    // cand: the states (indices < n) and back edges starting at v (indices >= n, used at most once) after the last one used that are compatible with X
    auto rec=[&](auto&&self,const Acc&X,const vector<int>&cand,int depth,int last,int rep)->void{if(bad)return;if(++cnt>LIM){bad=2;return;}if(depth||it==1||full)add(X);
      for(size_t q=0;q<cand.size()&&!bad;q++){int i=cand[q];if(depth==0&&!full&&it>1&&i>=nNew)break;const State&c=*C[i];if(i==last&&rep>=6){bad=1;return;}
        Acc Y=X;Y.v+=c.v;for(int a:X.s)for(int e:c.s)Y.via.push_back(pk(a,e,H_(a)+H_(e)));Y.s.insert(Y.s.end(),c.s.begin(),c.s.end());Y.in.insert(Y.in.end(),c.p.begin(),c.p.end());uni(Y.s);uni(Y.in);uni(Y.via);
        vector<int>nc;for(size_t r=i<n?q:q+1;r<cand.size();r++)if(comp(Y,*C[cand[r]]))nc.push_back(cand[r]);self(self,Y,nc,depth+1,i,i==last?rep+1:1);}};
    {vector<int>cand(C.size());for(size_t i=0;i<C.size();i++)cand[i]=i;Acc e;e.v=0;rec(rec,e,cand,0,-1,0);if(bad)return bad;}
    vector<State>A;for(auto&x:R){State q{x.first.first,x.first.second,x.second};q.m=sig(q);bool d=false;for(auto&y:T)if(y.t.v>=q.v&&subs(y.t,q)){d=true;break;}if(!d){if(q.s.empty())return 1;A.push_back(q);}}
    if(full&&A.empty())return 0;
    // a complete order: with ties the result would depend on the sort of the C++ library, and so would the number of states
    sort(A.begin(),A.end(),[](const State&a,const State&b){if(a.v!=b.v)return a.v>b.v;size_t x=a.s.size()+a.p.size(),y=b.s.size()+b.p.size();if(x!=y)return x<y;return a.s!=b.s?a.s<b.s:a.p<b.p;});
    vector<State>K;for(auto&x:A){bool d=false;for(auto&y:K)if(subs(y,x)){d=true;break;}if(!d)K.push_back(x);}
    vector<Ent>U;for(auto&x:T){bool d=false;for(auto&y:K)if(y.v>=x.t.v&&subs(y,x.t)){d=true;break;}if(!d){U.push_back(std::move(x));U.back().fresh=0;}}
    for(auto&x:K)U.push_back({x,shift(x),1});if(U.size()>MAXS)return 2;T=std::move(U);}
  return 2;}
}
// ---------------------------------------------------------------- tag leaf
static vector<char>IL;static inline bool av(int c){return c>0&&c<(int)IL.size()&&IL[c];}
static bool rimTest(const vector<int>&A,int na,int a,int H){int m=A[na-1];if(H<=m+a-2)for(int i=0;i<na&&A[i]<=a;i++)for(int k=0;k<na;k++){int d=A[i]+A[k]-H;if(d>=2&&d%2==0)return true;}
  for(int i=0;i<na;i++)for(int k=i;k<na;k++){int x=A[i],y=A[k],r=x+y-H;if(r<A[0]||r>m||!av(r))continue;int lim=min(r,a),sa=0,tb=0;for(int q=1;q<lim&&!sa;q++){int z=H+2*q-x;if(z>m)break;if(av(z))sa=q;}if(!sa)continue;for(int q=1;q<lim&&!tb;q++){int z=H+2*q-y;if(z>m)break;if(av(z))tb=q;}if(tb&&sa+tb<lim)return true;}
  return false;}
// Test of Lemma 8. It is the additional test at girth 12 of V. Psykovsky, doi:10.5281/zenodo.25189121, Section 4.1 (function `cross` in
// Harmonic65.cs of his supplement), here for every girth. (c) 2026 Vasily Psykovsky; paper CC BY 4.0, supplement code Apache-2.0.
// This function was written from the text of the paper; no code was copied.
static bool attTest(const vector<int>&A,int na,int a,int H){int m=A[na-1];auto ok=[&](int c){return c<=m&&av(c);};struct Tr{int l,w,t;};vector<pair<int,int>>wt;
  for(int i=0;i<na;i++)for(int k=0;k<na;k++){int q=A[i]+A[k]-H;if(q<2||q%2)continue;int t=q/2,w=A[i]-t;if(w>=1&&w<H)wt.push_back({w,t});}
  for(auto&ds:wt)if(2*ds.first<=H&&ds.first<=a-2)return true; // k = 0
  for(auto&ds:wt){int d=ds.first,s=ds.second;if(2*d>H)continue;vector<Tr>L;for(auto&x:wt){int w=x.first,t=x.second;if(w<d||w>H-d)continue;for(int i=0;i<na;i++){int z=A[i]-w+d-s-t;if(z<=0||z%2)continue;int l=z/2;if(l<d&&l+w>d&&l+w<H&&ok(H-2*l-w+d+s+t))L.push_back({l,w,t});}}
    sort(L.begin(),L.end(),[](const Tr&x,const Tr&y){return x.l<y.l;});int n=L.size();vector<char>re(n,0);
    for(int i=0;i<n;i++){if(L[i].l<=a-2)re[i]=1;for(int k=0;k<i&&!re[i];k++)if(re[k]&&L[k].l<L[i].l&&L[i].l-L[k].l<=a-2){int r=L[k].l+L[k].w,r2=L[i].l+L[i].w,y=L[i].l-L[k].l+abs(r2-r)+L[i].t+L[k].t;if(ok(y)&&(r>=r2||ok(H+2*(L[i].t+L[k].t)-y)))re[i]=1;}
      if(re[i]&&d-L[i].l<=a-2)return true;}}
  return false;}
// circumference test with a_0 = P[j-1]: Q becomes the list of all lengths <= m that are present or undecided, such that no longer cycle can
// occur; fu: an undecided length that enlarged Q (for the search only). false: given up
static bool closure(const Spec&s,int j,vector<int>&Q,int*fu=nullptr,size_t mx=40){int a=s.P[j-1],m=a,f=0;Q.clear();IL.assign(a+1,0);for(int c=s.g;c<=a;c++){int q=s.A(c);if(!q)continue;if(q==2&&!f)f=c;Q.push_back(c);IL[c]=1;}
  while(true){int nx=0;for(int H=m+1;H<=max(m+a-2,2*m-s.g);H++){int q=s.A(H);if(!q)continue;if(rimTest(Q,Q.size(),a,H)&&(H<=m+a-2||attTest(Q,Q.size(),a,H))){nx=H;if(q==2&&!f)f=H;break;}}
    if(!nx)break;IL.resize(nx+1,0);for(int c=m+1;c<=nx;c++){int q=s.A(c);if(!q)continue;if(q==2&&!f)f=c;Q.push_back(c);IL[c]=1;}m=nx;if(Q.size()>mx||m>1000)return false;}
  if(fu)*fu=f;return true;}
// lower bound of 1/K_z(a,b): sum_{h=0}^{floor((a-3)/2)} z^h 3^{-min(b,h+1)}
static double iK1(double zD,int a,int b){double t=EPSD/3,q=0;double r=divD(zD,3);if(b==0)t=1;int H=(a-3)/2;for(int h=0;h<=H;h++){q=addD(q,t);if(q>1e200)return q;t=mulD(t,h+1<b?r:zD);}return q;}
// h -> h+1: factor z/3 while h+2<=b, i.e. min(b,h+2)=min(b,h+1)+1
static double K1U(double zD,int a,int b){return divU(1,iK1(zD,a,b));}
static double K2U(double zD,double zU_,int a,int b,int g){int sg=a/2,A0=(a-1)/2;double best=1e300;for(int w=1;w<sg&&2*w+2<g;w++){auto H=[&](int r){double t=0;for(int h=max(0,sg-w);h<=sg&&h<r;h++)t=addD(t,powD(zD,2*h));return t;};double sh=2*A0-a+1==0?1.0:divD(1,zU_);double D=min(H(sg+1),addD(H(A0),mulD(sh,H(a-1-A0))));if(D>0){double q=1;for(int i=0;i<b;i++)q=mulU(q,3);best=min(best,divU(q,D));}}return best;}
struct EvenCount{const Spec&s;vector<int>pe;int be=0;EvenCount(const Spec&t):s(t){for(int c:t.P)if(c%2==0)pe.push_back(c);if(t.bv)for(int c=t.bu;c<=t.bv&&!be;c++)if(c%2==0&&t.st[c]==2)be=c;} // be: least even length of the block
  int operator()(int a)const{int b=be&&be<2*a?1:0;for(int c:pe)if(c<2*a)b++;double r=s.rhoU;for(int c=2*a-2;c>=s.g;c-=2){if(s.A(c)!=2)continue;r=subU(r,EPSD/c);if(r<0)break;b++;}return b;}};
// total payment for tags when the first j lengths are paid jointly with density beta=bt/1000; returns lower bound of (3-z) - total
static double tagSlack(const Spec&s,int z100,int j,int bt){double zD=dn(z100/100.0),zUp=up(z100/100.0);int r=s.g/2;if(z100<=100||z100>=300||r<2)return -1;{double q=1;for(int i=0;i<r;i++)q=mulD(q,zD);if(q<3)return -1;}
  EvenCount bc(s);double tot=0;if(j>0){double be=up(bt/1000.0),q=subD(1,mulU(be,subU(1,divD(1,zUp))));if(q<=0)return -1;tot=divU(be,q);}
  for(size_t i=j;i<s.P.size();i++){int a=s.P[i],b=bc(a);tot=addU(tot,min(K1U(zD,a,b),K2U(zD,zUp,a,b,s.g)));}
  int a0=j>0?s.P[j-1]:0;if(s.bv){double w=0;for(int a=max(s.bu,a0+1);a<=s.bv;a++)if(s.st[a]==2){int b=bc(a);w=max(w,min(K1U(zD,a,b),K2U(zD,zUp,a,b,s.g)));}tot=addU(tot,w);} // the length of the block that is set aside
  double room=subD(dn(3-z100/100.0),tot);if(room<=0)return -1;double lim=divD(room,s.rhoU>1e-300?s.rhoU:1e-300);
  // undecided lengths: need a*K(a,b(a)) <= lim for all; explicit up to a0, then an estimate decreasing in a
  int kn=bc.pe.size()+(bc.be?1:0);double worst=0;
  for(int a=s.g;;a++){
    if(a%16==0){ // b(a) <= kn + 2 a q, q = rho/(1+rho);  K^{-1} >= 3^{-b} z^{(a-4)/2} if b <= (a-3)/2
      double q=divU(s.rhoU,1+s.rhoU*EPSD);double x=log(z100/100.0)/2-2*q*log(3.0)-1e-9; // rate, natural logs, margin 1e-9
      if(x>0&&a*x>1.001&&kn+2*a*q+1<=(a-4)/2.0&&0.5-2*q>1e-6){double lv=log((double)a)+2*log(z100/100.0)+kn*log(3.0)-a*x+1e-9;if(lv<log(lim)-1e-9){worst=max(worst,exp(lv)*1.0001);break;}}}
    if(a>4000)return -1;if(a<=a0||s.S(a)!=2||a*s.rhoU<EPSD)continue;double v=mulU(a,K1U(zD,a,bc(a)));if(v>=lim)return -1;worst=max(worst,v);}
  return subD(room,mulU(worst,s.rhoU));}
