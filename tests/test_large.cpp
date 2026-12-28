// Test of Section 3.3 (the bound for all large h) and of Section 3.4 with explicit sets of cycle lengths.
// For walk leaves of the certificates a finite set C of lengths compatible with the state is chosen. For this C the inequalities
// (3.6), (3.7) of Section 3.2 are evaluated directly for every h <= H: all classes, no ranges of h, no truncation, no weights for undecided
// lengths, and not with the functions of leafa.h. This gives numbers m_h. By the Claim of Section 3.3 they must satisfy m_h <= F_h, and by
// Section 3.4 there must be an eps with sum over a in C of m_{a-1} (1-eps)^(-(a-1)) < eps.
// usage: test_large SAMPLES_PER_CERTIFICATE certificate...
#include "leafa.h"
#include <random>
static mt19937 rng(20261228);static const int H=260;
static double D1(double R){if(R>=1)return 0;if(R>0.5)return 2*R*(1-R);double e=max(0.0,3*R-1);return 2.0/3*(1-e*e);}
static double D2(double R){if(R>0.5)return 0;double e=max(0.0,3*R-1);return 4.0/9*(1-2.5*e*e);}
struct Cl{double a,b;int s;}; // probability <= min(a/W, b/W^2) (b<0: only the first), s = length of the path of the product bound
static vector<char> inC;static vector<double>m,f;
static bool admits(int s,int d,int g){return s>=g||s==d||(s>=d&&s>=g-d);}
static bool below(const vector<Cl>&L,double W,double D,int g){if(D<=0)return false;double base=0;vector<double>sm(g+1,0);for(auto&c:L){double v=c.a/W;if(c.b>=0)v=min(v,c.b/W/W);if(c.s>=g)base+=v;else sm[c.s]+=v;}
  for(int d=1;d<=g;d++){double t=base;for(int s=1;s<g;s++)if(sm[s]>0&&admits(s,d,g))t+=sm[s];if(t>=D)return false;}return true;}
static void recursion(int g,const vector<int>&C){m.assign(H+1,1);f.assign(H+1,1);
  for(int h=1;h<=H;h++){double p=m[h-1];if(inC[2*h])m[h]=p;else if(h<g)m[h]=p/3;else{
      vector<Cl>A,B;for(int c:C){if(c>2*h-2)break;for(int t=max(1,c-h+1);2*t<=c;t++){int j=c-t;if(t==j)A.push_back({f[t]*m[h-t],-1,g});else if(2*h-c>=g)A.push_back({2*min(f[j]*m[h-j],f[t]*m[h-t]),2*m[t+h-j]*m[h-t]*f[j],t+h-j});}}
      for(int q=1;2*q<=h;q++)for(int t=1;t<=q;t++){double mu=t<q?2:1;
        if(inC[t+q]){if(2*q==h&&t==q)B.push_back({f[q]*m[h-q],-1,g});else{B.push_back({mu*(f[q]*m[h-q]+m[q]*f[h-q]),-1,g});}}
        if(2*q<h&&inC[h-q+t]){B.push_back({mu*f[q]*m[h-q],mu*m[t+q]*m[h-q]*f[h-t],t+q});B.push_back({mu*m[q]*f[h-q],mu*m[t+q]*m[h-t]*f[h-q],t+q});}}
      auto ok=[&](double th){double W=th*p,R=1/(3*th);return below(A,W,D1(R),g)||below(B,W,D2(R),g);};
      double lo=1.0/3,hi=1;if(!ok(hi*(1-1e-12)))m[h]=p;else{for(int k=0;k<34;k++){double c=(lo+hi)/2;if(ok(c))hi=c;else lo=c;}m[h]=hi*p;}}
    f[h]=min(m[h],2.0/3*p);}}
int main(int ac,char**av){if(ac<3)return 2;int want=atoi(av[1]);long sets=0,bad=0,steps=0,exact=0;double big=0,worst=0;
  for(int a=2;a<ac;a++){FILE*fi=fopen(av[a],"r");char k[8];int g;if(!fi||fscanf(fi,"%7s %d",k,&g)!=2){puts("file");return 1;}
    // all walk leaves with their states
    Spec s0;s0.g=g;s0.N=g;s0.st.assign(g,0);if(k[0]=='G'){s0.st.push_back(1);s0.N++;}vector<Spec>stk={s0};vector<pair<Spec,WPar>>L;long seenW=0;
    while(!stk.empty()){Spec s=stk.back();stk.pop_back();bool nn=mkSpec(s);char t[8];if(fscanf(fi,"%7s",t)!=1)return 1;
      if(t[0]=='B'||t[0]=='R'){int u,v;if(fscanf(fi,"%d",&u)!=1)return 1;v=u;if(t[0]=='R'&&fscanf(fi,"%d",&v)!=1)return 1;while(s.N<=v){s.st.push_back(2);s.N++;}Spec q=s;for(int c=u;c<=v;c++)q.st[c]=q.st[c]==1;if(t[0]=='B')s.st[u]=1;else{s.bu=u;s.bv=v;}stk.push_back(q);stk.push_back(s);}
      else if(t[0]=='S'){int x;if(fscanf(fi,"%d",&x)!=1)return 1;Spec q=s;for(int c=s.bu;c<=x;c++)q.st[c]=q.st[c]==1;q.bu=x+1;s.bv=x;stk.push_back(q);stk.push_back(s);}
      else if(t[0]=='T'){int x;for(int i=0;i<3;i++)if(fscanf(fi,"%d",&x)!=1)return 1;}
      else if(t[0]=='W'){WPar q;if(fscanf(fi,"%d %d %d %d %d %d %d %d %d",&q.h0,&q.T4,&q.a1,&q.a2,&q.B4,&q.E1,&q.MM,&q.E2,&q.E3)!=9||!nn)return 1;seenW++;if((int)L.size()<want)L.push_back({s,q});else{long r=rng()%seenW;if(r<want)L[r]={s,q};}}}
    fclose(fi);
    for(auto&x:L){Spec&s=x.first;WPar&q=x.second;prefixA(s,q.h0);if(!tailA(s,q)){puts("leaf not accepted");return 1;}double z=pow(WZ,8),T=q.T4/4.0,Bq=T*q.B4/4,mu=MA[q.h0-1];vector<double>MAc(MA,MA+q.h0);
      for(int rep=0;rep<8;rep++){inC.assign(4*H+4,0);double left=5.0/12;for(int c:s.P){inC[min(c,4*H)]=1;left-=1.0/c;}
        // choice of the undecided lengths that belong to C
        auto put=[&](int c){if(c<g||c>H+1||inC[c]||s.A(c)!=2||1.0/c>left)return;inC[c]=1;left-=1.0/c;};
        int hs=q.h0+rng()%120,mode=rep;
        if(mode==0)for(int c=g;c<=H+1;c++)put(c);
        else if(mode==1)for(int c=2*q.h0;c<=H+1;c+=2)put(c);
        else if(mode==2)for(int r=0;r<60;r++){put(hs-r);put(hs+r);}
        else if(mode==3)for(int r=0;r<60;r++){put(2*hs-2*r);put(hs-r);}
        else if(mode==4)for(int c=hs;c<=H+1;c++)put(c);
        else if(mode==5){for(int c=g;c<=H+1;c++)if(rng()%3==0)put(c);}
        else if(mode==6){for(int c=g+(g&1);c<=H+1;c+=2)put(c);}
        else for(int r=0;r<400;r++)put(g+rng()%(H+2-g));
        vector<int>C;for(int c=g;c<=4*H;c++)if(inC[c])C.push_back(c);recursion(g,C);sets++;
        for(int h=1;h<q.h0;h++){steps++;if(m[h]>MAc[h]*(1+1e-9)){bad++;printf("prefix h %d %.4e %.4e\n",h,m[h],MAc[h]);}}
        double ph=1;auto in=[&](int c){return c>=0&&c<=4*H&&inC[c];};
        for(int h=q.h0;h<=H;h++){bool b=in(2*h);for(int e=0;e<30;e++){if((q.E1>>e&1)&&h-e>=s.N&&in(h-e))b=true;if(e&&(q.E3>>e&1)&&h+e>=s.N&&in(h+e))b=true;if(e&&(q.E2>>e&1)&&2*h-2*e>=s.N&&in(2*h-2*e))b=true;}
          if(b)ph*=1-1.0/h;double U=h*ph,Phi=U<=T?1:U<=Bq?pow(T/U,q.a1/2.0):pow(T/Bq,q.a1/2.0)*pow(Bq/U,q.a2/2.0),F=mu*Phi*pow(z,-max(0.0,U-T));steps++;big=max(big,m[h]/F);if(m[h]>F*(1+1e-9)){bad++;if(bad<20)printf("girth %d h %d m %.4e F %.4e mode %d\n",g,h,m[h],F,mode);}}
        double bst=9;for(double e=1e-9;e<0.3;e*=1.2){double S=0;for(int c:C)if(c<=H+1)S+=m[c-1]*pow(1-e,-(c-1));bst=min(bst,S/e);}
        bool full=C.back()<=H+1;if(full){exact++;worst=max(worst,bst);if(bst>=1){bad++;printf("no eps: girth %d mode %d %.4f\n",g,mode,bst);}}}}
  }
  printf("sets %ld steps %ld largest m_h/F_h %.4f; sets with all lengths <= %d: %ld, largest min sum/eps %.4f; failures %ld\n",sets,steps,big,H+1,exact,worst,bad);return bad?1:0;}
