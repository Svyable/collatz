/* Front3 exact scan engine (computational, finite; no Collatz claim).
   Modes: hits48 | hits CAP | cap | cand FILE | all10.
   Model: anchors c = 10 mod 144 with S(c) from the ray table
   (survives = no drop below source in bit_length+1 checks),
   c < B strict, join = radius-cap shortcut balls intersect.
   See REPORT.md / front3.py for exact labels and assertions. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
static ll T(ll n){return n%2==0?n/2:(3*n+1)/2;}
static int survives(ll n){
  ll x=n; int bits=0; for(ll v=n;v;v>>=1)bits++;
  for(int i=0;i<bits+1;i++){ if(x>0&&x<n)return 0; x=T(x);} return 1;
}
static ll *Bs; static int nq; static ll Bmax;
static unsigned char *inS; static ll Kgrid;
static ll *anchors; static ll nanch;
/* hash point -> entry list */
static ll *hkey; static int *hhead; static ll hsize;
static int *enext; static int *ecode; static int ne, ecap;
static void hash_init(int maxent){
  hsize=1; while(hsize<maxent*8)hsize*=2;
  hkey=malloc(hsize*8); hhead=malloc(hsize*4);
  for(ll i=0;i<hsize;i++){hkey[i]=-1;hhead[i]=-1;}
  ecap=maxent; enext=malloc(ecap*4); ecode=malloc(ecap*4); ne=0;
}
static void hash_add(ll x,int code){
  ll h=(x*2654435761LL)&(hsize-1);
  while(hkey[h]!=-1&&hkey[h]!=x)h=(h+1)&(hsize-1);
  if(hkey[h]==-1)hkey[h]=x;
  ecode[ne]=code; enext[ne]=hhead[h]; hhead[h]=ne; ne++;
}
static int hash_find(ll x){
  ll h=(x*2654435761LL)&(hsize-1);
  while(hkey[h]!=-1&&hkey[h]!=x)h=(h+1)&(hsize-1);
  return hkey[h]==x?hhead[h]:-1;
}
int main(int argc,char**argv){
  /* argv: rays queries mode [candfile] */
  FILE*q=fopen(argv[2],"r"); ll B; nq=0; int capq=0; Bmax=0;
  while(fscanf(q,"%lld",&B)==1){ if(nq==capq){capq=capq?capq*2:256;Bs=realloc(Bs,capq*8);} Bs[nq++]=B; if(B>Bmax)Bmax=B; }
  fclose(q);
  Kgrid=(Bmax-10)/144+1;
  inS=calloc(Kgrid,1);
  FILE*r=fopen(argv[1],"r"); ll n,s,b,d;
  while(fscanf(r,"%lld %lld %lld %lld",&n,&s,&b,&d)==4){
    if(b>Bmax)continue;
    for(ll t=0;;t++){ ll c=b+d*t; if(c>Bmax)break; if(survives(n+s*t))inS[(c-10)/144]=1; }
  }
  fclose(r);
  anchors=malloc(Kgrid*8); nanch=0;
  for(ll k=0;k<Kgrid;k++)if(inS[k])anchors[nanch++]=10+144*k;
  fprintf(stderr,"queries=%d Bmax=%lld S_anchors=%lld\n",nq,Bmax,nanch);
  const char*mode=argv[3];
  if(!strcmp(mode,"hits48")||!strcmp(mode,"hits")){
    int CAP=!strcmp(mode,"hits")?atoi(argv[4]):48;
    hash_init(nq*2*(CAP+1));
    for(int qi=0;qi<nq;qi++)for(int arm=0;arm<2;arm++){
      ll x=arm?9*Bs[qi]-1:Bs[qi];
      for(int clk=0;clk<=CAP;clk++){ hash_add(x,(qi*2+arm)*512+clk); x=T(x); }
    }
    for(ll ai=0;ai<nanch;ai++){ ll c=anchors[ai];
      for(int side=0;side<2;side++){ ll x=side?9*c-1:c;
        for(int clk=0;clk<=CAP;clk++){
          int e=hash_find(x);
          for(;e>=0;e=enext[e]){ int code=ecode[e]; int qclk=code%512; int qa=(code/512)%2; int qi=code/1024;
            if(c<Bs[qi])printf("%lld %lld %d %d %d %d %lld\n",Bs[qi],c,side,qa,clk,qclk,x); }
          x=T(x);
        }
      }
    }
  } else if(!strcmp(mode,"cap")){
    int CAP=320;
    hash_init(nq*2*(CAP+1));
    for(int qi=0;qi<nq;qi++)for(int arm=0;arm<2;arm++){
      ll x=arm?9*Bs[qi]-1:Bs[qi]; ll seen[400]; int ns=0;
      for(int clk=0;clk<=CAP;clk++){
        int dup=0; for(int i=0;i<ns;i++)if(seen[i]==x)dup=1;
        if(!dup){ seen[ns++]=x; hash_add(x,(qi*2+arm)*512+clk); }
        x=T(x);
      }
    }
    /* aggregates per qi,arm */
    static int bestcap[512][2], bestcap2[512][2];
    static ll bestc[512][2], bestc2[512][2];
    static int bestside[512][2],bestca[512][2],bestcq[512][2],bestside2[512][2],bestca2[512][2],bestcq2[512][2];
    static ll bestpt[512][2],bestpt2[512][2];
    static ll cnt[512][2][8]; static ll cntS[512][8]; static int bestSingle[512]; static ll bestSingleC[512];
    int caps[8]={48,56,64,80,96,128,192,320};
    for(int i=0;i<nq;i++){bestSingle[i]=9999;for(int a=0;a<2;a++){bestcap[i][a]=9999;bestcap2[i][a]=9999;}}
    static short cur[512][2][2], cur2[512][2][2];
    static int curca[512][2][2],curcq[512][2][2]; static ll curpt[512][2][2];
    static int curca2[512][2][2],curcq2[512][2][2]; static ll curpt2[512][2][2];
    for(ll ai=0;ai<nanch;ai++){ ll c=anchors[ai];
      int touched[512]; int nt=0; static char ist[512];
      for(int side=0;side<2;side++){ ll x=side?9*c-1:c; int seen1=-1;
        for(int clk=0;clk<=CAP;clk++){
          int e=hash_find(x);
          for(;e>=0;e=enext[e]){ int code=ecode[e]; int qclk=code%512; int qa=(code/512)%2; int qi=code/1024;
            if(c>=Bs[qi])continue;
            if(!ist[qi]){ist[qi]=1;touched[nt++]=qi;
              for(int a=0;a<2;a++)for(int sd=0;sd<2;sd++){cur[qi][a][sd]=9999;cur2[qi][a][sd]=9999;}}
            int cp=clk>qclk?clk:qclk;
            if(cp<cur[qi][qa][side]){cur[qi][qa][side]=cp;curca[qi][qa][side]=clk;curcq[qi][qa][side]=qclk;curpt[qi][qa][side]=x;}
            if(x>2&&cp<cur2[qi][qa][side]){cur2[qi][qa][side]=cp;curca2[qi][qa][side]=clk;curcq2[qi][qa][side]=qclk;curpt2[qi][qa][side]=x;}
          }
          if(x==1){ if(seen1<0)seen1=clk; else if(clk>=seen1+1)break; }
          x=T(x);
        }
      }
      for(int ti=0;ti<nt;ti++){ int qi=touched[ti]; ist[qi]=0;
        for(int a=0;a<2;a++){
          int bb=9999,bb2=9999;
          for(int sd=0;sd<2;sd++){
            if(cur[qi][a][sd]<bb)bb=cur[qi][a][sd];
            if(cur2[qi][a][sd]<bb2)bb2=cur2[qi][a][sd];
            if(cur[qi][a][sd]<bestcap[qi][a]){bestcap[qi][a]=cur[qi][a][sd];bestc[qi][a]=c;bestside[qi][a]=sd;bestca[qi][a]=curca[qi][a][sd];bestcq[qi][a]=curcq[qi][a][sd];bestpt[qi][a]=curpt[qi][a][sd];}
            if(cur2[qi][a][sd]<bestcap2[qi][a]){bestcap2[qi][a]=cur2[qi][a][sd];bestc2[qi][a]=c;bestside2[qi][a]=sd;bestca2[qi][a]=curca2[qi][a][sd];bestcq2[qi][a]=curcq2[qi][a][sd];bestpt2[qi][a]=curpt2[qi][a][sd];}
          }
          for(int ci=0;ci<8;ci++)if(bb<=caps[ci])cnt[qi][a][ci]++;
          (void)bb2;
        }
        int sg=9999;
        for(int sd=0;sd<2;sd++){ int v=cur[qi][0][sd]>cur[qi][1][1-sd]?cur[qi][0][sd]:cur[qi][1][1-sd]; if(v<sg)sg=v; }
        for(int ci=0;ci<8;ci++)if(sg<=caps[ci])cntS[qi][ci]++;
        if(sg<bestSingle[qi]){bestSingle[qi]=sg;bestSingleC[qi]=c;}
      }
    }
    for(int qi=0;qi<nq;qi++){
      printf("Q %lld single_bestcap %d c %lld counts_single",Bs[qi],bestSingle[qi],bestSingleC[qi]);
      for(int ci=0;ci<8;ci++)printf(" %d:%lld",caps[ci],cntS[qi][ci]);
      printf("\n");
      for(int a=0;a<2;a++){
        printf("Q %lld arm %d bestcap %d c %lld side %d clkA %d clkQ %d pt %lld bestcap_gt2 %d c2 %lld side2 %d clkA2 %d clkQ2 %d pt2 %lld counts",
          Bs[qi],a,bestcap[qi][a],bestc[qi][a],bestside[qi][a],bestca[qi][a],bestcq[qi][a],bestpt[qi][a],
          bestcap2[qi][a],bestc2[qi][a],bestside2[qi][a],bestca2[qi][a],bestcq2[qi][a],bestpt2[qi][a]);
        for(int ci=0;ci<8;ci++)printf(" %d:%lld",caps[ci],cnt[qi][a][ci]);
        printf("\n");
      }
    }
  } else if(!strcmp(mode,"cand")){
    hash_init(nq*2*49);
    for(int qi=0;qi<nq;qi++)for(int arm=0;arm<2;arm++){
      ll x=arm?9*Bs[qi]-1:Bs[qi];
      for(int clk=0;clk<49;clk++){ hash_add(x,(qi*2+arm)*64+clk); x=T(x); }
    }
    FILE*cf=fopen(argv[4],"r"); ll c,aux; char kind[32];
    while(fscanf(cf,"%lld %31s %lld",&c,kind,&aux)==3){
      if(aux>=0){ if(aux%144!=10||aux>Bmax||!inS[(aux-10)/144])continue; }
      for(int side=0;side<2;side++){ ll x=side?9*c-1:c;
        for(int clk=0;clk<49;clk++){
          int e=hash_find(x);
          for(;e>=0;e=enext[e]){ int code=ecode[e]; int qclk=code%64; int qa=(code/64)%2; int qi=code/128;
            printf("%lld %s %lld %d %d %d %d %lld\n",c,kind,Bs[qi],side,qa,clk,qclk,x); }
          x=T(x);
        }
      }
    }
    fclose(cf);

  } else if(!strcmp(mode,"all10")){
    hash_init(nq*2*49);
    for(int qi=0;qi<nq;qi++)for(int arm=0;arm<2;arm++){
      ll x=arm?9*Bs[qi]-1:Bs[qi];
      for(int clk=0;clk<49;clk++){ hash_add(x,(qi*2+arm)*64+clk); x=T(x); }
    }
    static ll cntA[512][2]; static ll minc[512][2];
    for(int i=0;i<nq;i++)for(int a=0;a<2;a++)minc[i][a]=-1;
    for(ll c=10;c<Bmax;c+=144){
      static char hit[512][2]; int touched[1024]; int nt=0;
      for(int side=0;side<2;side++){ ll x=side?9*c-1:c; int seen1=-1;
        for(int clk=0;clk<49;clk++){
          int e=hash_find(x);
          for(;e>=0;e=enext[e]){ int code=ecode[e]; int qa=(code/64)%2; int qi=code/128;
            if(c<Bs[qi]&&!hit[qi][qa]){hit[qi][qa]=1;touched[nt++]=qi*2+qa; if(qa==1)printf("RHIT %lld %lld %d %d %d %lld\n",Bs[qi],c,side,clk,code%64,x);} }
          if(x==1){ if(seen1<0)seen1=clk; else if(clk>=seen1+1)break; }
          x=T(x);
        }
      }
      for(int i=0;i<nt;i++){int qi=touched[i]/2,qa=touched[i]%2;hit[qi][qa]=0;cntA[qi][qa]++;if(minc[qi][qa]<0)minc[qi][qa]=c;}
    }
    for(int qi=0;qi<nq;qi++)printf("Q %lld all10_L %lld minc_L %lld all10_R %lld minc_R %lld\n",Bs[qi],cntA[qi][0],minc[qi][0],cntA[qi][1],minc[qi][1]);
  }
  return 0;
}
