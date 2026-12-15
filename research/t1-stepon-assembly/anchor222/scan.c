/* Exact single-anchor scan over ALL anchors c<B (c=10 mod 144, S c).
   Reads rays.tsv, queries (B per line). Marks S on k-grid c=10+144k
   up to max B via ray enumeration (survives check exact), builds hash
   of query arm ball points (radius 48), scans every S anchor's two
   arm balls for hits. Output hits: B c anchor_side query_arm clock_a clock_q point
   anchor_side 0=L(c) 1=R(9c-1); query_arm 0=L(B) 1=R(9B-1). */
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
static ll gcd(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
/* modular inverse a mod m, gcd=1, m>1 */
static ll inv(ll a,ll m){ll b=m,u=1,v=0;while(b){ll t=a/b;a-=t*b;ll s=a;a=b;b=s;s=u-t*v;u=v;v=s;}return u<0?u+m:u;}
int main(int argc,char**argv){
  /* queries */
  FILE*q=fopen(argv[2],"r"); ll *Bs=NULL; int nq=0,cap=0; ll B,Bmax=0;
  while(fscanf(q,"%lld",&B)==1){if(nq==cap){cap=cap?cap*2:256;Bs=realloc(Bs,cap*8);}Bs[nq++]=B;if(B>Bmax)Bmax=B;}
  fclose(q);
  ll K=(Bmax-10)/144+1;
  unsigned char *inS=calloc(K,1);
  FILE*r=fopen(argv[1],"r"); ll n,s,b,d; ll marks=0;
  while(fscanf(r,"%lld %lld %lld %lld",&n,&s,&b,&d)==4){
    if(b>Bmax)continue;
    ll g=gcd(d,144); if((10-b)%g)continue;
    ll mm=144/g; ll rhs=((10-b)/g)%mm; if(rhs<0)rhs+=mm;
    ll t= mm>1? (rhs*inv((d/g)%mm,mm))%mm : 0;
    for(; b+d*t<=Bmax; t+=mm){
      ll c=b+d*t; if(c<10)continue;
      if(survives(n+s*t)){inS[(c-10)/144]=1;marks++;}
    }
  }
  fclose(r);
  ll nS=0; for(ll k=0;k<K;k++)nS+=inS[k];
  fprintf(stderr,"K=%lld S anchors=%lld marks=%lld\n",K,nS,marks);
  /* target hash: point -> list of (query,arm,clock) encoded int */
  ll hsize=1; while(hsize<nq*98*8)hsize*=2;
  ll *hkey=malloc(hsize*8); int *hhead=malloc(hsize*4);
  for(ll i=0;i<hsize;i++){hkey[i]=-1;hhead[i]=-1;}
  int maxent=nq*98; int *enext=malloc(maxent*4),*ecode=malloc(maxent*4); int ne=0;
  for(int qi=0;qi<nq;qi++)for(int arm=0;arm<2;arm++){
    ll x=arm?9*Bs[qi]-1:Bs[qi];
    for(int clk=0;clk<49;clk++){
      ll h=(x*2654435761LL)&(hsize-1);
      while(hkey[h]!=-1&&hkey[h]!=x)h=(h+1)&(hsize-1);
      if(hkey[h]==-1)hkey[h]=x;
      ecode[ne]=(qi*2+arm)*64+clk; enext[ne]=hhead[h]; hhead[h]=ne; ne++;
      x=T(x);
    }
  }
  /* scan anchors */
  for(ll k=0;k<K;k++){ if(!inS[k])continue; ll c=10+144*k;
    for(int side=0;side<2;side++){
      ll x=side?9*c-1:c;
      for(int clk=0;clk<49;clk++){
        ll h=(x*2654435761LL)&(hsize-1);
        while(hkey[h]!=-1&&hkey[h]!=x)h=(h+1)&(hsize-1);
        if(hkey[h]==x){
          for(int e=hhead[h];e>=0;e=enext[e]){
            int code=ecode[e]; int qclk=code%64; int qa=(code/64)%2; int qi=code/128;
            if(c<Bs[qi])printf("%lld %lld %d %d %d %d %lld\n",Bs[qi],c,side,qa,clk,qclk,x);
          }
        }
        x=T(x);
      }
    }
  }
  return 0;
}
