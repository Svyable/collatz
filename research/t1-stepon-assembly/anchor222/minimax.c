/* Anchor minimax, alternating join/paid model (exact integer).
   Input: graph bin from gen + queries file (one B per line).
   Output per query: B cost count anchor1 anchor2 ...  (cost=-1 if none)
   Model: endpoints are arms (c, 9c-1) of S anchors c=10 mod 144 in
   universe; join edge = radius-48 shortcut balls intersect; paid edge
   crosses an anchor pair, licensed only if c < B (strict); path must
   alternate join/paid (no free clock reset through an endpoint);
   cost = max anchor on path (minimax, not sum), tie-break #anchors. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static long long *anchors,*pvals,*off;
static int *ep_pts,*flat;
static long long NA,NP;
static long long T(long long n){return n%2==0?n/2:(3*n+1)/2;}
/* hash point value -> id */
static long long *hkey; static int *hval; static long long hsize;
static int lookup(long long p){
  long long h=(p*2654435761LL)&(hsize-1);
  while(hkey[h]!=-1){ if(hkey[h]==p) return hval[h]; h=(h+1)&(hsize-1);}
  return -1;
}
/* priority queue of (cost,count,ep) ep=-2 terminal */
typedef struct{long long cost;int count;int ep;} Node;
static Node *pq; static long long pqcap,pqn;
static int less(Node a,Node b){return a.cost<b.cost||(a.cost==b.cost&&a.count<b.count);}
static void push(Node x){
  if(pqn==pqcap){pqcap*=2;pq=realloc(pq,pqcap*sizeof(Node));}
  long long i=pqn++; pq[i]=x;
  while(i>0){long long par=(i-1)/2; if(!less(pq[i],pq[par]))break;
    Node t=pq[i];pq[i]=pq[par];pq[par]=t;i=par;}
}
static Node pop(void){
  Node top=pq[0]; pq[0]=pq[--pqn]; long long i=0;
  for(;;){long long l=2*i+1,r=l+1,m=i;
    if(l<pqn&&less(pq[l],pq[m]))m=l;
    if(r<pqn&&less(pq[r],pq[m]))m=r;
    if(m==i)break; Node t=pq[i];pq[i]=pq[m];pq[m]=t;i=m;}
  return top;
}
static long long *bestcost; static int *bestcount,*parent_ep;
static char *is_target;
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"rb");
  fread(&NA,8,1,f); fread(&NP,8,1,f);
  anchors=malloc(NA*8); fread(anchors,8,NA,f);
  pvals=malloc(NP*8); fread(pvals,8,NP,f);
  ep_pts=malloc(2*NA*49*4); fread(ep_pts,4,2*NA*49,f);
  off=malloc((NP+1)*8); fread(off,8,NP+1,f);
  flat=malloc(off[NP]*4); fread(flat,4,off[NP],f);
  fclose(f);
  hsize=1; while(hsize<NP*4)hsize*=2;
  hkey=malloc(hsize*8); hval=malloc(hsize*4);
  for(long long i=0;i<hsize;i++)hkey[i]=-1;
  for(long long i=0;i<NP;i++){
    long long h=(pvals[i]*2654435761LL)&(hsize-1);
    while(hkey[h]!=-1)h=(h+1)&(hsize-1);
    hkey[h]=pvals[i]; hval[h]=(int)i;
  }
  bestcost=malloc(2*NA*8); bestcount=malloc(2*NA*4); parent_ep=malloc(2*NA*4);
  is_target=calloc(NP,1);
  pqcap=1<<20; pq=malloc(pqcap*sizeof(Node));
  FILE*q=fopen(argv[2],"r"); long long B;
  while(fscanf(q,"%lld",&B)==1){
    /* target ball points */
    long long x=9*B-1; int tgt_ids[49]; int nt=0;
    long long tb[49];
    for(int i=0;i<49;i++){tb[i]=x;x=T(x);}
    for(int i=0;i<49;i++){int id=lookup(tb[i]); if(id>=0&&!is_target[id]){is_target[id]=1;tgt_ids[nt++]=id;}}
    long long sb[49]; x=B;
    for(int i=0;i<49;i++){sb[i]=x;x=T(x);}
    int direct=0;
    for(int i=0;i<49&&!direct;i++)for(int j=0;j<49;j++)if(sb[i]==tb[j])direct=1;
    if(direct){printf("%lld 0 0\n",B); goto done;}
    for(long long i=0;i<2*NA;i++){bestcost[i]=-1;bestcount[i]=0;parent_ep[i]=-1;}
    pqn=0;
    /* initial joins from B_L */
    for(int i=0;i<49;i++){int id=lookup(sb[i]); if(id<0)continue;
      for(long long e=off[id];e<off[id+1];e++){int ep=flat[e];
        if(bestcost[ep]==-1){bestcost[ep]=0;bestcount[ep]=0;parent_ep[ep]=-1;
          push((Node){0,0,ep});}}}
    long long ans_cost=-1; int ans_count=0, ans_ep=-1;
    while(pqn){
      Node cur=pop();
      if(cur.ep<=-2){ans_cost=cur.cost;ans_count=cur.count;ans_ep=-2-cur.ep;break;}
      int ep=cur.ep;
      if(bestcost[ep]!=cur.cost||bestcount[ep]!=cur.count)continue;
      long long c=anchors[ep/2];
      if(c>=B)continue;
      int other=ep^1;
      long long ncost=cur.cost>c?cur.cost:c; int ncount=cur.count+1;
      /* join from other arm to target? */
      int hit=0;
      for(int i=0;i<49;i++) if(is_target[ep_pts[other*49+i]]){hit=1;break;}
      if(hit){push((Node){ncost,ncount,-2-ep}); continue;}
      /* join to next endpoints */
      for(int i=0;i<49;i++){int id=ep_pts[other*49+i];
        for(long long e=off[id];e<off[id+1];e++){int ep2=flat[e];
          if(ep2/2==ep/2)continue;
          if(bestcost[ep2]==-1||ncost<bestcost[ep2]||
             (ncost==bestcost[ep2]&&ncount<bestcount[ep2])){
            bestcost[ep2]=ncost;bestcount[ep2]=ncount;parent_ep[ep2]=ep;
            push((Node){ncost,ncount,ep2});}}}
    }
    if(ans_cost<0){printf("%lld -1 0\n",B); goto done;}
    /* reconstruct anchors via parent chain from ans_ep */
    {
      int chain[100000]; int nc=0; int ep=ans_ep;
      while(ep>=0){chain[nc++]=ep; ep=parent_ep[ep];}
      printf("%lld %lld %d",B,ans_cost,ans_count);
      for(int i=nc-1;i>=0;i--)printf(" %lld",anchors[chain[i]/2]);
      printf("\n");
    }
    done:
    for(int i=0;i<nt;i++)is_target[tgt_ids[i]]=0;
    fflush(stdout);
  }
  return 0;
}
