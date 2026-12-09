// Simulated annealing search for [[n,k,>=d]] stabilizer codes with generator weight <= w.
// usage: anneal n k d w seed maxsec
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef uint32_t P;
static int n,k,d,w,m; static P mask;
static uint64_t rs;
static inline uint64_t rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static inline int sp(P a,P b){ P ax=a&mask, az=a>>n, bx=b&mask, bz=b>>n; return __builtin_parity((ax&bz)^(az&bx)); }
static inline int wt(P a){ return __builtin_popcount((a&mask)|(a>>n)); }
static P *err; static int E;
static uint32_t *syn, *syn2;
static P g[32];
static int pivrow[64]; static P piv[64];
static int build_basis(P *gs,int cnt){ // returns rank
  memset(pivrow,0,sizeof(pivrow)); int r=0;
  for(int i=0;i<cnt;i++){ P v=gs[i]; while(v){ int h=31-__builtin_clz(v); if(pivrow[h]) v^=piv[h]; else { pivrow[h]=1; piv[h]=v; r++; break; } } }
  return r; }
static int inspan(P v){ while(v){ int h=31-__builtin_clz(v); if(!pivrow[h]) return 0; v^=piv[h]; } return 1; }
static long cost_full(P *gs, uint32_t *sy){
  long c=0;
  for(int i=0;i<m;i++) for(int j=0;j<i;j++) c+= 50*sp(gs[i],gs[j]);
  int r=build_basis(gs,m); c+= 200*(m-r);
  for(int e=0;e<E;e++) if(sy[e]==0 && !inspan(err[e])) c+= 1;
  return c; }
static P randpauli(int weight){
  P x=0,z=0; int cnt=0;
  while(cnt<weight){ int q=rnd()%n; if(((x|z)>>q)&1) continue; int t=1+rnd()%3; if(t&1) x|=1u<<q; if(t&2) z|=1u<<q; cnt++; }
  return x|(z<<n); }
static void pr(P a){ for(int i=0;i<n;i++){ int t=((a>>i)&1)|(((a>>(n+i))&1)<<1); putchar("IXZY"[t]); } }
int main(int argc,char**argv){
  n=atoi(argv[1]);k=atoi(argv[2]);d=atoi(argv[3]);w=atoi(argv[4]); rs=strtoull(argv[5],0,10)*2654435761ULL+12345; double maxsec=atof(argv[6]);
  int wmin = argc>7? atoi(argv[7]) : 2;
  m=n-k; mask=(1u<<n)-1;
  // enumerate errors weight 1..d-1
  int cap=1<<20; err=malloc(cap*sizeof(P)); E=0;
  for(P x=0;x<=mask;x++) for(P z=0;z<=mask;z++){ P p=x|(z<<n); int ww=wt(p); if(ww>=1 && ww<d) err[E++]=p; }
  syn=calloc(E,4); syn2=calloc(E,4);
  time_t t0=time(0); long iters=0; int restarts=0;
  while(difftime(time(0),t0)<maxsec){
    restarts++;
    for(int i=0;i<m;i++) g[i]=randpauli(w);
    for(int e=0;e<E;e++){ uint32_t s=0; for(int i=0;i<m;i++) s|=(uint32_t)sp(err[e],g[i])<<i; syn[e]=s; }
    long c=cost_full(g,syn); double T=2.0; long best=c; long stall=0;
    while(stall<200000 && difftime(time(0),t0)<maxsec){
      iters++; stall++;
      int j=rnd()%m; P old=g[j], nw=old;
      int mv=rnd()%3; int q=rnd()%n;
      P qb=(1u<<q)|(1u<<(n+q));
      if(mv==0){ // change pauli at qubit in support or set new
        int t=1+rnd()%3; nw&=~qb; if(t&1) nw|=1u<<q; if(t&2) nw|=1u<<(n+q);
      } else if(mv==1){ // move: remove qubit q, add random other
        if(!(((old&mask)|(old>>n))>>q &1)) continue;
        int q2=rnd()%n; if((((old&mask)|(old>>n))>>q2)&1) continue;
        P xb=(old>>q)&1, zb=(old>>(n+q))&1; nw&=~qb; nw|=(xb<<q2)|(zb<<(n+q2));
      } else { // toggle qubit to I
        nw&=~qb;
      }
      int ww=wt(nw); if(ww>w||ww<wmin||nw==old) continue;
      g[j]=nw; uint32_t bit=1u<<j;
      for(int e=0;e<E;e++){ uint32_t s=syn[e]&~bit; if(sp(err[e],nw)) s|=bit; syn2[e]=s; }
      long c2=cost_full(g,syn2);
      if(c2<=c || exp((double)(c-c2)/T) > (rnd()%1000000)/1e6){ c=c2; uint32_t*tmp=syn;syn=syn2;syn2=tmp; if(c<best){best=c;stall=0;} }
      else g[j]=old;
      T*=0.99997; if(T<0.05) T=0.05;
      if(c==0){ printf("FOUND n=%d k=%d d>=%d w<=%d restarts=%d iters=%ld\n",n,k,d,w,restarts,iters);
        for(int i=0;i<m;i++){ pr(g[i]); putchar('\n'); } fflush(stdout); return 0; }
    }
    if(restarts%20==0){ fprintf(stderr,"restart %d best %ld iters %ld\n",restarts,best,iters); }
  }
  printf("NOTFOUND n=%d k=%d d=%d w=%d restarts=%d iters=%ld\n",n,k,d,w,restarts,iters); return 1; }
