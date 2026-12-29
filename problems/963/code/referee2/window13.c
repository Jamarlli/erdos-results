/* window13.c -- all SZ-element sets of odd integers in [1,N] (N <= 250) with no dissociated
 * (K+1)-subset.  Exact: subset sums kept in a 1024-bit bitset.  Usage: window13 N SZ K */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 16
typedef struct { uint64_t w[W]; } BS;
static int N, SZ, K, c[64], m; static long long found;
static void shl(const BS *a, int s, BS *o){ int q=s/64, r=s%64; for (int i=W-1;i>=0;i--){ uint64_t v=0; int j=i-q; if (j>=0){ v=a->w[j]<<r; if (r && j-1>=0) v|=a->w[j-1]>>(64-r);} o->w[i]=v; } }
static int inter(const BS *a,const BS *b){ for(int i=0;i<W;i++) if (a->w[i]&b->w[i]) return 1; return 0; }
static void orr(BS *a,const BS *b){ for(int i=0;i<W;i++) a->w[i]|=b->w[i]; }
/* is there a dissociated set of size K+1 containing the last element c[m-1]? */
static int rec(const BS *s, int start, int cnt){
    if (cnt==K+1) return 1;
    for (int i=start;i<m-1;i++){ BS t; shl(s,c[i],&t); if (!inter(s,&t)){ BS u=*s; orr(&u,&t); if (rec(&u,i+1,cnt+1)) return 1; } }
    return 0;
}
static int bad(void){ BS s; memset(&s,0,sizeof s); s.w[0]=1; BS t; shl(&s,c[m-1],&t); orr(&s,&t); return rec(&s,0,1); }
static void dfs(int next){
    if (m==SZ){ found++; for (int i=0;i<m;i++) printf("%d%c", c[i], i==m-1?'\n':' '); return; }
    for (int y=next; y<=N; y+=2){
        if (m + (N-y)/2 + 1 < SZ) return;
        c[m++]=y;
        if (!bad()) dfs(y+2);
        m--;
    }
}
int main(int argc,char**argv){ N=atoi(argv[1]); SZ=atoi(argv[2]); K=atoi(argv[3]); if ((K+1)*N >= 64*W){fprintf(stderr,"N too big\n");return 1;}
    dfs(1); fprintf(stderr,"found %lld\n",found); return 0; }
