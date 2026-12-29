/* xsearch.c -- second referee's exhaustive search, written from scratch (no code taken from
 * ordsearch*.c, indep*.c or referee/rsearch.c).
 *
 * Question: do reals 0 < x_1 < ... < x_n exist (odd integers in mode o) such that every
 * (k+1)-subset carries a nonzero {-1,0,1}-relation?
 *
 * Rays are stored in x-coordinates; the cone is Kbar = {x_1 >= 0, x_j - x_{j-1} >= 0}
 * (n facets, "gaps").  A node is a flat L (imposed relations) plus excluded relations; its
 * region is K n L (open cone), odd points only in mode o, minus the excluded hyperplanes.
 * Extreme rays of Kbar n L by double description; adjacency = combinatorial test on the
 * sets of tight gap facets.
 * Region empty if: some gap vanishes on all rays; an excluded relation vanishes on all rays;
 * (mode o) L has no all-odd integer point (solve C y = -C1/2 over Z: Hermite column echelon
 * of C by extended-gcd column operations, then forward substitution).
 * Relation status is inherited: once a relation is >= 0 (or <= 0) on all rays and nonzero on
 * one, it stays so (or vanishes, which empties the node) in every descendant.
 * Branch: uncovered (k+1)-subset with the fewest viable (two-signed, not excluded) relations,
 * stop scanning at <= 1.  Child i imposes r_i and excludes r_1..r_{i-1}.
 * Subset scan order: by largest index descending, then by smallest index descending
 * (a fourth order, different from the project programs).
 * Env: BUDGET (sec, wall), RESUME (comma path), GUIDE (x_1..x_n), QUIET.
 * Usage: xsearch n k o|a
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 16
#define MAXR 4096
#define MAXDEP 20
typedef __int128 LL;

static int n, k, oddmode;
static int nrel;
static int8_t (*rel)[MAXN];       /* coefficients in x */
static int (*rsup)[8]; static int8_t (*rcoef)[8]; static int *rlen;
static int nsub; static int **subrel; static int *subnrel; static uint32_t *submask;
static long long nodes, leaves, deadodd, deadexcl, deadsub, deadgap;
static int quiet, guided; static long long gx[MAXN];
static double budget, tstart; static int stopping;
static int rpath[64], rplen, resuming; static int curpath[64];
static int overflow_flag;

static double wall(void){ struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec+1e-9*t.tv_nsec; }

/* ---------- relation enumeration ---------- */
static int support_ok(int s){ if (s < 3 || s > k+1) return 0; if (oddmode && (s % 2)) return 0; return 1; }

/* root viability: a relation is impossible on increasing positive x iff its gap form
   (suffix sums) has constant sign, i.e. all suffix sums >= 0 or all <= 0 (it is nonzero). */
static int root_viable(const int8_t *c){
    int pos=0, neg=0, s=0;
    for (int j=n-1;j>=0;j--){ s+=c[j]; if (s>0) pos=1; if (s<0) neg=1; }
    return pos && neg;
}

static void build(void){
    int cap = 1<<16; nrel=0;
    rel = malloc(sizeof(*rel)*cap); rsup=malloc(sizeof(*rsup)*cap); rcoef=malloc(sizeof(*rcoef)*cap); rlen=malloc(sizeof(int)*cap);
    for (uint32_t m=1; m < (1u<<n); m++){
        int s = __builtin_popcount(m); if (!support_ok(s)) continue;
        int idx[8], t=0; for (int j=0;j<n;j++) if (m>>j&1) idx[t++]=j;
        /* signs: first coefficient +1, others free */
        for (int sg=0; sg < (1<<(s-1)); sg++){
            int8_t c[MAXN]; memset(c,0,sizeof c);
            c[idx[0]]=1; for (int a=1;a<s;a++) c[idx[a]] = (sg>>(a-1)&1) ? -1 : 1;
            if (!root_viable(c)) continue;
            if (nrel==cap){ cap*=2; rel=realloc(rel,sizeof(*rel)*cap); rsup=realloc(rsup,sizeof(*rsup)*cap); rcoef=realloc(rcoef,sizeof(*rcoef)*cap); rlen=realloc(rlen,sizeof(int)*cap); }
            memcpy(rel[nrel],c,MAXN); rlen[nrel]=s;
            for (int a=0;a<s;a++){ rsup[nrel][a]=idx[a]; rcoef[nrel][a]=c[idx[a]]; }
            nrel++;
        }
    }
    /* subsets of size k+1, in my order */
    int K1=k+1; nsub=0; int scap=1<<16;
    submask=malloc(sizeof(uint32_t)*scap);
    for (uint32_t m=1;m<(1u<<n);m++) if (__builtin_popcount(m)==K1){ if(nsub==scap){scap*=2;submask=realloc(submask,sizeof(uint32_t)*scap);} submask[nsub++]=m; }
    /* sort: largest index desc, then smallest index desc, then mask desc */
    for (int i=1;i<nsub;i++){ uint32_t v=submask[i]; int j=i-1;
        while (j>=0){ uint32_t u=submask[j];
            int hu=31-__builtin_clz(u), hv=31-__builtin_clz(v), lu=__builtin_ctz(u), lv=__builtin_ctz(v);
            int before = (hv>hu) || (hv==hu && (lv>lu || (lv==lu && v>u)));
            if (!before) break; submask[j+1]=u; j--; }
        submask[j+1]=v; }
    subrel=malloc(sizeof(int*)*nsub); subnrel=calloc(nsub,sizeof(int));
    for (int i=0;i<nsub;i++){ subrel[i]=NULL; }
    int *cnt=calloc(nsub,sizeof(int));
    /* relation r belongs to subset T iff support(r) subset of T */
    uint32_t *rm=malloc(sizeof(uint32_t)*nrel);
    for (int r=0;r<nrel;r++){ uint32_t m=0; for(int a=0;a<rlen[r];a++) m|=1u<<rsup[r][a]; rm[r]=m; }
    for (int i=0;i<nsub;i++){ int c=0; for (int r=0;r<nrel;r++) if ((rm[r]&~submask[i])==0) c++; subrel[i]=malloc(sizeof(int)*(c?c:1)); cnt[i]=0; }
    for (int i=0;i<nsub;i++){ for (int r=0;r<nrel;r++) if ((rm[r]&~submask[i])==0) subrel[i][cnt[i]++]=r; subnrel[i]=cnt[i]; }
    free(cnt); free(rm);
}

/* ---------- rays ---------- */
typedef struct { int m; long long (*v)[MAXN]; uint32_t *z; } Cone;

static uint32_t zeroset(const long long *x){
    uint32_t z=0; if (x[0]==0) z|=1; for (int j=1;j<n;j++) if (x[j]==x[j-1]) z|=1u<<j; return z;
}
static long long gcdll(long long a,long long b){ if(a<0)a=-a; if(b<0)b=-b; while(b){long long t=a%b;a=b;b=t;} return a; }

static long long rdot(int r, const long long *x){
    long long s=0; for (int a=0;a<rlen[r];a++) s += rcoef[r][a]*x[rsup[r][a]]; return s;
}

/* intersect cone c with hyperplane rel r = 0 ; result into out. dim = dimension of c. */
static void cut(const Cone *c, int r, int dim, Cone *out){
    static long long val[MAXR];
    int m=c->m; out->m=0;
    for (int i=0;i<m;i++) val[i]=rdot(r,c->v[i]);
    for (int i=0;i<m;i++) if (val[i]==0){ memcpy(out->v[out->m],c->v[i],sizeof(long long)*MAXN); out->z[out->m]=c->z[i]; out->m++; }
    for (int p=0;p<m;p++) if (val[p]>0) for (int q=0;q<m;q++) if (val[q]<0){
        uint32_t zz = c->z[p] & c->z[q];
        if (__builtin_popcount(zz) < dim-2) continue;
        int adj=1;
        for (int t=0;t<m;t++){ if (t==p||t==q) continue; if ((c->z[t] & zz)==zz){ adj=0; break; } }
        if (!adj) continue;
        LL w[MAXN]; LL a=val[p], b=-val[q]; LL g=0;
        for (int j=0;j<n;j++){ w[j]= a*(LL)c->v[q][j] + b*(LL)c->v[p][j]; }
        for (int j=0;j<n;j++){ LL x=w[j]<0?-w[j]:w[j]; LL y=g; while(x){LL t=y%x;y=x;x=t;} g=y; }
        if (g==0){ fprintf(stderr,"zero combination\n"); exit(3); }
        for (int j=0;j<n;j++){ w[j]/=g; if (w[j] > ((LL)1<<61) || w[j] < -((LL)1<<61)) overflow_flag=1; out->v[out->m][j]=(long long)w[j]; }
        out->z[out->m]=zeroset(out->v[out->m]);
        out->m++;
        if (out->m>=MAXR){ fprintf(stderr,"MAXR\n"); exit(4); }
    }
}

/* ---------- odd test: exists y in Z^n with C y = b, b = -C*1/2 ---------- */
static int imposed[MAXDEP+2], nimp;
static int odd_ok(void){
    if (!oddmode) return 1;
    int R=nimp; LL A[MAXDEP][MAXN]; LL b[MAXDEP];
    for (int i=0;i<R;i++){ LL s=0; for (int j=0;j<n;j++){ A[i][j]=rel[imposed[i]][j]; s+=A[i][j]; }
        if (s%2){ fprintf(stderr,"odd row sum\n"); exit(5);} b[i]=-s/2; }
    /* column operations: bring A to lower echelon form H = A V (V unimodular). Then C y = b
       iff H z = b solvable, z = V^{-1} y. */
    int col=0;
    int pivcol[MAXDEP];
    for (int i=0;i<R && col<n;i++){
        /* gcd-reduce entries A[i][col..n-1] into column col */
        for (;;){
            int best=-1; LL bv=0;
            for (int j=col;j<n;j++){ LL x=A[i][j]<0?-A[i][j]:A[i][j]; if (x && (best<0 || x<bv)){best=j;bv=x;} }
            if (best<0) break;
            if (best!=col) for (int t=0;t<R;t++){ LL tmp=A[t][col]; A[t][col]=A[t][best]; A[t][best]=tmp; }
            int done=1;
            for (int j=col+1;j<n;j++) if (A[i][j]){
                LL q=A[i][j]/A[i][col];
                for (int t=0;t<R;t++){ A[t][j]-=q*A[t][col]; if (A[t][j]>((LL)1<<100)||A[t][j]<-((LL)1<<100)) overflow_flag=1; }
                if (A[i][j]) done=0;
            }
            if (done) break;
        }
        if (A[i][col]==0){ pivcol[i]=-1; continue; }
        pivcol[i]=col; col++;
    }
    /* forward substitution: row i has entries only in pivot columns <= its own */
    LL z[MAXN]; for (int j=0;j<n;j++) z[j]=0;
    for (int i=0;i<R;i++){
        LL s=b[i];
        for (int j=0;j<n;j++) if (A[i][j] && !(pivcol[i]==j)) s -= A[i][j]*z[j];
        if (pivcol[i]<0){ if (s!=0) return 0; continue; }
        LL p=A[i][pivcol[i]];
        if (s % p) return 0;
        z[pivcol[i]] = s/p;
    }
    return 1;
}

/* ---------- search ---------- */
static uint8_t *status[MAXDEP+2];  /* 0 unknown/viable, 1 dead (one-signed), 2 zero, 3 excluded */
static int excl[MAXDEP+2][512], nexcl[MAXDEP+2];
static int *stamp; static int stampv;

static long long gval(int r){ long long s=0; for (int a=0;a<rlen[r];a++) s+=rcoef[r][a]*gx[rsup[r][a]]; return s; }

static void report_leaf(const Cone *c, int dep){
    leaves++;
    long long p[MAXN]; memset(p,0,sizeof p);
    for (int i=0;i<c->m;i++) for (int j=0;j<n;j++) p[j]+=c->v[i][j];
    printf("LEAF depth %d rays %d sumrays", dep, c->m);
    for (int j=0;j<n;j++) printf(" %lld",p[j]);
    printf(" | eqs");
    for (int i=0;i<nimp;i++){ printf(" ["); int f=1; for (int j=0;j<n;j++) if (rel[imposed[i]][j]){ printf("%s%+d*%d", f?"":" ", rel[imposed[i]][j], j+1); f=0;} printf("]"); }
    printf("\n");
    if (c->m <= 3){ for (int i=0;i<c->m;i++){ printf("  ray"); for (int j=0;j<n;j++) printf(" %lld", c->v[i][j]); printf("\n"); } }
    fflush(stdout);
}

static void dfs(Cone *c, int dep){
    nodes++;
    if (budget>0 && (nodes & 63)==0 && wall()-tstart > budget && !resuming){ stopping=1; }
    if (stopping){ printf("RESUME"); for (int i=0;i<dep;i++) printf("%s%d", i?",":" ", curpath[i]); printf("\n"); fflush(stdout); return; }
    uint8_t *st=status[dep];
    int dim = n - nimp;
    /* emptiness: some gap facet identically zero */
    uint32_t allz = 0xffffffffu; for (int i=0;i<c->m;i++) allz &= c->z[i];
    if (c->m==0 || (allz & ((1u<<n)-1))){ deadgap++; return; }
    /* excluded relation vanishing on all rays */
    for (int e=0;e<nexcl[dep];e++){ int r=excl[dep][e]; int z=1; for (int i=0;i<c->m && z;i++) if (rdot(r,c->v[i])) z=0; if (z){ deadexcl++; return; } }
    if (!odd_ok()){ deadodd++; return; }
    if (guided){ for (int i=0;i<nimp;i++) if (gval(imposed[i])!=0){ fprintf(stderr,"guide violated\n"); exit(6);} }
    /* scan subsets */
    stampv++;
    int bestT=-1, bestc=1<<30; static int vl[MAXDEP+2][512]; int nv=0;
    int tmp[512];
    for (int ti=0; ti<nsub; ti++){
        int covered=0, cntv=0;
        int *L=subrel[ti]; int ln=subnrel[ti];
        for (int a=0;a<ln;a++){ int r=L[a];
            if (st[r]==2){ covered=1; break; }
        }
        if (covered) continue;
        for (int a=0;a<ln;a++){ int r=L[a];
            if (st[r]==1 || st[r]==3) continue;
            if (stamp[r]!=stampv){
                stamp[r]=stampv;
                int pos=0,neg=0;
                for (int i=0;i<c->m;i++){ long long v=rdot(r,c->v[i]); if (v>0) pos=1; else if (v<0) neg=1; if (pos&&neg) break; }
                if (!pos && !neg){ st[r]=2; covered=1; break; }
                if (!(pos&&neg)){ st[r]=1; continue; }
            }
            if (st[r]==0){ if (cntv<512) tmp[cntv]=r; cntv++; }
        }
        if (covered) continue;
        if (guided){ /* keep only relations vanishing at guide point */
            int c2=0; for (int a=0;a<cntv;a++) if (gval(tmp[a])==0) c2++; if (c2==0){ deadsub++; return; }
        }
        if (cntv==0){ deadsub++; return; }
        if (cntv<bestc){ bestc=cntv; bestT=ti; nv=cntv; memcpy(vl[dep],tmp,sizeof(int)*cntv); if (cntv<=1) break; }
    }
    if (bestT<0){ report_leaf(c,dep); return; }
    if (nv>500){ fprintf(stderr,"too many viable\n"); exit(7); }
    /* children */
    Cone ch; ch.v=malloc(sizeof(long long)*MAXN*MAXR); ch.z=malloc(sizeof(uint32_t)*MAXR);
    int start=0; int wasres=resuming;
    if (resuming){ if (dep<rplen) start=rpath[dep]; else resuming=0; }
    for (int i=start;i<nv;i++){
        int r=vl[dep][i];
        if (guided && gval(r)!=0) continue;
        curpath[dep]=i;
        if (resuming && !(dep<rplen && i==rpath[dep])) resuming=0;
        if (resuming && dep==rplen-1) resuming=0;
        cut(c,r,dim,&ch);
        if (overflow_flag){ fprintf(stderr,"overflow\n"); exit(8); }
        memcpy(status[dep+1],st,nrel);
        status[dep+1][r]=2;
        nexcl[dep+1]=0;
        for (int e=0;e<nexcl[dep];e++){ int rr=excl[dep][e]; if (st[rr]==3) excl[dep+1][nexcl[dep+1]++]=rr; }
        for (int a=0;a<i;a++){ int rr=vl[dep][a]; status[dep+1][rr]=3; if (nexcl[dep+1]<512) excl[dep+1][nexcl[dep+1]++]=rr; else { fprintf(stderr,"excl overflow\n"); exit(9);} }
        imposed[nimp++]=r;
        dfs(&ch,dep+1);
        nimp--;
        if (stopping) break;
        if (guided) break;
    }
    (void)wasres;
    free(ch.v); free(ch.z);
}

int main(int argc, char **argv){
    if (argc<4){ fprintf(stderr,"usage: xsearch n k o|a\n"); return 1; }
    n=atoi(argv[1]); k=atoi(argv[2]); oddmode = argv[3][0]=='o';
    if (n>MAXN||n<k+1){ fprintf(stderr,"bad n\n"); return 1; }
    quiet = getenv("QUIET")!=NULL;
    budget = getenv("BUDGET")? atof(getenv("BUDGET")) : 0;
    if (getenv("RESUME") && *getenv("RESUME")){ char *s=strdup(getenv("RESUME")); for (char *t=strtok(s,","); t; t=strtok(NULL,",")) rpath[rplen++]=atoi(t); resuming=1; }
    if (getenv("GUIDE")){ char *s=strdup(getenv("GUIDE")); int i=0; for (char *t=strtok(s,","); t; t=strtok(NULL,",")) gx[i++]=atoll(t); if (i!=n){fprintf(stderr,"guide len\n");return 1;} guided=1; }
    tstart=wall();
    build();
    stamp=calloc(nrel,sizeof(int));
    for (int d=0;d<=MAXDEP+1;d++){ status[d]=calloc(nrel,1); }
    printf("xsearch n=%d k=%d mode=%s relations=%d subsets=%d\n", n,k,oddmode?"odd":"all",nrel,nsub); fflush(stdout);
    Cone c; c.v=malloc(sizeof(long long)*MAXN*MAXR); c.z=malloc(sizeof(uint32_t)*MAXR); c.m=n;
    /* extreme rays of Kbar: 1_{[j,n]} */
    for (int j=0;j<n;j++){ for (int t=0;t<n;t++) c.v[j][t] = t>=j; c.z[j]=zeroset(c.v[j]); }
    clock_t c0=clock();
    nimp=0; nexcl[0]=0;
    dfs(&c,0);
    printf("END xsearch n=%d k=%d mode=%s nodes=%lld leaves=%lld dead gap=%lld excl=%lld odd=%lld subset=%lld cpu=%.1fs%s\n",
        n,k,oddmode?"odd":"all",nodes,leaves,deadgap,deadexcl,deadodd,deadsub,(double)(clock()-c0)/CLOCKS_PER_SEC, stopping?" STOPPED":"");
    return 0;
}
