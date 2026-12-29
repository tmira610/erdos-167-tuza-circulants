#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

#define MAX_N 64
#define MAX_HALF 28
#define MAX_G 32
#define MAX_TRIPLES 1024

typedef struct {
    int a, b, c;      // 1 <= a <= b <= c <= half
    uint32_t mask;    // bitmask of {a, b, c}
    int orbit_pack;   // guaranteed edge-disjoint triangles using ONLY distances in {a, b, c}
} StepTriple;

static int N, HALF;
static int num_G;
static int perm[MAX_G][MAX_HALF];
static uint32_t tab_lo[MAX_G][8192];
static uint32_t tab_hi[MAX_G][32768];
static int num_triples;
static StepTriple triples[MAX_TRIPLES];
static int dist_edge_cnt[MAX_HALF + 1];

static int gcd_int(int a, int b) {
    while (b) { int t = a % b; a = b; b = t; }
    return a;
}

static void init_n(int n) {
    N = n;
    HALF = n / 2;
    num_G = 0;

    for (int d = 1; d <= HALF; d++) {
        dist_edge_cnt[d] = (2 * d == N) ? (N / 2) : N;
    }

    // Multiplicative group (Z/nZ)* / {+-1}: representatives a in [1..HALF] with gcd(a, n) == 1
    for (int a = 1; a <= HALF; a++) {
        if (gcd_int(a, N) != 1) continue;
        for (int d = 1; d <= HALF; d++) {
            int x = (a * d) % N;
            if (x > HALF) x = N - x;
            perm[num_G][d - 1] = x - 1;
        }
        num_G++;
    }

    // Build 12-bit lookup tables for fast permutation application
    int lo_bits = HALF < 13 ? HALF : 13;
    int hi_bits = HALF > 13 ? (HALF - 13) : 0;
    for (int g = 0; g < num_G; g++) {
        for (int m = 0; m < (1 << lo_bits); m++) {
            uint32_t out = 0;
            for (int i = 0; i < lo_bits; i++) {
                if ((m >> i) & 1) out |= (1u << perm[g][i]);
            }
            tab_lo[g][m] = out;
        }
        for (int m = 0; m < (1 << hi_bits); m++) {
            uint32_t out = 0;
            for (int i = 0; i < hi_bits; i++) {
                if ((m >> i) & 1) out |= (1u << perm[g][13 + i]);
            }
            tab_hi[g][m] = out;
        }
    }

    // Enumerate all step-triples (a <= b <= c) forming a triangle: a+b=c or a+b+c=N
    num_triples = 0;
    for (int a = 1; a <= HALF; a++) {
        for (int b = a; b <= HALF; b++) {
            int c1 = a + b;
            if (c1 <= HALF && c1 >= b) {
                int pack = 0;
                if (a < b && b < c1) {
                    pack = (2 * c1 == N) ? (N / 2) : N;
                } else if (a == b && b < c1) {
                    if (2 * c1 != N) {
                        int g = gcd_int(a, N);
                        int L = N / g;
                        pack = g * (L / 2);
                    } else {
                        // 2a = N/2 => L divisible by 4, diameter edges repeat after 2a
                        int g = gcd_int(a, N);
                        int L = N / g;
                        pack = g * (L / 4);
                    }
                }
                StepTriple st = { a, b, c1, (1u<<(a-1)) | (1u<<(b-1)) | (1u<<(c1-1)), pack };
                triples[num_triples++] = st;
            }
            int c2 = N - a - b;
            if (c2 >= b && c2 <= HALF && c2 != c1) {
                int pack = 0;
                if (a < b && b < c2) {
                    pack = (2 * c2 == N) ? (N / 2) : N;
                } else if (a == b && b < c2) {
                    if (2 * c2 != N) {
                        int g = gcd_int(a, N);
                        int L = N / g;
                        pack = g * (L / 2);
                    } else {
                        int g = gcd_int(a, N);
                        int L = N / g;
                        pack = g * (L / 4);
                    }
                } else if (a < b && b == c2) {
                    // a + 2b = N, 2a != N because a < b <= N/2
                    int g = gcd_int(b, N);
                    int L = N / g;
                    pack = g * (L / 2);
                } else if (a == b && b == c2) {
                    // 3a = N
                    pack = N / 3;
                }
                StepTriple st = { a, b, c2, (1u<<(a-1)) | (1u<<(b-1)) | (1u<<(c2-1)), pack };
                triples[num_triples++] = st;
            }
        }
    }
}

static uint64_t burnside_count(void) {
    uint64_t total = 0;
    for (int g = 0; g < num_G; g++) {
        int vis[MAX_HALF] = {0};
        int cycles = 0;
        for (int i = 0; i < HALF; i++) {
            if (!vis[i]) {
                cycles++;
                int cur = i;
                while (!vis[cur]) {
                    vis[cur] = 1;
                    cur = perm[g][cur];
                }
            }
        }
        total += (1ULL << cycles);
    }
    return total / (uint64_t)num_G;
}

static inline int is_canonical(uint32_t m) {
    uint32_t lo = m & 0x1FFFu;
    uint32_t hi = m >> 13;
    for (int g = 1; g < num_G; g++) {
        uint32_t pm = tab_lo[g][lo] | tab_hi[g][hi];
        if (pm < m) return 0;
    }
    return 1;
}

// Fast check if mask has any step-triple; also collects active triples if out != NULL
static inline int get_active_triples(uint32_t m, int *out) {
    int cnt = 0;
    for (int i = 0; i < num_triples; i++) {
        if ((m & triples[i].mask) == triples[i].mask) {
            if (out) out[cnt] = i;
            cnt++;
        }
    }
    return cnt;
}

// Stage A: fast step-level packing (nu_lb) and step-level hitting (tau_ub)
// 100% sound: disjoint step-triples use disjoint distance classes -> edge-disjoint triangles.
// Step-hitting set H: S  H has no step-triples -> deleting all edges of H hits all triangles.
static int stage_a_certify(uint32_t m, int *active, int n_act, int *out_nu, int *out_tau) {
    // 1. Greedy disjoint step-triple packing (prefer higher orbit_pack first, i.e. 3 distinct non-diameter)
    uint32_t used_d = 0;
    int nu_lb = 0;
    // Pass 1: full-size triples (orbit_pack == N)
    for (int i = 0; i < n_act; i++) {
        const StepTriple *t = &triples[active[i]];
        if (t->orbit_pack == N && (used_d & t->mask) == 0) {
            used_d |= t->mask;
            nu_lb += t->orbit_pack;
        }
    }
    // Pass 2: remaining triples
    for (int i = 0; i < n_act; i++) {
        const StepTriple *t = &triples[active[i]];
        if ((used_d & t->mask) == 0) {
            used_d |= t->mask;
            nu_lb += t->orbit_pack;
        }
    }

    // 2. Greedy step-hitting set H: repeatedly pick distance d in max remaining triples
    uint32_t cur = m;
    int tau_ub = 0;
    int deg[MAX_HALF + 1];
    while (1) {
        memset(deg, 0, sizeof(int) * (HALF + 1));
        int rem_t = 0;
        for (int i = 0; i < n_act; i++) {
            uint32_t tm = triples[active[i]].mask;
            if ((cur & tm) == tm) {
                rem_t++;
                const StepTriple *t = &triples[active[i]];
                deg[t->a]++;
                if (t->b != t->a) deg[t->b]++;
                if (t->c != t->b && t->c != t->a) deg[t->c]++;
            }
        }
        if (rem_t == 0) break;
        int best_d = -1;
        double best_score = -1.0;
        for (int d = 1; d <= HALF; d++) {
            if (deg[d] > 0) {
                double sc = (double)deg[d] / (double)dist_edge_cnt[d];
                if (sc > best_score) {
                    best_score = sc;
                    best_d = d;
                }
            }
        }
        cur &= ~(1u << (best_d - 1));
        tau_ub += dist_edge_cnt[best_d];
    }

    *out_nu = nu_lb;
    *out_tau = tau_ub;
    return (tau_ub <= 2 * nu_lb);
}

static void build_adj(uint32_t m, uint64_t adj[MAX_N]) {
    memset(adj, 0, sizeof(uint64_t) * N);
    for (int d = 1; d <= HALF; d++) {
        if (!((m >> (d - 1)) & 1)) continue;
        for (int u = 0; u < N; u++) {
            int v = u + d;
            if (v >= N) v -= N;
            adj[u] |= (1ULL << v);
            adj[v] |= (1ULL << u);
        }
    }
}

// Verify that adj has NO triangles
static int is_triangle_free(const uint64_t adj[MAX_N]) {
    for (int u = 0; u < N; u++) {
        uint64_t nb = adj[u] & (~((1ULL << (u + 1)) - 1ULL));
        while (nb) {
            int v = __builtin_ctzll(nb);
            nb &= nb - 1;
            if (adj[u] & adj[v]) return 0;
        }
    }
    return 1;
}

// Sound greedy vertex-level triangle packer on adj, optionally starting from pre-packed rem
// Returns number of edge-disjoint triangles packed.
static int greedy_pack_graph(const uint64_t orig_adj[MAX_N], int mode) {
    uint64_t rem[MAX_N];
    memcpy(rem, orig_adj, sizeof(uint64_t) * N);
    int nu = 0;

    if (mode == 0) {
        // Fast scan: pick edge (u,v) with smallest non-zero common-neighbor count,
        // and w minimizing common neighbors with u,v
        while (1) {
            int bu = -1, bv = -1, bw = -1;
            int best_score = 1000000;
            for (int u = 0; u < N; u++) {
                uint64_t nb = rem[u] & (~((1ULL << (u + 1)) - 1ULL));
                while (nb) {
                    int v = __builtin_ctzll(nb);
                    nb &= nb - 1;
                    uint64_t cn = rem[u] & rem[v] & (~((1ULL << (v + 1)) - 1ULL));
                    if (!cn) continue;
                    int d_uv = __builtin_popcountll(rem[u] & rem[v]);
                    if (d_uv < best_score) {
                        while (cn) {
                            int w = __builtin_ctzll(cn);
                            cn &= cn - 1;
                            int sc = d_uv + __builtin_popcountll(rem[u] & rem[w]) + __builtin_popcountll(rem[v] & rem[w]);
                            if (sc < best_score) {
                                best_score = sc;
                                bu = u; bv = v; bw = w;
                                if (best_score <= 3) goto found0;
                            }
                        }
                    }
                }
            }
            if (bu < 0) break;
        found0:
            // Remove the 3 edges
            rem[bu] &= ~((1ULL << bv) | (1ULL << bw));
            rem[bv] &= ~((1ULL << bu) | (1ULL << bw));
            rem[bw] &= ~((1ULL << bu) | (1ULL << bv));
            nu++;
        }
    } else {
        // Simple sequential greedy (often packs nicely on circulants due to cyclic order)
        for (int u = 0; u < N; u++) {
            uint64_t nb = rem[u] & (~((1ULL << (u + 1)) - 1ULL));
            while (nb) {
                int v = __builtin_ctzll(nb);
                nb &= nb - 1;
                if (!((rem[u] >> v) & 1ULL)) continue;
                uint64_t cn = rem[u] & rem[v] & (~((1ULL << (v + 1)) - 1ULL));
                if (cn) {
                    int w = __builtin_ctzll(cn);
                    rem[u] &= ~((1ULL << v) | (1ULL << w));
                    rem[v] &= ~((1ULL << u) | (1ULL << w));
                    rem[w] &= ~((1ULL << u) | (1ULL << v));
                    nu++;
                }
            }
        }
    }
    return nu;
}

// Sound greedy edge-level triangle hitting set on orig_adj
static int greedy_hit_graph(const uint64_t orig_adj[MAX_N]) {
    uint64_t cur[MAX_N];
    memcpy(cur, orig_adj, sizeof(uint64_t) * N);
    int tau = 0;
    while (1) {
        int bu = -1, bv = -1, best_deg = 0;
        for (int u = 0; u < N; u++) {
            uint64_t nb = cur[u] & (~((1ULL << (u + 1)) - 1ULL));
            while (nb) {
                int v = __builtin_ctzll(nb);
                nb &= nb - 1;
                int d = __builtin_popcountll(cur[u] & cur[v]);
                if (d > best_deg) {
                    best_deg = d;
                    bu = u; bv = v;
                }
            }
        }
        if (best_deg == 0) break;
        cur[bu] &= ~(1ULL << bv);
        cur[bv] &= ~(1ULL << bu);
        tau++;
    }
    // Soundness check: cur MUST be triangle-free
    if (!is_triangle_free(cur)) {
        fprintf(stderr, "FATAL: greedy_hit_graph left a triangle!\n");
        exit(1);
    }
    return tau;
}

// Stage B: vertex-level packing + hitting + explicit soundness
static int stage_b_certify(uint32_t m, int nu_a, int tau_a, int *out_nu, int *out_tau) {
    uint64_t adj[MAX_N];
    build_adj(m, adj);

    int nu_lb = nu_a;
    int tau_ub = tau_a;

    // Fast sequential greedy first
    int nu1 = greedy_pack_graph(adj, 1);
    if (nu1 > nu_lb) nu_lb = nu1;
    if (tau_ub <= 2 * nu_lb) { *out_nu = nu_lb; *out_tau = tau_ub; return 1; }

    // Min-conflict greedy packer
    int nu0 = greedy_pack_graph(adj, 0);
    if (nu0 > nu_lb) nu_lb = nu0;
    if (tau_ub <= 2 * nu_lb) { *out_nu = nu_lb; *out_tau = tau_ub; return 1; }

    // Edge-level greedy hitter
    int tau1 = greedy_hit_graph(adj);
    if (tau1 < tau_ub) tau_ub = tau1;

    *out_nu = nu_lb;
    *out_tau = tau_ub;
    return (tau_ub <= 2 * nu_lb);
}

// Threading structures
typedef struct {
    int tid;
    int n_threads;
    uint32_t start_mask;
    uint32_t end_mask;
    uint64_t canonical_cnt;
    uint64_t tri_free_cnt;
    uint64_t stage_a_cnt;
    uint64_t stage_b_cnt;
    uint64_t unresolved_cnt;
    uint64_t tight_cnt;
    uint32_t *unresolved_list;
    int unresolved_cap;
    uint32_t *tight_list;
    int tight_cap;
    int tight_stored;
} ThreadData;

static void *worker(void *arg) {
    ThreadData *td = (ThreadData *)arg;
    int active[MAX_TRIPLES];

    for (uint32_t m = td->start_mask; m < td->end_mask; m++) {
        if (!is_canonical(m)) continue;
        td->canonical_cnt++;

        int n_act = get_active_triples(m, active);
        if (n_act == 0) {
            td->tri_free_cnt++;
            continue;
        }

        int nu_a = 0, tau_a = 0;
        if (stage_a_certify(m, active, n_act, &nu_a, &tau_a)) {
            td->stage_a_cnt++;
            if (nu_a > 0 && tau_a == 2 * nu_a) {
                td->tight_cnt++;
                if (td->tight_stored < td->tight_cap) {
                    td->tight_list[td->tight_stored++] = m;
                }
            }
            continue;
        }

        int nu_b = nu_a, tau_b = tau_a;
        if (stage_b_certify(m, nu_a, tau_a, &nu_b, &tau_b)) {
            td->stage_b_cnt++;
            if (nu_b > 0 && tau_b == 2 * nu_b) {
                td->tight_cnt++;
                if (td->tight_stored < td->tight_cap) {
                    td->tight_list[td->tight_stored++] = m;
                }
            }
            continue;
        }

        // Unresolved -> save for exact MILP
        if ((int)td->unresolved_cnt >= td->unresolved_cap) {
            td->unresolved_cap = td->unresolved_cap ? td->unresolved_cap * 2 : 1024;
            td->unresolved_list = (uint32_t *)realloc(td->unresolved_list, sizeof(uint32_t) * td->unresolved_cap);
        }
        td->unresolved_list[td->unresolved_cnt++] = m;
    }
    return NULL;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <n> [threads=8] [out_dir=.]\n", argv[0]);
        return 1;
    }
    int n = atoi(argv[1]);
    int n_threads = argc >= 3 ? atoi(argv[2]) : 8;
    const char *out_dir = argc >= 4 ? argv[3] : ".";

    if (n < 3 || n > 56) {
        fprintf(stderr, "n must be in [3, 56]\n");
        return 1;
    }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    init_n(n);
    uint64_t expected_canonical = burnside_count();
    uint32_t total_masks = 1u << HALF;

    pthread_t threads[32];
    ThreadData tdata[32];
    if (n_threads > 32) n_threads = 32;
    if (total_masks < (uint32_t)n_threads) n_threads = 1;

    uint32_t chunk = total_masks / (uint32_t)n_threads;
    for (int i = 0; i < n_threads; i++) {
        memset(&tdata[i], 0, sizeof(ThreadData));
        tdata[i].tid = i;
        tdata[i].n_threads = n_threads;
        tdata[i].start_mask = (uint32_t)i * chunk;
        tdata[i].end_mask = (i == n_threads - 1) ? total_masks : (uint32_t)(i + 1) * chunk;
        tdata[i].tight_cap = 200;
        tdata[i].tight_list = (uint32_t *)malloc(sizeof(uint32_t) * tdata[i].tight_cap);
        pthread_create(&threads[i], NULL, worker, &tdata[i]);
    }

    uint64_t tot_can = 0, tot_tf = 0, tot_a = 0, tot_b = 0, tot_unres = 0, tot_tight = 0;
    for (int i = 0; i < n_threads; i++) {
        pthread_join(threads[i], NULL);
        tot_can += tdata[i].canonical_cnt;
        tot_tf += tdata[i].tri_free_cnt;
        tot_a += tdata[i].stage_a_cnt;
        tot_b += tdata[i].stage_b_cnt;
        tot_unres += tdata[i].unresolved_cnt;
        tot_tight += tdata[i].tight_cnt;
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;

    if (tot_can != expected_canonical) {
        fprintf(stderr, "FATAL: canonical count %llu != Burnside %llu!\n",
                (unsigned long long)tot_can, (unsigned long long)expected_canonical);
        return 2;
    }

    // Write unresolved masks
    char path[512];
    snprintf(path, sizeof(path), "%s/unresolved_n%d.txt", out_dir, n);
    FILE *fu = fopen(path, "w");
    for (int i = 0; i < n_threads; i++) {
        for (uint64_t j = 0; j < tdata[i].unresolved_cnt; j++) {
            fprintf(fu, "%u\n", tdata[i].unresolved_list[j]);
        }
        free(tdata[i].unresolved_list);
    }
    fclose(fu);

    // Write sample of tight candidates
    snprintf(path, sizeof(path), "%s/tight_n%d.txt", out_dir, n);
    FILE *ft = fopen(path, "w");
    for (int i = 0; i < n_threads; i++) {
        for (int j = 0; j < tdata[i].tight_stored; j++) {
            fprintf(ft, "%u\n", tdata[i].tight_list[j]);
        }
        free(tdata[i].tight_list);
    }
    fclose(ft);

    printf("n=%d half=%d |G|=%d raw=%u canonical=%llu (Burnside=%llu OK) tri_free=%llu stageA=%llu stageB=%llu unresolved=%llu tight_cand=%llu time=%.3fs\n",
           n, HALF, num_G, total_masks,
           (unsigned long long)tot_can, (unsigned long long)expected_canonical,
           (unsigned long long)tot_tf, (unsigned long long)tot_a, (unsigned long long)tot_b,
           (unsigned long long)tot_unres, (unsigned long long)tot_tight, elapsed);
    return 0;
}
