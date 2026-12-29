#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define MAXN 28

typedef struct {
    uint64_t s[2];
} Rng;

static inline uint64_t rng_next(Rng *r) {
    uint64_t s1 = r->s[0], s0 = r->s[1];
    r->s[0] = s0;
    s1 ^= s1 << 23;
    r->s[1] = s1 ^ s0 ^ (s1 >> 18) ^ (s0 >> 5);
    return r->s[1] + s0;
}

static inline double rng_double(Rng *r) {
    return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

// Fast greedy packing (min-conflict) + randomized restarts for tighter nu_lb
static int fast_pack(int n, const uint32_t adj[MAXN]) {
    uint32_t rem[MAXN];
    memcpy(rem, adj, sizeof(uint32_t) * n);
    int nu = 0;
    while (1) {
        int bu = -1, bv = -1, bw = -1, best_sc = 100000;
        for (int u = 0; u < n; u++) {
            uint32_t nb = rem[u] & (~((1u << (u + 1)) - 1u));
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                uint32_t cn = rem[u] & rem[v] & (~((1u << (v + 1)) - 1u));
                if (!cn) continue;
                int d_uv = __builtin_popcount(rem[u] & rem[v]);
                if (d_uv < best_sc) {
                    while (cn) {
                        int w = __builtin_ctz(cn);
                        cn &= cn - 1;
                        int sc = d_uv + __builtin_popcount(rem[u] & rem[w]) + __builtin_popcount(rem[v] & rem[w]);
                        if (sc < best_sc) {
                            best_sc = sc; bu = u; bv = v; bw = w;
                            if (best_sc <= 3) goto take;
                        }
                    }
                }
            }
        }
        if (bu < 0) break;
    take:
        rem[bu] &= ~((1u << bv) | (1u << bw));
        rem[bv] &= ~((1u << bu) | (1u << bw));
        rem[bw] &= ~((1u << bu) | (1u << bv));
        nu++;
    }
    return nu;
}

// Fast greedy hitting set (max triangle-degree edge)
static int fast_hit(int n, const uint32_t adj[MAXN]) {
    uint32_t cur[MAXN];
    memcpy(cur, adj, sizeof(uint32_t) * n);
    int tau = 0;
    while (1) {
        int bu = -1, bv = -1, best_d = 0;
        for (int u = 0; u < n; u++) {
            uint32_t nb = cur[u] & (~((1u << (u + 1)) - 1u));
            while (nb) {
                int v = __builtin_ctz(nb);
                nb &= nb - 1;
                int d = __builtin_popcount(cur[u] & cur[v]);
                if (d > best_d) { best_d = d; bu = u; bv = v; }
            }
        }
        if (best_d == 0) break;
        cur[bu] &= ~(1u << bv);
        cur[bv] &= ~(1u << bu);
        tau++;
    }
    return tau;
}

static void add_edge(uint32_t adj[MAXN], int u, int v) {
    adj[u] |= (1u << v);
    adj[v] |= (1u << u);
}

static void flip_edge(uint32_t adj[MAXN], int u, int v) {
    adj[u] ^= (1u << v);
    adj[v] ^= (1u << u);
}

typedef struct {
    int n;
    uint32_t adj[MAXN];
    int nu, tau;
    double score;
} Cand;

typedef struct {
    int tid;
    uint64_t evals;
    Cand best[64];
    int n_best;
} WorkerArg;

static void maybe_record(WorkerArg *wa, int n, const uint32_t adj[MAXN], int nu, int tau, double sc) {
    if (nu <= 0) return;
    // Check duplicate
    for (int i = 0; i < wa->n_best; i++) {
        if (wa->best[i].n == n && memcmp(wa->best[i].adj, adj, sizeof(uint32_t) * n) == 0) return;
    }
    if (wa->n_best < 64) {
        Cand *c = &wa->best[wa->n_best++];
        c->n = n; memcpy(c->adj, adj, sizeof(uint32_t) * n); c->nu = nu; c->tau = tau; c->score = sc;
        return;
    }
    int worst = 0;
    for (int i = 1; i < wa->n_best; i++) {
        if (wa->best[i].score < wa->best[worst].score) worst = i;
    }
    if (sc > wa->best[worst].score) {
        Cand *c = &wa->best[worst];
        c->n = n; memcpy(c->adj, adj, sizeof(uint32_t) * n); c->nu = nu; c->tau = tau; c->score = sc;
    }
}

static void *sa_worker(void *arg) {
    WorkerArg *wa = (WorkerArg *)arg;
    Rng rng;
    rng.s[0] = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(wa->tid + 1) * 0xbf58476d1ce4e5b9ULL;
    rng.s[1] = 0x94d049bb133111ebULL ^ (uint64_t)(wa->tid + 17) * 0x517cc1b727220a95ULL;

    int ns[] = {10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24};
    int num_ns = sizeof(ns) / sizeof(ns[0]);

    for (int run = 0; run < 220; run++) {
        int n = ns[(run + wa->tid) % num_ns];
        uint32_t adj[MAXN];
        memset(adj, 0, sizeof(adj));

        int init_mode = run % 4;
        if (init_mode == 0) {
            // Random G(n, p) with p in [0.35, 0.70]
            double p = 0.35 + 0.35 * rng_double(&rng);
            for (int u = 0; u < n; u++)
                for (int v = u + 1; v < n; v++)
                    if (rng_double(&rng) < p) add_edge(adj, u, v);
        } else if (init_mode == 1) {
            // Random K4 blocks + extra random edges
            int blocks = n / 3 + 1;
            for (int b = 0; b < blocks; b++) {
                int v0 = rng_next(&rng) % n;
                int vs[4] = {v0, (v0 + 1 + (int)(rng_next(&rng) % (n - 1))) % n, 0, 0};
                vs[2] = (int)(rng_next(&rng) % n);
                vs[3] = (int)(rng_next(&rng) % n);
                for (int i = 0; i < 4; i++)
                    for (int j = i + 1; j < 4; j++)
                        if (vs[i] != vs[j]) add_edge(adj, vs[i], vs[j]);
            }
        } else if (init_mode == 2) {
            // Disjoint K4/K5 chain + random chords
            for (int base = 0; base + 3 < n; base += 3) {
                int sz = (base + 4 < n && (rng_next(&rng) & 1)) ? 5 : 4;
                for (int i = 0; i < sz && base + i < n; i++)
                    for (int j = i + 1; j < sz && base + j < n; j++)
                        add_edge(adj, base + i, base + j);
            }
            for (int k = 0; k < n; k++) {
                int u = rng_next(&rng) % n, v = rng_next(&rng) % n;
                if (u != v) add_edge(adj, u, v);
            }
        } else {
            // Blowup of C5
            for (int u = 0; u < n; u++) {
                int cu = u % 5;
                for (int v = u + 1; v < n; v++) {
                    int cv = v % 5;
                    int d = (cu - cv + 5) % 5;
                    if (d == 0 || d == 1 || d == 4) {
                        if (rng_double(&rng) < 0.85) add_edge(adj, u, v);
                    }
                }
            }
        }

        int nu = fast_pack(n, adj);
        int tau = fast_hit(n, adj);
        double cur_sc = (nu > 0) ? ((double)tau / (double)nu + 0.15 * (double)(tau - 2 * nu)) : 0.0;
        wa->evals++;

        int steps = 1600;
        for (int step = 0; step < steps; step++) {
            double temp = 0.25 * pow(0.01, (double)step / (double)steps);
            int u = rng_next(&rng) % n;
            int v = rng_next(&rng) % n;
            if (u == v) continue;
            flip_edge(adj, u, v);
            int nu2 = fast_pack(n, adj);
            int tau2 = fast_hit(n, adj);
            wa->evals++;
            double sc2 = (nu2 > 0) ? ((double)tau2 / (double)nu2 + 0.15 * (double)(tau2 - 2 * nu2)) : 0.0;

            if (nu2 > 0 && (tau2 >= 2 * nu2 || (double)tau2 / (double)nu2 >= 1.92)) {
                maybe_record(wa, n, adj, nu2, tau2, sc2);
            }

            if (sc2 >= cur_sc || rng_double(&rng) < exp((sc2 - cur_sc) / temp)) {
                nu = nu2; tau = tau2; cur_sc = sc2;
            } else {
                flip_edge(adj, u, v);
            }
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    int n_threads = argc >= 2 ? atoi(argv[1]) : 8;
    const char *out_path = argc >= 3 ? argv[2] : "sa_candidates.txt";

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    pthread_t th[16];
    WorkerArg wa[16];
    if (n_threads > 16) n_threads = 16;
    for (int i = 0; i < n_threads; i++) {
        memset(&wa[i], 0, sizeof(WorkerArg));
        wa[i].tid = i;
        pthread_create(&th[i], NULL, sa_worker, &wa[i]);
    }

    uint64_t tot_evals = 0;
    int tot_cands = 0;
    FILE *f = fopen(out_path, "w");
    for (int i = 0; i < n_threads; i++) {
        pthread_join(th[i], NULL);
        tot_evals += wa[i].evals;
        for (int j = 0; j < wa[i].n_best; j++) {
            Cand *c = &wa[i].best[j];
            fprintf(f, "%d %d %d", c->n, c->nu, c->tau);
            for (int u = 0; u < c->n; u++) {
                for (int v = u + 1; v < c->n; v++) {
                    if ((c->adj[u] >> v) & 1u) fprintf(f, " %d,%d", u, v);
                }
            }
            fprintf(f, "\n");
            tot_cands++;
        }
    }
    fclose(f);

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    printf("SA_DONE evals=%llu candidates=%d time=%.2fs\n", (unsigned long long)tot_evals, tot_cands, dt);
    return 0;
}
