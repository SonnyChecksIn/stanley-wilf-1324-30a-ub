/* Standalone Zero-Float Exact-Integer Verifier for Tao Row 30a Upper Bound (Av(1324)).
 * Compiles with: gcc -std=c99 -O3 -Wall -Wextra -Werror verify_30a_ub.c -o verify_30a_ub
 * ZERO floating-point types, ZERO libm (-lm), ZERO external libraries!
 * Author: Sonny
 *
 * Verifies:
 *   1. Strict zero-float JSON parsing (rejects any '.' or 'e'/'E' numeric literals, negative/zero values).
 *   2. Exact domino singularity bound: r0 > 0, r0^2 < x*y, and P(r0) <= M_hi * r0.
 *   3. Exact Holder inequality bound: M_hi^12 * K_hi^14 < C_hi^13.
 *   4. Exact dyadic upper bounds W_step_num (over 2^64), IQ_num (over 2^64), W_p_num (over 2^160).
 *   5. Exact DFS verification of ALL (3*2^s - 3) * 2^L strict prefix inequalities (strict '>' on
 *      both shift and Minkowski margins to absorb all finite |u|=L base terms!) and ALL 2*2^L
 *      strict inner splitting inequalities (strict '<' to absorb all finite |v|<s base terms!).
 */
#include <ctype.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* ==================== BigUInt (exact arbitrary-precision up to 4096 bits) ==================== */
#define BIG_MAX_LIMBS 64

typedef struct {
    uint64_t d[BIG_MAX_LIMBS];
    int len;
} BigUInt;

static void big_trim(BigUInt *a) {
    while (a->len > 0 && a->d[a->len - 1] == 0) a->len--;
}

static void big_from_u64(BigUInt *a, uint64_t v) {
    memset(a->d, 0, sizeof(a->d));
    if (v == 0) { a->len = 0; }
    else { a->d[0] = v; a->len = 1; }
}

static int big_cmp(const BigUInt *a, const BigUInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static void big_add(BigUInt *out, const BigUInt *a, const BigUInt *b) {
    BigUInt res;
    memset(&res, 0, sizeof(res));
    int n = (a->len > b->len) ? a->len : b->len;
    unsigned __int128 carry = 0;
    for (int i = 0; i < n; ++i) {
        unsigned __int128 s = carry;
        if (i < a->len) s += a->d[i];
        if (i < b->len) s += b->d[i];
        res.d[i] = (uint64_t)s;
        carry = s >> 64;
    }
    if (carry) {
        if (n >= BIG_MAX_LIMBS) { fprintf(stderr, "FATAL: BigUInt add overflow\n"); exit(3); }
        res.d[n++] = (uint64_t)carry;
    }
    res.len = n;
    big_trim(&res);
    *out = res;
}

static void big_mul(BigUInt *out, const BigUInt *a, const BigUInt *b) {
    BigUInt res;
    memset(&res, 0, sizeof(res));
    if (a->len == 0 || b->len == 0) { *out = res; return; }
    if (a->len + b->len > BIG_MAX_LIMBS) { fprintf(stderr, "FATAL: BigUInt mul overflow\n"); exit(3); }
    for (int i = 0; i < a->len; ++i) {
        unsigned __int128 carry = 0;
        for (int j = 0; j < b->len; ++j) {
            unsigned __int128 cur = (unsigned __int128)a->d[i] * (unsigned __int128)b->d[j]
                                    + res.d[i + j] + carry;
            res.d[i + j] = (uint64_t)cur;
            carry = cur >> 64;
        }
        int idx = i + b->len;
        while (carry) {
            if (idx >= BIG_MAX_LIMBS) { fprintf(stderr, "FATAL: BigUInt mul carry overflow\n"); exit(3); }
            unsigned __int128 cur = (unsigned __int128)res.d[idx] + carry;
            res.d[idx] = (uint64_t)cur;
            carry = cur >> 64;
            idx++;
        }
    }
    res.len = a->len + b->len;
    big_trim(&res);
    *out = res;
}

static void big_pow_u64(BigUInt *out, uint64_t base, int exp) {
    BigUInt res, b;
    big_from_u64(&res, 1);
    big_from_u64(&b, base);
    while (exp > 0) {
        if (exp & 1) big_mul(&res, &res, &b);
        exp >>= 1;
        if (exp > 0) big_mul(&b, &b, &b);
    }
    *out = res;
}

static void big_shl(BigUInt *out, const BigUInt *a, int shift_bits) {
    BigUInt res;
    memset(&res, 0, sizeof(res));
    if (a->len == 0) { *out = res; return; }
    int word_sh = shift_bits / 64;
    int bit_sh = shift_bits % 64;
    if (a->len + word_sh + (bit_sh ? 1 : 0) > BIG_MAX_LIMBS) {
        fprintf(stderr, "FATAL: BigUInt shl overflow\n"); exit(3);
    }
    uint64_t carry = 0;
    for (int i = 0; i < a->len; ++i) {
        uint64_t v = a->d[i];
        res.d[i + word_sh] = (v << bit_sh) | carry;
        carry = (bit_sh == 0) ? 0 : (v >> (64 - bit_sh));
    }
    res.len = a->len + word_sh;
    if (carry) res.d[res.len++] = carry;
    big_trim(&res);
    *out = res;
}

/* Exact ceiling division: q = ceil(a / b), using bit-by-bit long division (fast enough for setup!) */
static int big_bitlen(const BigUInt *a) {
    if (a->len == 0) return 0;
    uint64_t top = a->d[a->len - 1];
    int b = (a->len - 1) * 64;
    while (top) { top >>= 1; b++; }
    return b;
}

static void big_sub_inplace(BigUInt *a, const BigUInt *b) {
    unsigned __int128 borrow = 0;
    for (int i = 0; i < a->len; ++i) {
        unsigned __int128 ai = a->d[i];
        unsigned __int128 bi = (i < b->len) ? b->d[i] : 0;
        unsigned __int128 sub = bi + borrow;
        if (ai >= sub) { a->d[i] = (uint64_t)(ai - sub); borrow = 0; }
        else { a->d[i] = (uint64_t)((((unsigned __int128)1 << 64) + ai) - sub); borrow = 1; }
    }
    big_trim(a);
}

static void big_div_ceil(BigUInt *q_out, const BigUInt *num, const BigUInt *den) {
    if (den->len == 0) { fprintf(stderr, "FATAL: div by zero\n"); exit(3); }
    BigUInt q, r;
    big_from_u64(&q, 0);
    big_from_u64(&r, 0);
    int nbits = big_bitlen(num);
    for (int bit = nbits - 1; bit >= 0; --bit) {
        big_shl(&r, &r, 1);
        if ((num->d[bit / 64] >> (bit % 64)) & 1ULL) {
            if (r.len == 0) r.len = 1;
            r.d[0] |= 1ULL;
        }
        if (big_cmp(&r, den) >= 0) {
            big_sub_inplace(&r, den);
            int w = bit / 64;
            q.d[w] |= (1ULL << (bit % 64));
            if (w + 1 > q.len) q.len = w + 1;
        }
    }
    if (r.len > 0) {
        BigUInt one;
        big_from_u64(&one, 1);
        big_add(&q, &q, &one);
    }
    /* Explicit self-check: q * den >= num */
    BigUInt prod;
    big_mul(&prod, &q, den);
    if (big_cmp(&prod, num) < 0) { fprintf(stderr, "FATAL: div_ceil self-check failed\n"); exit(3); }
    *q_out = q;
}

/* ==================== Fast Exact Fixed-Width u384 (6 x uint64_t, 384 bits) ==================== */
typedef struct { uint64_t d[6]; } u384;

static inline u384 u384_zero(void) {
    u384 r = {{0, 0, 0, 0, 0, 0}};
    return r;
}

static inline u384 u384_from_u64(uint64_t v) {
    u384 r = {{v, 0, 0, 0, 0, 0}};
    return r;
}

static inline int u384_cmp(const u384 *a, const u384 *b) {
    for (int i = 5; i >= 0; --i) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static inline void u384_add_inplace(u384 *a, const u384 *b) {
    unsigned __int128 c = 0;
    for (int i = 0; i < 6; ++i) {
        unsigned __int128 s = (unsigned __int128)a->d[i] + b->d[i] + c;
        a->d[i] = (uint64_t)s;
        c = s >> 64;
    }
    if (c) { fprintf(stderr, "FATAL: u384 add overflow\n"); exit(3); }
}

static inline u384 u384_mul_u64(const u384 *a, uint64_t b) {
    u384 r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 6; ++i) {
        unsigned __int128 p = (unsigned __int128)a->d[i] * b + c;
        r.d[i] = (uint64_t)p;
        c = p >> 64;
    }
    if (c) { fprintf(stderr, "FATAL: u384 mul_u64 overflow\n"); exit(3); }
    return r;
}

/* Multiply u384 by u128 (lo, hi), checking zero overflow above 384 bits! */
static inline u384 u384_mul_u128(const u384 *a, uint64_t blo, uint64_t bhi) {
    u384 r = u384_mul_u64(a, blo);
    if (bhi != 0) {
        if (a->d[5] != 0) { fprintf(stderr, "FATAL: u384 mul_u128 overflow hi\n"); exit(3); }
        unsigned __int128 c = 0;
        for (int i = 0; i < 5; ++i) {
            unsigned __int128 p = (unsigned __int128)a->d[i] * bhi + r.d[i + 1] + c;
            r.d[i + 1] = (uint64_t)p;
            c = p >> 64;
        }
        if (c) { fprintf(stderr, "FATAL: u384 mul_u128 overflow carry\n"); exit(3); }
    }
    return r;
}

static inline u384 u384_shl64(const u384 *a) {
    if (a->d[5] != 0) { fprintf(stderr, "FATAL: u384 shl64 overflow\n"); exit(3); }
    u384 r = {{0, a->d[0], a->d[1], a->d[2], a->d[3], a->d[4]}};
    return r;
}

static inline u384 u384_shl160(const u384 *a) {
    /* Shift left by 160 bits = 2 limbs + 32 bits! Requires a < 2^224 (d[4]=d[5]=0, d[3] < 2^32). */
    if (a->d[5] != 0 || a->d[4] != 0 || (a->d[3] >> 32) != 0) {
        fprintf(stderr, "FATAL: u384 shl160 overflow\n"); exit(3);
    }
    u384 r = {{0, 0, 0, 0, 0, 0}};
    r.d[2] = (a->d[0] << 32);
    r.d[3] = (a->d[0] >> 32) | (a->d[1] << 32);
    r.d[4] = (a->d[1] >> 32) | (a->d[2] << 32);
    r.d[5] = (a->d[2] >> 32) | (a->d[3] << 32);
    return r;
}

/* Exact u64^7 in u384 (fits for any v < 2^54, since 54*7 = 378 < 384!) */
static inline u384 u64_pow7(uint64_t v) {
    if (v >= (1ULL << 50)) { fprintf(stderr, "FATAL: u64_pow7 input too large\n"); exit(3); }
    unsigned __int128 v2 = (unsigned __int128)v * v;
    /* v^3 = v2 * v (up to 150 bits) */
    uint64_t v2_lo = (uint64_t)v2, v2_hi = (uint64_t)(v2 >> 64);
    u384 r = u384_from_u64(v2_lo);
    r.d[1] = v2_hi;
    /* r = v^2; multiply by v^2 -> v^4, by v^2 -> v^6, by v -> v^7 */
    u384 v4 = u384_mul_u128(&r, v2_lo, v2_hi);
    u384 v6 = u384_mul_u128(&v4, v2_lo, v2_hi);
    return u384_mul_u64(&v6, v);
}

/* Exact smallest uint64_t r such that r^7 * 2^64 > rhs_u384 (STRICT '>'!).
 * Pure integer binary search (ZERO floats!).
 */
static inline uint64_t strict_root7_over_shl64(const u384 *rhs, uint64_t hint) {
    /* First bracket using hint or bit-length of rhs >> 64! */
    /* Find top bit of rhs */
    int top_bit = 0;
    for (int i = 5; i >= 0; --i) {
        if (rhs->d[i] != 0) {
            uint64_t w = rhs->d[i];
            int b = i * 64;
            while (w) { w >>= 1; b++; }
            top_bit = b;
            break;
        }
    }
    if (top_bit <= 64) return 2; /* rhs < 2^64 => 1^7 * 2^64 >= rhs; strict '>' => 2 */
    int eff_bits = top_bit - 64;
    uint64_t lo = (eff_bits > 7) ? (1ULL << ((eff_bits - 1) / 7)) : 1ULL;
    uint64_t hi = 1ULL << ((eff_bits + 6) / 7);
    if (hi <= lo) hi = lo + 2;

    /* Narrow using hint if valid */
    if (hint > lo && hint < hi) {
        u384 h7 = u64_pow7(hint);
        u384 h7s = u384_shl64(&h7);
        if (u384_cmp(&h7s, rhs) > 0) {
            /* Check hint - 1 */
            u384 hm7 = u64_pow7(hint - 1);
            u384 hm7s = u384_shl64(&hm7);
            if (u384_cmp(&hm7s, rhs) <= 0) return hint;
            hi = hint;
            /* Check hint - 16 to tighten lo */
            if (hint > 16 && hint - 16 > lo) {
                u384 t7 = u64_pow7(hint - 16);
                u384 t7s = u384_shl64(&t7);
                if (u384_cmp(&t7s, rhs) <= 0) lo = hint - 16;
            }
        } else {
            lo = hint;
            if (hint + 16 < hi) {
                u384 t7 = u64_pow7(hint + 16);
                u384 t7s = u384_shl64(&t7);
                if (u384_cmp(&t7s, rhs) > 0) hi = hint + 16;
            }
        }
    }
    while (lo + 1 < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        u384 m7 = u64_pow7(mid);
        u384 m7s = u384_shl64(&m7);
        if (u384_cmp(&m7s, rhs) > 0) hi = mid;
        else lo = mid;
    }
    return hi;
}

/* Exact smallest uint64_t r such that r^7 >= rhs_u384 (for base0). */
static inline uint64_t ceil_root7_u384(const u384 *rhs) {
    int top_bit = 0;
    for (int i = 5; i >= 0; --i) {
        if (rhs->d[i] != 0) {
            uint64_t w = rhs->d[i];
            int b = i * 64;
            while (w) { w >>= 1; b++; }
            top_bit = b;
            break;
        }
    }
    if (top_bit == 0) return 0;
    uint64_t lo = (top_bit > 7) ? (1ULL << ((top_bit - 1) / 7)) : 0ULL;
    uint64_t hi = 1ULL << ((top_bit + 6) / 7);
    if (hi <= lo) hi = lo + 2;
    while (lo + 1 < hi) {
        uint64_t mid = lo + ((hi - lo) >> 1);
        u384 m7 = u64_pow7(mid);
        if (u384_cmp(&m7, rhs) >= 0) hi = mid;
        else lo = mid;
    }
    return hi;
}

/* ==================== Strict Zero-Float JSON Parser ==================== */
typedef struct {
    int k, L, s;
    uint64_t x_n, x_d, y_n, y_d, r0_n, r0_d, M_n, M_d, K_n, K_d, C_n, C_d;
    uint64_t *H0;
    uint64_t *H1;
    int len_H0, len_H1;
} Cert;

static int scan_for_json_floats(const char *buf, size_t n) {
    /* Reject ANY '.' or 'e'/'E' outside double-quoted strings! */
    int in_str = 0;
    for (size_t i = 0; i < n; ++i) {
        char c = buf[i];
        if (c == '"' && (i == 0 || buf[i - 1] != '\\')) { in_str = !in_str; continue; }
        if (!in_str) {
            if (c == '.' || c == 'e' || c == 'E') return 1;
        }
    }
    return 0;
}

static const char *find_key(const char *buf, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(buf, pat);
    if (!p) return NULL;
    p += strlen(pat);
    while (*p && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    if (*p != ':') return NULL;
    p++;
    while (*p && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    return p;
}

static int parse_pos_u64(const char **pp, uint64_t *out) {
    const char *p = *pp;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == '-' || !isdigit((unsigned char)*p)) return 0;
    uint64_t v = 0;
    while (isdigit((unsigned char)*p)) {
        uint64_t d = (uint64_t)(*p - '0');
        if (v > (UINT64_MAX - d) / 10) return 0;
        v = v * 10 + d;
        p++;
    }
    if (*p == '.' || *p == 'e' || *p == 'E') return 0;
    if (v == 0) return 0;
    *out = v;
    *pp = p;
    return 1;
}

static int parse_pair_u64(const char *buf, const char *key, uint64_t *n, uint64_t *d) {
    const char *p = find_key(buf, key);
    if (!p || *p != '[') return 0;
    p++;
    if (!parse_pos_u64(&p, n)) return 0;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ',') return 0;
    p++;
    if (!parse_pos_u64(&p, d)) return 0;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ']') return 0;
    return 1;
}

static int parse_u64_array(const char *buf, const char *key, uint64_t **arr_out, int *len_out) {
    const char *p = find_key(buf, key);
    if (!p || *p != '[') return 0;
    p++;
    int cap = 1024, len = 0;
    uint64_t *arr = (uint64_t *)malloc((size_t)cap * sizeof(uint64_t));
    if (!arr) return 0;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == ']') { free(arr); return 0; }
    for (;;) {
        uint64_t v;
        if (!parse_pos_u64(&p, &v)) { free(arr); return 0; }
        if (len == cap) {
            cap *= 2;
            uint64_t *na = (uint64_t *)realloc(arr, (size_t)cap * sizeof(uint64_t));
            if (!na) { free(arr); return 0; }
            arr = na;
        }
        arr[len++] = v;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ',') { p++; continue; }
        if (*p == ']') break;
        free(arr);
        return 0;
    }
    *arr_out = arr;
    *len_out = len;
    return 1;
}

static int load_cert(const char *path, Cert *C) {
    memset(C, 0, sizeof(*C));
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "FAIL: cannot open %s\n", path); return 0; }
    fseek(fp, 0, SEEK_END);
    long fsz = ftell(fp);
    if (fsz <= 0 || fsz > 10 * 1024 * 1024) { fclose(fp); fprintf(stderr, "FAIL: bad file size\n"); return 0; }
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)fsz + 1);
    if (!buf) { fclose(fp); return 0; }
    if (fread(buf, 1, (size_t)fsz, fp) != (size_t)fsz) { free(buf); fclose(fp); return 0; }
    buf[fsz] = '\0';
    fclose(fp);

    if (scan_for_json_floats(buf, (size_t)fsz)) {
        fprintf(stderr, "FAIL: floating-point literal detected in certificate JSON!\n");
        free(buf);
        return 0;
    }
    uint64_t kv, Lv, sv;
    const char *pk = find_key(buf, "k");
    const char *pL = find_key(buf, "L");
    const char *ps = find_key(buf, "s");
    if (!pk || !pL || !ps || !parse_pos_u64(&pk, &kv) || !parse_pos_u64(&pL, &Lv) || !parse_pos_u64(&ps, &sv)) {
        fprintf(stderr, "FAIL: invalid k, L, or s\n"); free(buf); return 0;
    }
    if (kv != 7 || Lv < 2 || Lv > 16 || sv < 2 || sv > 16) {
        fprintf(stderr, "FAIL: unsupported k=%" PRIu64 ", L=%" PRIu64 ", s=%" PRIu64 "\n", kv, Lv, sv);
        free(buf); return 0;
    }
    C->k = (int)kv; C->L = (int)Lv; C->s = (int)sv;

    if (!parse_pair_u64(buf, "x", &C->x_n, &C->x_d) ||
        !parse_pair_u64(buf, "y", &C->y_n, &C->y_d) ||
        !parse_pair_u64(buf, "r0", &C->r0_n, &C->r0_d) ||
        !parse_pair_u64(buf, "M_hi", &C->M_n, &C->M_d) ||
        !parse_pair_u64(buf, "K_hi", &C->K_n, &C->K_d) ||
        !parse_pair_u64(buf, "C_hi", &C->C_n, &C->C_d)) {
        fprintf(stderr, "FAIL: invalid rational parameters\n"); free(buf); return 0;
    }
    if (!parse_u64_array(buf, "H0", &C->H0, &C->len_H0) ||
        !parse_u64_array(buf, "H1", &C->H1, &C->len_H1)) {
        fprintf(stderr, "FAIL: invalid H0 or H1 array\n");
        free(C->H0); free(C->H1); free(buf); return 0;
    }
    free(buf);
    int N = 1 << C->L;
    if (C->len_H0 != N || C->len_H1 != N) {
        fprintf(stderr, "FAIL: H0/H1 length mismatch (got %d,%d expect %d)\n", C->len_H0, C->len_H1, N);
        free(C->H0); free(C->H1); return 0;
    }
    return 1;
}

/* ==================== Global DFS State for Exact Verification ==================== */
static int g_L, g_s, g_N, g_mask;
static int *g_next0, *g_next1, *g_u0_is_0, *g_wtype;
static uint64_t g_Wstep[3];          /* over 2^64 */
static uint64_t g_Wp_lo[20][12];     /* over 2^160 (low 64 bits) */
static uint64_t g_Wp_hi[20][12];     /* over 2^160 (high 64 bits) */
static uint64_t *g_base0, *g_base1;
static uint64_t **g_NA_stk, **g_NB_stk;
static u384 *g_acc0, *g_acc1;
static uint64_t g_prefix_checks = 0;

static void verify_dfs(int m, int first_b, int ones, int runs) {
    const uint64_t *add = (m == 1) ? (first_b == 0 ? g_base0 : g_base1) : g_NA_stk[m - 1];
    uint64_t *arrA = g_NA_stk[m];
    uint64_t *arrB = g_NB_stk[m];
    int N = g_N;

    /* Initialize warm guess (integer only: 3/2 * add) */
    if (first_b == 0) {
        for (int a = 0; a < N; ++a) arrA[a] = add[a] + (add[a] >> 1) + 2;
        for (int sw = 0; sw < 250; ++sw) {
            int changed = 0;
            for (int a = 0; a < N; ++a) {
                u384 s0 = u64_pow7(arrA[g_next0[a]]);
                u384 s1 = u64_pow7(arrA[g_next1[a]]);
                u384_add_inplace(&s0, &s1);
                u384 rhs = u384_mul_u64(&s0, g_Wstep[g_wtype[a]]);
                uint64_t hint = (arrA[a] > add[a]) ? (arrA[a] - add[a]) : 2;
                uint64_t sh = strict_root7_over_shl64(&rhs, hint);
                uint64_t nv = sh + add[a] + 1; /* strict '+' margin for |u|=L base term */
                if (nv != arrA[a]) { arrA[a] = nv; changed = 1; }
            }
            if (!changed) break;
        }
        /* EXPLICIT ZERO-TRUST VERIFICATION of every state a = 0..N-1! */
        for (int a = 0; a < N; ++a) {
            if (arrA[a] <= add[a]) { fprintf(stderr, "FAIL: arrA <= add\n"); exit(2); }
            uint64_t diff = arrA[a] - add[a] - 1; /* leaves strict margin >= 1! */
            u384 lhs = u64_pow7(diff);
            u384 lhss = u384_shl64(&lhs);
            u384 s0 = u64_pow7(arrA[g_next0[a]]);
            u384 s1 = u64_pow7(arrA[g_next1[a]]);
            u384_add_inplace(&s0, &s1);
            u384 rhs = u384_mul_u64(&s0, g_Wstep[g_wtype[a]]);
            if (u384_cmp(&lhss, &rhs) <= 0) {
                fprintf(stderr, "FAIL: strict prefix A inequality violated at m=%d, a=%d\n", m, a);
                exit(2);
            }
            g_prefix_checks++;
        }
    } else {
        for (int a = 0; a < N; ++a) {
            arrB[a] = (add[a] >> 1) + 2;
            arrA[a] = arrB[a] + add[a] + 1;
        }
        for (int sw = 0; sw < 250; ++sw) {
            int changed = 0;
            for (int a = 0; a < N; ++a) {
                uint64_t v0 = g_u0_is_0[a] ? arrA[g_next0[a]] : arrB[g_next0[a]];
                uint64_t v1 = g_u0_is_0[a] ? arrA[g_next1[a]] : arrB[g_next1[a]];
                u384 s0 = u64_pow7(v0);
                u384 s1 = u64_pow7(v1);
                u384_add_inplace(&s0, &s1);
                u384 rhs = u384_mul_u64(&s0, g_Wstep[g_wtype[a]]);
                uint64_t sh = strict_root7_over_shl64(&rhs, arrB[a]);
                uint64_t nvA = sh + add[a] + 1; /* strict margin >= 1 on A too! */
                if (sh != arrB[a] || nvA != arrA[a]) {
                    arrB[a] = sh;
                    arrA[a] = nvA;
                    changed = 1;
                }
            }
            if (!changed) break;
        }
        /* EXPLICIT ZERO-TRUST VERIFICATION of BOTH B and A strict inequalities! */
        for (int a = 0; a < N; ++a) {
            uint64_t v0 = g_u0_is_0[a] ? arrA[g_next0[a]] : arrB[g_next0[a]];
            uint64_t v1 = g_u0_is_0[a] ? arrA[g_next1[a]] : arrB[g_next1[a]];
            u384 s0 = u64_pow7(v0);
            u384 s1 = u64_pow7(v1);
            u384_add_inplace(&s0, &s1);
            u384 rhs = u384_mul_u64(&s0, g_Wstep[g_wtype[a]]);
            u384 lhsB = u64_pow7(arrB[a]);
            u384 lhsBs = u384_shl64(&lhsB);
            if (u384_cmp(&lhsBs, &rhs) <= 0) {
                fprintf(stderr, "FAIL: strict prefix B inequality violated at m=%d, a=%d\n", m, a);
                exit(2);
            }
            if (arrA[a] <= arrB[a] + add[a]) {
                fprintf(stderr, "FAIL: strict prefix A > B + add violated at m=%d, a=%d\n", m, a);
                exit(2);
            }
            g_prefix_checks += 2;
        }
    }

    if (m == g_s) {
        uint64_t wlo = g_Wp_lo[ones][runs];
        uint64_t whi = g_Wp_hi[ones][runs];
        u384 *dst = (first_b == 0) ? g_acc0 : g_acc1;
        for (int a = 0; a < N; ++a) {
            u384 a7 = u64_pow7(arrA[a]);
            u384 term = u384_mul_u128(&a7, wlo, whi);
            u384_add_inplace(&dst[a], &term);
        }
        return;
    }

    verify_dfs(m + 1, 0, ones, runs);
    verify_dfs(m + 1, 1, ones + 1, runs + (first_b == 0 ? 1 : 0));
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <cert_30a_ub.json>\n", argv[0]);
        return 1;
    }
    clock_t t0 = clock();
    Cert C;
    if (!load_cert(argv[1], &C)) return 2;

    /* ==================== Check 1: Exact Domino Singularity Bound M_hi ==================== */
    /* 1a. r0^2 < x*y  <==>  r0_n^2 * x_d * y_d < x_n * y_n * r0_d^2 */
    BigUInt lhs1, rhs1, t1, t2, t3;
    big_pow_u64(&t1, C.r0_n, 2);
    big_from_u64(&t2, C.x_d); big_mul(&lhs1, &t1, &t2);
    big_from_u64(&t2, C.y_d); big_mul(&lhs1, &lhs1, &t2);
    big_from_u64(&t1, C.x_n);
    big_from_u64(&t2, C.y_n); big_mul(&rhs1, &t1, &t2);
    big_pow_u64(&t2, C.r0_d, 2); big_mul(&rhs1, &rhs1, &t2);
    if (big_cmp(&lhs1, &rhs1) >= 0) {
        fprintf(stderr, "FAIL: domino check r0^2 < x*y violated!\n"); return 2;
    }

    /* 1b. x*y + (2 + x)*r0 + 3*r0^2 + r0^3/y <= M_hi * r0
     * Multiply through by D = x_d * y_n * y_d * r0_d^3 * M_d!
     * Term1 (x*y * D)        = x_n * y_n^2 * r0_d^3 * M_d
     * Term2 ((2+x)*r0 * D)   = (2*x_d + x_n) * y_n * y_d * r0_n * r0_d^2 * M_d
     * Term3 (3*r0^2 * D)     = 3 * x_d * y_n * y_d * r0_n^2 * r0_d * M_d
     * Term4 (r0^3/y * D)     = x_d * y_d^2 * r0_n^3 * M_d
     * RHS   (M_hi * r0 * D)  = M_n * x_d * y_n * y_d * r0_n * r0_d^2
     */
    BigUInt sumP, term, b_xd, b_xn, b_yd, b_yn, b_rn, b_rd, b_Md, b_Mn;
    big_from_u64(&b_xd, C.x_d); big_from_u64(&b_xn, C.x_n);
    big_from_u64(&b_yd, C.y_d); big_from_u64(&b_yn, C.y_n);
    big_from_u64(&b_rn, C.r0_n); big_from_u64(&b_rd, C.r0_d);
    big_from_u64(&b_Md, C.M_d); big_from_u64(&b_Mn, C.M_n);

    big_from_u64(&sumP, 0);
    /* Term1 */
    big_pow_u64(&t1, C.y_n, 2); big_mul(&term, &b_xn, &t1);
    big_pow_u64(&t2, C.r0_d, 3); big_mul(&term, &term, &t2);
    big_mul(&term, &term, &b_Md);
    big_add(&sumP, &sumP, &term);
    /* Term2 */
    big_from_u64(&t1, 2 * C.x_d + C.x_n);
    big_mul(&term, &t1, &b_yn); big_mul(&term, &term, &b_yd);
    big_mul(&term, &term, &b_rn);
    big_pow_u64(&t2, C.r0_d, 2); big_mul(&term, &term, &t2);
    big_mul(&term, &term, &b_Md);
    big_add(&sumP, &sumP, &term);
    /* Term3 */
    big_from_u64(&t1, 3);
    big_mul(&term, &t1, &b_xd); big_mul(&term, &term, &b_yn); big_mul(&term, &term, &b_yd);
    big_pow_u64(&t2, C.r0_n, 2); big_mul(&term, &term, &t2);
    big_mul(&term, &term, &b_rd); big_mul(&term, &term, &b_Md);
    big_add(&sumP, &sumP, &term);
    /* Term4 */
    big_pow_u64(&t1, C.y_d, 2); big_mul(&term, &b_xd, &t1);
    big_pow_u64(&t2, C.r0_n, 3); big_mul(&term, &term, &t2);
    big_mul(&term, &term, &b_Md);
    big_add(&sumP, &sumP, &term);
    /* RHS */
    big_mul(&rhs1, &b_Mn, &b_xd); big_mul(&rhs1, &rhs1, &b_yn); big_mul(&rhs1, &rhs1, &b_yd);
    big_mul(&rhs1, &rhs1, &b_rn);
    big_pow_u64(&t2, C.r0_d, 2); big_mul(&rhs1, &rhs1, &t2);
    if (big_cmp(&sumP, &rhs1) > 0) {
        fprintf(stderr, "FAIL: domino singularity inequality P(r0) <= M_hi * r0 violated!\n");
        return 2;
    }

    /* ==================== Check 2: Exact Holder Inequality M_hi^12 * K_hi^14 < C_hi^13 ==================== */
    BigUInt h_lhs, h_rhs;
    big_pow_u64(&t1, C.M_n, 12); big_pow_u64(&t2, C.K_n, 14); big_pow_u64(&t3, C.C_d, 13);
    big_mul(&h_lhs, &t1, &t2); big_mul(&h_lhs, &h_lhs, &t3);
    big_pow_u64(&t1, C.C_n, 13); big_pow_u64(&t2, C.M_d, 12); big_pow_u64(&t3, C.K_d, 14);
    big_mul(&h_rhs, &t1, &t2); big_mul(&h_rhs, &h_rhs, &t3);
    if (big_cmp(&h_lhs, &h_rhs) >= 0) {
        fprintf(stderr, "FAIL: Holder bound M_hi^12 * K_hi^14 < C_hi^13 violated!\n");
        return 2;
    }

    /* ==================== Check 3: Exact Dyadic Upper Bounds on Weights ==================== */
    BigUInt Kn7, Kd7, xn6, xd6, yn6, yd6, num, den, qres;
    big_pow_u64(&Kn7, C.K_n, 7); big_pow_u64(&Kd7, C.K_d, 7);
    big_pow_u64(&xn6, C.x_n, 6); big_pow_u64(&xd6, C.x_d, 6);
    big_pow_u64(&yn6, C.y_n, 6); big_pow_u64(&yd6, C.y_d, 6);

    /* Wstep[0] = ceil(2^64 * Kd^7 / Kn^7) */
    big_shl(&num, &Kd7, 64);
    big_div_ceil(&qres, &num, &Kn7);
    if (qres.len > 1) { fprintf(stderr, "FAIL: Wstep[0] > 64 bits\n"); return 2; }
    g_Wstep[0] = qres.d[0];

    /* Wstep[1] = ceil(2^64 * Kd^7 * xd^6 / (Kn^7 * xn^6)) */
    big_mul(&t1, &Kd7, &xd6); big_shl(&num, &t1, 64);
    big_mul(&den, &Kn7, &xn6);
    big_div_ceil(&qres, &num, &den);
    if (qres.len > 1) { fprintf(stderr, "FAIL: Wstep[1] > 64 bits\n"); return 2; }
    g_Wstep[1] = qres.d[0];

    /* Wstep[2] = ceil(2^64 * Kd^7 * xd^6 * yd^6 / (Kn^7 * xn^6 * yn^6)) */
    big_mul(&t1, &Kd7, &xd6); big_mul(&t1, &t1, &yd6); big_shl(&num, &t1, 64);
    big_mul(&den, &Kn7, &xn6); big_mul(&den, &den, &yn6);
    big_div_ceil(&qres, &num, &den);
    if (qres.len > 1) { fprintf(stderr, "FAIL: Wstep[2] > 64 bits\n"); return 2; }
    g_Wstep[2] = qres.d[0];

    /* IQ_num = ceil(2^64 * yn^6 / yd^6) */
    big_shl(&num, &yn6, 64);
    big_div_ceil(&qres, &num, &yd6);
    if (qres.len > 1) { fprintf(stderr, "FAIL: IQ_num > 64 bits\n"); return 2; }
    uint64_t IQ_num = qres.d[0];

    /* Prefix weights W_p_num[ones][runs] = ceil(2^160 * (Kd/Kn)^{7s} * (xd/xn)^{6*ones} * (yd/yn)^{6*runs}) */
    BigUInt Kds, Kns;
    big_pow_u64(&Kds, C.K_d, 7 * C.s);
    big_pow_u64(&Kns, C.K_n, 7 * C.s);
    for (int ones = 0; ones <= C.s; ++ones) {
        BigUInt xdo, xno;
        big_pow_u64(&xdo, C.x_d, 6 * ones);
        big_pow_u64(&xno, C.x_n, 6 * ones);
        for (int runs = 0; runs <= (C.s + 1) / 2; ++runs) {
            BigUInt ydr, ynr;
            big_pow_u64(&ydr, C.y_d, 6 * runs);
            big_pow_u64(&ynr, C.y_n, 6 * runs);
            big_mul(&t1, &Kds, &xdo); big_mul(&t1, &t1, &ydr);
            big_shl(&num, &t1, 160);
            big_mul(&den, &Kns, &xno); big_mul(&den, &den, &ynr);
            big_div_ceil(&qres, &num, &den);
            if (qres.len > 2) { fprintf(stderr, "FAIL: W_p > 128 bits\n"); return 2; }
            g_Wp_lo[ones][runs] = (qres.len >= 1) ? qres.d[0] : 0;
            g_Wp_hi[ones][runs] = (qres.len >= 2) ? qres.d[1] : 0;
        }
    }

    /* ==================== Check 4: Setup States & Exact base0, base1 ==================== */
    g_L = C.L; g_s = C.s; g_N = 1 << C.L; g_mask = g_N - 1;
    g_next0 = (int *)malloc((size_t)g_N * sizeof(int));
    g_next1 = (int *)malloc((size_t)g_N * sizeof(int));
    g_u0_is_0 = (int *)malloc((size_t)g_N * sizeof(int));
    g_wtype = (int *)malloc((size_t)g_N * sizeof(int));
    g_base0 = (uint64_t *)malloc((size_t)g_N * sizeof(uint64_t));
    g_base1 = (uint64_t *)malloc((size_t)g_N * sizeof(uint64_t));
    g_acc0 = (u384 *)calloc((size_t)g_N, sizeof(u384));
    g_acc1 = (u384 *)calloc((size_t)g_N, sizeof(u384));
    g_NA_stk = (uint64_t **)malloc((size_t)(g_s + 1) * sizeof(uint64_t *));
    g_NB_stk = (uint64_t **)malloc((size_t)(g_s + 1) * sizeof(uint64_t *));
    for (int m = 0; m <= g_s; ++m) {
        g_NA_stk[m] = (uint64_t *)malloc((size_t)g_N * sizeof(uint64_t));
        g_NB_stk[m] = (uint64_t *)malloc((size_t)g_N * sizeof(uint64_t));
    }

    for (int a = 0; a < g_N; ++a) {
        g_next0[a] = (a << 1) & g_mask;
        g_next1[a] = g_next0[a] | 1;
        int u0 = (a >> (g_L - 1)) & 1;
        int u1 = (a >> (g_L - 2)) & 1;
        g_u0_is_0[a] = (u0 == 0);
        g_wtype[a] = (u0 == 0) ? 0 : ((u1 == 0) ? 2 : 1);

        u384 h0k = u64_pow7(C.H0[a]);
        u384 h1k = u64_pow7(C.H1[a]);
        /* base0: base0^7 >= H0^7 + H1^7 */
        u384 sum0 = h0k;
        u384_add_inplace(&sum0, &h1k);
        g_base0[a] = ceil_root7_u384(&sum0);
        u384 chk0 = u64_pow7(g_base0[a]);
        if (u384_cmp(&chk0, &sum0) < 0) { fprintf(stderr, "FAIL: base0 check\n"); return 2; }

        /* base1: base1^7 * 2^64 > H0^7 * 2^64 + H1^7 * IQ_num */
        u384 term0 = u384_shl64(&h0k);
        u384 term1 = u384_mul_u64(&h1k, IQ_num);
        u384_add_inplace(&term0, &term1);
        g_base1[a] = strict_root7_over_shl64(&term0, g_base0[a]);
        u384 chk1 = u64_pow7(g_base1[a]);
        u384 chk1s = u384_shl64(&chk1);
        if (u384_cmp(&chk1s, &term0) <= 0) { fprintf(stderr, "FAIL: base1 check\n"); return 2; }
    }

    /* ==================== Check 5: DFS Exact Prefix & Inner Splitting Verification ==================== */
    verify_dfs(1, 0, 0, 0);
    verify_dfs(1, 1, 1, 1);

    /* EXPLICIT STRICT INNER CHECKS: acc0[a] < H0[a]^7 * 2^160 and acc1[a] < H1[a]^7 * 2^160! */
    int inner_pass = 0;
    for (int a = 0; a < g_N; ++a) {
        u384 h0k = u64_pow7(C.H0[a]);
        u384 lim0 = u384_shl160(&h0k);
        if (u384_cmp(&g_acc0[a], &lim0) >= 0) {
            fprintf(stderr, "FAIL: inner H0 inequality violated at state %d!\n", a);
            return 2;
        }
        u384 h1k = u64_pow7(C.H1[a]);
        u384 lim1 = u384_shl160(&h1k);
        if (u384_cmp(&g_acc1[a], &lim1) >= 0) {
            fprintf(stderr, "FAIL: inner H1 inequality violated at state %d!\n", a);
            return 2;
        }
        inner_pass += 2;
    }

    clock_t dt_ticks = clock() - t0;
    uint64_t elapsed_ms = (uint64_t)((dt_ticks * 1000LL) / CLOCKS_PER_SEC);
    printf("PASS [C99 ZERO-FLOAT]: C_30 < %" PRIu64 "/%" PRIu64
           " | L=%d (%d states), s=%d | prefix_checks=%" PRIu64 " | inner_checks=%d | %" PRIu64 " ms\n",
           C.C_n, C.C_d, C.L, g_N, C.s, g_prefix_checks, inner_pass, elapsed_ms);

    for (int m = 0; m <= g_s; ++m) { free(g_NA_stk[m]); free(g_NB_stk[m]); }
    free(g_NA_stk); free(g_NB_stk);
    free(g_next0); free(g_next1); free(g_u0_is_0); free(g_wtype);
    free(g_base0); free(g_base1); free(g_acc0); free(g_acc1);
    free(C.H0); free(C.H1);
    return 0;
}
