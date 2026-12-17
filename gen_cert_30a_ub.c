/* Exact-Integer Certificate Generator for Tao Row 30a UB (Joint L^7 Block-Minkowski).
 * Produces cert_30a_ub.json with ZERO floating-point numbers (exact rational fractions + integer H0, H1).
 * Note: this generator uses float64 ONLY to discover the integer witness (H0, H1);
 * all mathematical certification is performed independently with ZERO floats by
 * verify_30a_ub.c (standalone ISO C99) and verify_30a_ub.py (pure Python stdlib).
 * Author: Sonny
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static inline double pow7(double v) {
    double v2 = v * v;
    double v4 = v2 * v2;
    return v4 * v2 * v;
}

static inline double root7_fast(double x, double guess) {
    if (x <= 0.0) return 0.0;
    if (guess > 0.0) {
        double y7 = pow7(guess);
        if (y7 > 0.8 * x && y7 < 1.25 * x) {
            double y = guess;
            for (int i = 0; i < 2; ++i) {
                double y2 = y * y;
                double y6 = y2 * y2 * y2;
                y = (6.0 * y + x / y6) * (1.0 / 7.0);
            }
            return y;
        }
    }
    return pow(x, 1.0 / 7.0);
}

int main(int argc, char **argv) {
    /* Default: L = 8, s = 12 (256 states, 12,285 prefix keys, 3,144,960 state-prefix checks)
     * Exact rationals:
     *   x = 157 / 200  (0.785)
     *   y = 113 / 125  (0.904)
     *   r0 = 42748148 / 100000000
     *   M_hi = 592954443 / 100000000  (5.92954443 > 5.9295444219...)
     *   For L=8, s=12: converged K = 2.33677556 -> pick K_hi = 23368 / 10000 = 2921 / 1250 = 2.3368!
     *     (M_hi^12 * K_hi^14)^(1/13) = 12.8983808... < 128984 / 10000 = 16123 / 1250 = 12.8984!
     *   For L=9, s=12: converged K = 2.33656203 -> pick K_hi = 233658 / 100000 = 116829 / 50000!
     *     (M_hi^12 * K_hi^14)^(1/13) = 12.8970729... < 128971 / 10000 = 12.8971!
     */
    int L = (argc > 1) ? atoi(argv[1]) : 8;
    int s = (argc > 2) ? atoi(argv[2]) : 12;
    long long K_num = (argc > 3) ? atoll(argv[3]) : 2921;
    long long K_den = (argc > 4) ? atoll(argv[4]) : 1250;
    long long C_num = (argc > 5) ? atoll(argv[5]) : 16123;
    long long C_den = (argc > 6) ? atoll(argv[6]) : 1250;
    const char *out_path = (argc > 7) ? argv[7] : "cert_30a_ub.json";

    long long x_num = 157, x_den = 200;
    long long y_num = 113, y_den = 125;
    long long r0_num = 42444723, r0_den = 100000000;
    long long M_num = 592954443, M_den = 100000000;

    double x = (double)x_num / (double)x_den;
    double y = (double)y_num / (double)y_den;
    double K_hi = (double)K_num / (double)K_den;
    double t = pow(x, -6.0);
    double q = pow(y, -6.0);
    double inv_q = 1.0 / q;
    double z = pow(K_hi, -7.0);
    double zs = pow(z, (double)s);

    int N = 1 << L;
    int mask = N - 1;
    int nA = (1 << (s + 1)) - 2;
    int nB = (1 << s) - 1;

    int *first_bit = (int *)malloc((size_t)nA * sizeof(int));
    int *tail_ia = (int *)malloc((size_t)nA * sizeof(int));
    int *b_of_a = (int *)malloc((size_t)nA * sizeof(int));
    int n_s0 = 1 << (s - 1), n_s1 = 1 << (s - 1);
    int *s0_idx = (int *)malloc((size_t)n_s0 * sizeof(int));
    int *s1_idx = (int *)malloc((size_t)n_s1 * sizeof(int));
    double *w_s0 = (double *)malloc((size_t)n_s0 * sizeof(double));
    double *w_s1 = (double *)malloc((size_t)n_s1 * sizeof(double));

    int c0 = 0, c1 = 0;
    for (int m = 1; m <= s; ++m) {
        int offA = (1 << m) - 2;
        int offB = (1 << (m - 1)) - 1;
        int offPrev = (m > 1) ? ((1 << (m - 1)) - 2) : -1;
        int half = 1 << (m - 1);
        for (int bits = 0; bits < (1 << m); ++bits) {
            int ia = offA + bits;
            int fb = (bits >> (m - 1)) & 1;
            first_bit[ia] = fb;
            tail_ia[ia] = (m == 1) ? -1 : (offPrev + (bits & (half - 1)));
            b_of_a[ia] = fb ? (offB + (bits & (half - 1))) : -1;
            if (m == s) {
                int ones = 0, runs = 0, prev = 0;
                for (int b = m - 1; b >= 0; --b) {
                    int bit = (bits >> b) & 1;
                    if (bit) { ones++; if (!prev) runs++; }
                    prev = bit;
                }
                double w = pow(t, (double)ones) * pow(q, (double)runs);
                if (fb == 0) { s0_idx[c0] = ia; w_s0[c0] = w; c0++; }
                else         { s1_idx[c1] = ia; w_s1[c1] = w; c1++; }
            }
        }
    }

    int *next0 = (int *)malloc((size_t)N * sizeof(int));
    int *next1 = (int *)malloc((size_t)N * sizeof(int));
    int *u0_is_0 = (int *)malloc((size_t)N * sizeof(int));
    double *w_step = (double *)malloc((size_t)N * sizeof(double));
    for (int a = 0; a < N; ++a) {
        next0[a] = (a << 1) & mask;
        next1[a] = next0[a] | 1;
        int u0 = (a >> (L - 1)) & 1;
        int u1 = (a >> (L - 2)) & 1;
        u0_is_0[a] = (u0 == 0);
        if (u0 == 0) w_step[a] = z;
        else if (u1 == 0) w_step[a] = z * t * q;
        else w_step[a] = z * t;
    }

    double *H0 = (double *)malloc((size_t)N * sizeof(double));
    double *H1 = (double *)malloc((size_t)N * sizeof(double));
    double *H0_new = (double *)malloc((size_t)N * sizeof(double));
    double *H1_new = (double *)malloc((size_t)N * sizeof(double));
    double *base0 = (double *)malloc((size_t)N * sizeof(double));
    double *base1 = (double *)malloc((size_t)N * sizeof(double));
    double *NA = (double *)malloc((size_t)nA * (size_t)N * sizeof(double));
    double *NB = (double *)malloc((size_t)nB * (size_t)N * sizeof(double));

    for (int a = 0; a < N; ++a) { H0[a] = 1.0; H1[a] = 1.0; }
    for (size_t i = 0; i < (size_t)nA * (size_t)N; ++i) NA[i] = 1.5;
    for (size_t i = 0; i < (size_t)nB * (size_t)N; ++i) NB[i] = 0.5;

    double rlo = 0.0, rhi = 2.0;
    for (int it = 0; it < 120; ++it) {
        for (int a = 0; a < N; ++a) {
            double h0k = pow7(H0[a]);
            double h1k = pow7(H1[a]);
            base0[a] = pow(h0k + h1k, 1.0 / 7.0);
            base1[a] = pow(h0k + inv_q * h1k, 1.0 / 7.0);
            H0_new[a] = 0.0;
            H1_new[a] = 0.0;
        }
        int n_inner = (it < 5) ? 6 : 3;
        for (int ia = 0; ia < nA; ++ia) {
            int fb = first_bit[ia];
            int tia = tail_ia[ia];
            const double *add = (tia < 0) ? (fb == 0 ? base0 : base1) : (NA + (size_t)tia * (size_t)N);
            double *arrA = NA + (size_t)ia * (size_t)N;
            if (fb == 0) {
                for (int sw = 0; sw < n_inner; ++sw) {
                    for (int a = 0; a < N; ++a) {
                        double xval = w_step[a] * (pow7(arrA[next0[a]]) + pow7(arrA[next1[a]]));
                        arrA[a] = root7_fast(xval, arrA[a] - add[a]) + add[a];
                    }
                }
            } else {
                double *arrB = NB + (size_t)b_of_a[ia] * (size_t)N;
                for (int sw = 0; sw < n_inner; ++sw) {
                    for (int a = 0; a < N; ++a) {
                        double v0 = u0_is_0[a] ? arrA[next0[a]] : arrB[next0[a]];
                        double v1 = u0_is_0[a] ? arrA[next1[a]] : arrB[next1[a]];
                        double xval = w_step[a] * (pow7(v0) + pow7(v1));
                        double sh = root7_fast(xval, arrB[a]);
                        arrB[a] = sh;
                        arrA[a] = sh + add[a];
                    }
                }
            }
        }
        for (int i = 0; i < n_s0; ++i) {
            double wp = zs * w_s0[i];
            const double *arrA = NA + (size_t)s0_idx[i] * (size_t)N;
            for (int a = 0; a < N; ++a) H0_new[a] += wp * pow7(arrA[a]);
        }
        for (int i = 0; i < n_s1; ++i) {
            double wp = zs * w_s1[i];
            const double *arrA = NA + (size_t)s1_idx[i] * (size_t)N;
            for (int a = 0; a < N; ++a) H1_new[a] += wp * pow7(arrA[a]);
        }
        rlo = 1e30; rhi = 0.0;
        for (int a = 0; a < N; ++a) {
            H0_new[a] = pow(H0_new[a], 1.0 / 7.0);
            H1_new[a] = pow(H1_new[a], 1.0 / 7.0);
            double r0 = H0_new[a] / H0[a];
            double r1 = H1_new[a] / H1[a];
            if (r0 < rlo) rlo = r0;
            if (r1 < rlo) rlo = r1;
            if (r0 > rhi) rhi = r0;
            if (r1 > rhi) rhi = r1;
        }
        double sc = sqrt(rlo * rhi);
        for (int a = 0; a < N; ++a) { H0[a] = H0_new[a] / sc; H1[a] = H1_new[a] / sc; }
        for (size_t i = 0; i < (size_t)nA * (size_t)N; ++i) NA[i] /= sc;
        for (size_t i = 0; i < (size_t)nB * (size_t)N; ++i) NB[i] /= sc;
        if (rhi - rlo < 1e-12 && it >= 15) break;
    }

    printf("Converged at L=%d, s=%d, K_hi=%lld/%lld (%.8f): rho = [%.10f, %.10f]\n",
           L, s, K_num, K_den, K_hi, rlo, rhi);
    if (rhi >= 1.0) {
        fprintf(stderr, "ERROR: rho_hi = %.10f >= 1.0! Increase K_hi!\n", rhi);
        return 2;
    }

    /* Scale H0, H1 so min(H0, H1) >= 2,000,000 (clean ~22-bit positive integers) */
    double hmin = 1e30, hmax = 0.0;
    for (int a = 0; a < N; ++a) {
        if (H0[a] < hmin) hmin = H0[a];
        if (H1[a] < hmin) hmin = H1[a];
        if (H0[a] > hmax) hmax = H0[a];
        if (H1[a] > hmax) hmax = H1[a];
    }
    double scale = 4000000.0 / hmin;
    printf("Scaling factor=%.3f -> integer range [%lld, %lld]\n",
           scale, (long long)llround(hmin * scale), (long long)llround(hmax * scale));

    FILE *fp = fopen(out_path, "w");
    if (!fp) { perror("fopen"); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"format\": \"tao-30a-joint-Lk-block-minkowski-v1\",\n");
    fprintf(fp, "  \"author\": \"Sonny\",\n");
    fprintf(fp, "  \"k\": 7,\n");
    fprintf(fp, "  \"L\": %d,\n", L);
    fprintf(fp, "  \"s\": %d,\n", s);
    fprintf(fp, "  \"x\": [%lld, %lld],\n", x_num, x_den);
    fprintf(fp, "  \"y\": [%lld, %lld],\n", y_num, y_den);
    fprintf(fp, "  \"r0\": [%lld, %lld],\n", r0_num, r0_den);
    fprintf(fp, "  \"M_hi\": [%lld, %lld],\n", M_num, M_den);
    fprintf(fp, "  \"K_hi\": [%lld, %lld],\n", K_num, K_den);
    fprintf(fp, "  \"C_hi\": [%lld, %lld],\n", C_num, C_den);
    fprintf(fp, "  \"H0\": [");
    for (int a = 0; a < N; ++a) {
        fprintf(fp, "%s%lld", (a == 0 ? "" : ","), (long long)llround(H0[a] * scale));
    }
    fprintf(fp, "],\n");
    fprintf(fp, "  \"H1\": [");
    for (int a = 0; a < N; ++a) {
        fprintf(fp, "%s%lld", (a == 0 ? "" : ","), (long long)llround(H1[a] * scale));
    }
    fprintf(fp, "]\n}\n");
    fclose(fp);
    printf("Wrote zero-float certificate to %s\n", out_path);

    free(first_bit); free(tail_ia); free(b_of_a);
    free(s0_idx); free(s1_idx); free(w_s0); free(w_s1);
    free(next0); free(next1); free(u0_is_0); free(w_step);
    free(H0); free(H1); free(H0_new); free(H1_new);
    free(base0); free(base1); free(NA); free(NB);
    return 0;
}
