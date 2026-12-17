#!/usr/bin/env python3
"""
Independent Pure-Python Stdlib Zero-Float Verifier for Tao Row 30a
(1324-avoiding permutations Stanley-Wilf limit upper bound C_30 < C_hi).

Author: Sonny
Zero third-party imports. Zero floating-point arithmetic in verification.
Zero assert statements (100% python3 -O safe).

Orthogonal to verify_30a_ub.c:
  - Uses exact arbitrary-precision Python int and fractions.Fraction
    (no 2^64 / 2^160 dyadic upper rounding; checks exact rational inequalities
    directly via integer cross-multiplication).
  - Uses exact integer Newton-Raphson 7th root (with explicit post-loop
    zero-trust verification of every strict integer inequality).
  - Includes an exhaustive small-n combinatorial audit on all 3,410
    permutations in Av_n(1324) for n = 1..7, verifying greedy coloring,
    no-red-NE-of-blue, no-b1-before-r1 in position and value orders,
    injectivity of sigma -> (u(sigma), u(sigma^-1)), exact domino GF
    coefficients D_n(1, 1) (12,081 dominoes for n=1..7), and the exact
    7th-moment Holder inequality S_n^13 <= D_n^12 * T_n^2.
"""

import hashlib
import itertools
import json
import sys
import time
from fractions import Fraction


def fail(msg):
    sys.stderr.write("FAIL [PYTHON ZERO-FLOAT]: " + msg + "\n")
    raise SystemExit(2)


def reject_float_constant(val):
    fail("JSON constant not allowed: " + repr(val))


def reject_float_literal(val):
    fail("JSON float literal rejected (zero-float policy): " + repr(val))


def load_cert_zero_float(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            raw = f.read()
    except OSError as exc:
        fail("cannot read certificate file: " + str(exc))

    # Strict lexical check: reject '.', 'e', 'E' outside JSON string literals
    in_str = False
    esc = False
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch in (".", "e", "E"):
                fail("forbidden float/exponent character outside string at offset " + str(i))
        i += 1

    try:
        data = json.loads(
            raw,
            parse_float=reject_float_literal,
            parse_constant=reject_float_constant,
        )
    except json.JSONDecodeError as exc:
        fail("invalid JSON: " + str(exc))

    if not isinstance(data, dict):
        fail("root JSON must be an object")

    def req_pos_int(key):
        if key not in data:
            fail("missing key: " + key)
        v = data[key]
        if isinstance(v, bool) or not isinstance(v, int) or v <= 0:
            fail("key " + key + " must be a positive integer")
        return v

    def req_pos_rat(key):
        if key not in data:
            fail("missing key: " + key)
        v = data[key]
        if not isinstance(v, list) or len(v) != 2:
            fail("key " + key + " must be a [num, den] pair")
        num, den = v[0], v[1]
        if (
            isinstance(num, bool)
            or isinstance(den, bool)
            or not isinstance(num, int)
            or not isinstance(den, int)
            or num <= 0
            or den <= 0
        ):
            fail("key " + key + " must contain positive integers")
        return Fraction(num, den)

    def req_pos_int_list(key, expected_len):
        if key not in data:
            fail("missing key: " + key)
        arr = data[key]
        if not isinstance(arr, list) or len(arr) != expected_len:
            fail(
                "key "
                + key
                + " length mismatch (got "
                + str(len(arr) if isinstance(arr, list) else type(arr))
                + ", expected "
                + str(expected_len)
                + ")"
            )
        out = []
        for idx, val in enumerate(arr):
            if isinstance(val, bool) or not isinstance(val, int) or val <= 0:
                fail("key " + key + "[" + str(idx) + "] must be a positive integer")
            out.append(val)
        return out

    k = req_pos_int("k")
    L = req_pos_int("L")
    s = req_pos_int("s")
    if k != 7 or L < 2 or L > 16 or s < 2 or s > 16:
        fail("unsupported (k, L, s) = " + repr((k, L, s)))

    x = req_pos_rat("x")
    y = req_pos_rat("y")
    r0 = req_pos_rat("r0")
    M_hi = req_pos_rat("M_hi")
    K_hi = req_pos_rat("K_hi")
    C_hi = req_pos_rat("C_hi")

    N = 1 << L
    H0 = req_pos_int_list("H0", N)
    H1 = req_pos_int_list("H1", N)

    sha256_hex = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return {
        "k": k,
        "L": L,
        "s": s,
        "N": N,
        "x": x,
        "y": y,
        "r0": r0,
        "M_hi": M_hi,
        "K_hi": K_hi,
        "C_hi": C_hi,
        "H0": H0,
        "H1": H1,
        "sha256": sha256_hex,
    }


def exact_strict_root7_from_q(q, hint):
    """
    Return the exact smallest positive integer r such that r^7 > q.
    Pure integer Newton-Raphson + exact verification (ZERO floats).
    """
    if q == 0:
        return 1
    r = hint if hint > 0 else 1
    # Ensure starting r is in the right order of magnitude
    qbl = q.bit_length()
    rbl = r.bit_length()
    if r <= 1 or rbl * 7 < qbl - 7 or rbl * 7 > qbl + 14:
        r = 1 << ((qbl + 6) // 7)
    else:
        # Check if hint is already exact or within +-1
        r7 = r ** 7
        if r7 > q:
            if (r - 1) ** 7 <= q:
                return r
        else:
            if (r + 1) ** 7 > q:
                return r + 1
    # By AM-GM, (6*r + q/r^6)/7 >= q^(1/7); +1 guarantees we start >= ceil(q^(1/7))!
    r = (6 * r + q // (r ** 6)) // 7 + 1
    while True:
        nxt = (6 * r + q // (r ** 6)) // 7
        if nxt >= r:
            break
        r = nxt
    while r ** 7 <= q:
        r += 1
    while r > 1 and (r - 1) ** 7 > q:
        r -= 1
    return r


def exact_ceil_root7(val):
    """Return smallest integer r >= 0 such that r^7 >= val."""
    if val <= 0:
        return 0
    return exact_strict_root7_from_q(val - 1, 1 << ((val.bit_length() + 6) // 7))


def verify_certificate(cert):
    x = cert["x"]
    y = cert["y"]
    r0 = cert["r0"]
    M_hi = cert["M_hi"]
    K_hi = cert["K_hi"]
    C_hi = cert["C_hi"]
    L = cert["L"]
    s = cert["s"]
    N = cert["N"]
    H0 = cert["H0"]
    H1 = cert["H1"]

    # Check 1: Exact weighted domino dominant singularity bound via positive series P(r)
    # P(r) = x*y + (2 + x)*r + 3*r^2 + r^3 / y
    # Requires r0^2 < x*y and P(r0) <= M_hi * r0.
    if not (r0 * r0 < x * y):
        fail("domino positivity condition r0^2 < x*y violated")
    P_r0 = x * y + (2 + x) * r0 + 3 * r0 * r0 + (r0 * r0 * r0) / y
    if not (P_r0 <= M_hi * r0):
        fail("domino singularity inequality P(r0) <= M_hi * r0 violated")

    # Check 2: Exact 7th-moment Holder bound M_hi^12 * K_hi^14 < C_hi^13
    if not ((M_hi ** 12) * (K_hi ** 14) < (C_hi ** 13)):
        fail("Holder bound M_hi^12 * K_hi^14 < C_hi^13 violated")

    # Check 3: Exact rational step weights (zero dyadic rounding!)
    W_fracs = [
        Fraction(1, 1) / (K_hi ** 7),
        Fraction(1, 1) / ((K_hi ** 7) * (x ** 6)),
        Fraction(1, 1) / ((K_hi ** 7) * (x ** 6) * (y ** 6)),
    ]
    W_num = [f.numerator for f in W_fracs]
    W_den = [f.denominator for f in W_fracs]

    # Exact IQ = y^6
    IQ_frac = y ** 6
    IQ_num = IQ_frac.numerator
    IQ_den = IQ_frac.denominator

    # Exact prefix weights W_p[ones][runs] = W_p_int[ones][runs] / D_p (zero rounding!)
    max_runs = (s + 1) // 2
    Kn = K_hi.numerator
    Kd = K_hi.denominator
    xn = x.numerator
    xd = x.denominator
    yn = y.numerator
    yd = y.denominator

    D_p = (Kn ** (7 * s)) * (xn ** (6 * s)) * (yn ** (6 * max_runs))
    W_p_int = [[0] * (max_runs + 1) for _ in range(s + 1)]
    for ones in range(s + 1):
        for runs in range(max_runs + 1):
            W_p_int[ones][runs] = (
                (Kd ** (7 * s))
                * (xd ** (6 * ones))
                * (xn ** (6 * (s - ones)))
                * (yd ** (6 * runs))
                * (yn ** (6 * (max_runs - runs)))
            )

    # Check 4: State transition tables and exact base0, base1
    mask = N - 1
    next0 = [((a << 1) & mask) for a in range(N)]
    next1 = [((((a << 1) & mask) | 1)) for a in range(N)]
    u0_is_0 = [(((a >> (L - 1)) & 1) == 0) for a in range(N)]
    wtype = [
        0 if (((a >> (L - 1)) & 1) == 0) else (2 if (((a >> (L - 2)) & 1) == 0) else 1)
        for a in range(N)
    ]

    base0 = [0] * N
    base1 = [0] * N
    for a in range(N):
        h0_7 = H0[a] ** 7
        h1_7 = H1[a] ** 7
        b0 = exact_ceil_root7(h0_7 + h1_7)
        if b0 ** 7 < h0_7 + h1_7:
            fail("base0 exact check failed at state " + str(a))
        base0[a] = b0

        rhs1 = h0_7 * IQ_den + h1_7 * IQ_num
        b1 = exact_strict_root7_from_q(rhs1 // IQ_den, b0)
        if not ((b1 ** 7) * IQ_den > rhs1):
            fail("base1 exact check failed at state " + str(a))
        base1[a] = b1

    # Check 5: DFS over all binary prefixes p of length 1..s
    # Scaled warm-start + cached 7th powers + explicit zero-trust post-loop check of every inequality!
    acc0 = [0] * N
    acc1 = [0] * N
    NA_stk = [[0] * N for _ in range(s + 1)]
    NB_stk = [[0] * N for _ in range(s + 1)]
    NA7_stk = [[0] * N for _ in range(s + 1)]
    NB7_stk = [[0] * N for _ in range(s + 1)]
    warm_A = [[None, None] for _ in range(s + 1)]
    warm_B = [None for _ in range(s + 1)]
    warm_add = [[None, None] for _ in range(s + 1)]
    prefix_checks = [0]

    _next0 = next0
    _next1 = next1
    _u0_is_0 = u0_is_0
    _wtype = wtype
    _W_num = W_num
    _W_den = W_den
    _root7 = exact_strict_root7_from_q
    half_N = N >> 1

    def dfs(m, first_b, ones, runs):
        add = (base0 if first_b == 0 else base1) if m == 1 else NA_stk[m - 1]
        arrA = NA_stk[m]
        arrB = NB_stk[m]
        arrA7 = NA7_stk[m]
        arrB7 = NB7_stk[m]

        if first_b == 0:
            prev = warm_A[m][0]
            padd = warm_add[m][0]
            if prev is not None and padd is not None:
                for a in range(N):
                    v = (prev[a] * add[a]) // padd[a] + 1
                    if v <= add[a] + 1:
                        v = add[a] + 2
                    arrA[a] = v
                    arrA7[a] = v ** 7
            else:
                for a in range(N):
                    v = add[a] + (add[a] >> 1) + 2
                    arrA[a] = v
                    arrA7[a] = v ** 7

            for sw in range(250):
                changed = False
                for a in range(N):
                    wt = _wtype[a]
                    q = ((arrA7[_next0[a]] + arrA7[_next1[a]]) * _W_num[wt]) // _W_den[wt]
                    cur_d = arrA[a] - add[a] - 1
                    if cur_d > 1:
                        tol = (cur_d >> 16) + 2
                        lo_d = cur_d - 1 - tol
                        if cur_d ** 7 > q and (lo_d <= 0 or lo_d ** 7 <= q):
                            continue
                    sh = _root7(q, cur_d if cur_d > 1 else 2)
                    nv = sh + add[a] + 1
                    if nv != arrA[a]:
                        arrA[a] = nv
                        arrA7[a] = nv ** 7
                        changed = True
                if not changed:
                    break

            warm_A[m][0] = arrA[:]
            warm_add[m][0] = add[:]

            # EXPLICIT ZERO-TRUST POST-LOOP VERIFICATION of all N states (exact rational!)
            p7 = [v ** 7 for v in arrA]
            for a in range(N):
                if arrA[a] <= add[a]:
                    fail("arrA <= add at m=" + str(m) + ", a=" + str(a))
                diff = arrA[a] - add[a] - 1
                wt = _wtype[a]
                if not ((diff ** 7) * _W_den[wt] > (p7[_next0[a]] + p7[_next1[a]]) * _W_num[wt]):
                    fail("strict prefix A inequality violated at m=" + str(m) + ", a=" + str(a))
            prefix_checks[0] += N
        else:
            prevB = warm_B[m]
            padd = warm_add[m][1]
            if prevB is not None and padd is not None:
                for a in range(N):
                    vb = (prevB[a] * add[a]) // padd[a] + 1
                    if vb < 2:
                        vb = 2
                    va = vb + add[a] + 1
                    arrB[a] = vb
                    arrB7[a] = vb ** 7
                    arrA[a] = va
                    arrA7[a] = va ** 7
            else:
                for a in range(N):
                    vb = (add[a] >> 1) + 2
                    va = vb + add[a] + 1
                    arrB[a] = vb
                    arrB7[a] = vb ** 7
                    arrA[a] = va
                    arrA7[a] = va ** 7

            for sw in range(250):
                changed = False
                for a in range(N):
                    if a < half_N:
                        s7 = arrA7[_next0[a]] + arrA7[_next1[a]]
                    else:
                        s7 = arrB7[_next0[a]] + arrB7[_next1[a]]
                    wt = _wtype[a]
                    q = (s7 * _W_num[wt]) // _W_den[wt]
                    cur_b = arrB[a]
                    tol = (cur_b >> 16) + 2
                    lo_b = cur_b - 1 - tol
                    if arrB7[a] > q and (lo_b <= 0 or lo_b ** 7 <= q):
                        continue
                    sh = _root7(q, cur_b)
                    nvA = sh + add[a] + 1
                    if sh != cur_b or nvA != arrA[a]:
                        arrB[a] = sh
                        arrB7[a] = sh ** 7
                        arrA[a] = nvA
                        arrA7[a] = nvA ** 7
                        changed = True
                if not changed:
                    break

            warm_B[m] = arrB[:]
            warm_add[m][1] = add[:]

            # EXPLICIT ZERO-TRUST POST-LOOP VERIFICATION of all 2N strict inequalities (exact rational!)
            pA7 = [v ** 7 for v in arrA]
            pB7 = [v ** 7 for v in arrB]
            for a in range(N):
                if _u0_is_0[a]:
                    s7 = pA7[_next0[a]] + pA7[_next1[a]]
                else:
                    s7 = pB7[_next0[a]] + pB7[_next1[a]]
                wt = _wtype[a]
                if not (pB7[a] * _W_den[wt] > s7 * _W_num[wt]):
                    fail("strict prefix B inequality violated at m=" + str(m) + ", a=" + str(a))
                if not (arrA[a] > arrB[a] + add[a]):
                    fail("strict prefix A > B + add violated at m=" + str(m) + ", a=" + str(a))
            prefix_checks[0] += 2 * N

        if m == s:
            wp = W_p_int[ones][runs]
            dst = acc0 if first_b == 0 else acc1
            for a in range(N):
                dst[a] += (arrA[a] ** 7) * wp
            return

        dfs(m + 1, 0, ones, runs)
        dfs(m + 1, 1, ones + 1, runs + (1 if first_b == 0 else 0))

    dfs(1, 0, 0, 0)
    dfs(1, 1, 1, 1)

    # Check 6: Exact strict inner splitting inequalities acc0[a] < H0[a]^7 * D_p and acc1[a] < H1[a]^7 * D_p
    inner_checks = 0
    for a in range(N):
        if not (acc0[a] < (H0[a] ** 7) * D_p):
            fail("strict inner H0 inequality violated at state " + str(a))
        if not (acc1[a] < (H1[a] ** 7) * D_p):
            fail("strict inner H1 inequality violated at state " + str(a))
        inner_checks += 2

    return prefix_checks[0], inner_checks


# ==================== Exhaustive Small-n Combinatorial Audit ====================

def avoids_1324(perm):
    n = len(perm)
    for i in range(n - 3):
        pi = perm[i]
        for j in range(i + 1, n - 2):
            pj = perm[j]
            if pj <= pi:
                continue
            for k in range(j + 1, n - 1):
                pk = perm[k]
                if pi < pk < pj:
                    for l in range(k + 1, n):
                        if perm[l] > pj:
                            return False
    return True


def avoids_213(perm):
    n = len(perm)
    for i in range(n - 2):
        for j in range(i + 1, n - 1):
            if perm[j] < perm[i]:
                for k in range(j + 1, n):
                    if perm[k] > perm[i]:
                        return False
    return True


def avoids_132(perm):
    n = len(perm)
    for i in range(n - 2):
        for j in range(i + 1, n - 1):
            if perm[j] > perm[i]:
                for k in range(j + 1, n):
                    if perm[i] < perm[k] < perm[j]:
                        return False
    return True


def standardize(seq):
    order = sorted(seq)
    rank = {v: idx + 1 for idx, v in enumerate(order)}
    return tuple(rank[v] for v in seq)


def invert_perm(perm):
    q = [0] * len(perm)
    for idx, val in enumerate(perm):
        q[val - 1] = idx + 1
    return tuple(q)


def non_rl_max_word(perm):
    n = len(perm)
    out = [0] * n
    mx = -1
    for i in range(n - 1, -1, -1):
        if perm[i] > mx:
            mx = perm[i]
            out[i] = 0
        else:
            out[i] = 1
    return tuple(out)


def non_lr_min_word(perm):
    out = []
    mn = len(perm) + 1
    for v in perm:
        if v < mn:
            mn = v
            out.append(0)
        else:
            out.append(1)
    return tuple(out)


def check_no_b1_before_r1(color_word, wb, wr):
    ib = 0
    ir = 0
    prev_b1 = False
    for c in color_word:
        if c == 0:
            prev_b1 = (wb[ib] == 1)
            ib += 1
        else:
            if prev_b1 and wr[ir] == 1:
                return False
            prev_b1 = False
            ir += 1
    return True


def greedy_color_1324(perm):
    """
    Greedy left-to-right coloring of a 1324-avoider:
    Color perm[i] red (1) if it is strictly below all earlier blue points AND
    appending it to earlier red points does not create a 132; otherwise blue (0).
    Produces blue sigma in Av(213), red tau in Av(132), with no red point NE of blue.
    """
    n = len(perm)
    blue = []
    red = []
    min_blue = n + 1
    pos_w = []
    val_w = [0] * n
    for v in perm:
        creates_132 = False
        min_r = n + 1
        for r in red:
            if r < v:
                if r < min_r:
                    min_r = r
            elif r > v and min_r < v:
                creates_132 = True
                break
        if v < min_blue and not creates_132:
            red.append(v)
            pos_w.append(1)
            val_w[v - 1] = 1
        else:
            blue.append(v)
            if v < min_blue:
                min_blue = v
            pos_w.append(0)
            val_w[v - 1] = 0
    return tuple(pos_w), tuple(val_w), standardize(blue), standardize(red)


def count_ones_runs(word):
    ones = sum(word)
    runs = 0
    prev = 0
    for b in word:
        if b == 1 and prev == 0:
            runs += 1
        prev = b
    return ones, runs


def exact_domino_gf_coeffs(x, y, max_n):
    """Exact Taylor coefficients [z^n] D(z; x, y) for n = 0..max_n in Fraction arithmetic."""
    R = [Fraction(0)] * (max_n + 2)
    for n in range(1, max_n + 2):
        m = n - 1
        c = x * y if m == 0 else Fraction(0)
        c += (2 + x) * R[m]
        r2 = Fraction(0)
        for i in range(m + 1):
            r2 += R[i] * R[m - i]
        c += 3 * r2
        r3 = Fraction(0)
        for i in range(m + 1):
            if R[i] == 0:
                continue
            for j in range(m - i + 1):
                r3 += R[i] * R[j] * R[m - i - j]
        c += r3 / y
        R[n] = c

    RHS = [Fraction(0)] * (max_n + 1)
    for n in range(max_n + 1):
        m = n + 1
        r3 = Fraction(0)
        for i in range(m + 1):
            if R[i] == 0:
                continue
            for j in range(m - i + 1):
                r3 += R[i] * R[j] * R[m - i - j]
        RHS[n] = (R[m] - r3 / (x * y)) / (x * y)

    D = [Fraction(0)] * (max_n + 1)
    for n in range(max_n + 1):
        val = RHS[n]
        for i in range(1, n + 1):
            val -= (R[i] / y) * D[n - i]
        D[n] = val
    return D


def count_valid_shuffles(u, v):
    """Exact number of shuffles of binary words u and v with no red 1 immediately after blue 1."""
    lu, lv = len(u), len(v)
    dpA = [[0] * (lv + 1) for _ in range(lu + 1)]
    dpB = [[0] * (lv + 1) for _ in range(lu + 1)]
    for i in range(lu, -1, -1):
        for j in range(lv, -1, -1):
            if i == lu and j == lv:
                dpA[i][j] = 1
                dpB[i][j] = 1
            elif i == lu:
                dpA[i][j] = dpA[i][j + 1]
                dpB[i][j] = 0 if v[j] == 1 else dpA[i][j + 1]
            elif j == lv:
                dpA[i][j] = dpA[i + 1][j]
                dpB[i][j] = dpB[i + 1][j] if u[i] == 1 else dpA[i + 1][j]
            else:
                take_u = dpB[i + 1][j] if u[i] == 1 else dpA[i + 1][j]
                take_v = dpA[i][j + 1]
                dpA[i][j] = take_u + take_v
                dpB[i][j] = take_u + (0 if v[j] == 1 else take_v)
    return dpA[0][0]


def run_exhaustive_small_n_audit(x, y):
    """
    Exhaustive combinatorial audit on ALL 3,410 permutations in Av_n(1324) for n = 1..7
    plus exact domino GF verification (12,081 dominoes for n = 1..7) and Holder check.
    """
    expected_S = [1, 1, 2, 6, 23, 103, 513, 2762]
    expected_D11 = [1, 2, 6, 22, 91, 408, 1938, 9614]

    D_11 = exact_domino_gf_coeffs(Fraction(1, 1), Fraction(1, 1), 7)
    for n in range(8):
        if D_11[n] != expected_D11[n]:
            fail("D_n(1,1) mismatch at n=" + str(n) + ": got " + str(D_11[n]))

    D_gf = exact_domino_gf_coeffs(x, y, 7)

    # Check injectivity of sigma -> (u(sigma), u(sigma^-1)) on Av_n(213)
    # and tau -> (v(tau), v(tau^-1)) on Av_n(132) for n = 1..7.
    for n in range(1, 8):
        av213 = [p for p in itertools.permutations(range(1, n + 1)) if avoids_213(p)]
        av132 = [p for p in itertools.permutations(range(1, n + 1)) if avoids_132(p)]
        if len(set((non_rl_max_word(p), non_rl_max_word(invert_perm(p))) for p in av213)) != len(av213):
            fail("injectivity on Av(213) failed at n=" + str(n))
        if len(set((non_lr_min_word(p), non_lr_min_word(invert_perm(p))) for p in av132)) != len(av132):
            fail("injectivity on Av(132) failed at n=" + str(n))

    total_perms = 0
    for n in range(1, 8):
        seen_tuples = set()
        s_n = 0
        for perm in itertools.permutations(range(1, n + 1)):
            if not avoids_1324(perm):
                continue
            s_n += 1
            total_perms += 1
            pos_w, val_w, sig, tau = greedy_color_1324(perm)
            if not avoids_213(sig):
                fail("blue part failed Av(213) at perm " + str(perm))
            if not avoids_132(tau):
                fail("red part failed Av(132) at perm " + str(perm))
            for i in range(n):
                if pos_w[i] == 0:
                    for j in range(i + 1, n):
                        if pos_w[j] == 1 and perm[j] > perm[i]:
                            fail("red point NE of blue point at perm " + str(perm))
            if not check_no_b1_before_r1(pos_w, non_rl_max_word(sig), non_lr_min_word(tau)):
                fail("position b1-r1 adjacency violated at perm " + str(perm))
            if not check_no_b1_before_r1(val_w, non_rl_max_word(invert_perm(sig)), non_lr_min_word(invert_perm(tau))):
                fail("value b1-r1 adjacency violated at perm " + str(perm))
            key = (pos_w, val_w, sig, tau)
            if key in seen_tuples:
                fail("injectivity of (pos_w, val_w, sig, tau) failed at n=" + str(n))
            seen_tuples.add(key)

        if s_n != expected_S[n]:
            fail("Av_n(1324) count mismatch at n=" + str(n))

        # Direct exact Holder check S_n^13 <= D_n(x, y)^12 * T_n(x, y)^2 for n = 1..5
        if n <= 5:
            T_n = Fraction(0)
            inv_x6 = Fraction(1, 1) / (x ** 6)
            inv_y6 = Fraction(1, 1) / (y ** 6)
            for a in range(n + 1):
                b = n - a
                for u in itertools.product((0, 1), repeat=a):
                    ou, ru = count_ones_runs(u)
                    wu = (inv_x6 ** ou) * (inv_y6 ** ru)
                    for v in itertools.product((0, 1), repeat=b):
                        ov, rv = count_ones_runs(v)
                        wv = (inv_x6 ** ov) * (inv_y6 ** rv)
                        s_uv = count_valid_shuffles(u, v)
                        T_n += wu * wv * (s_uv ** 7)
            if not (Fraction(s_n) ** 13 <= (D_gf[n] ** 12) * (T_n ** 2)):
                fail("small-n Holder inequality failed at n=" + str(n))

    return total_perms, sum(int(v) for v in D_11[1:])


def main():
    t0 = time.monotonic()
    args = sys.argv[1:]
    skip_small_n = False
    cert_path = None
    for a in args:
        if a == "--skip-small-n":
            skip_small_n = True
        elif cert_path is None:
            cert_path = a
        else:
            fail("unexpected argument: " + a)

    if cert_path is None:
        sys.stderr.write("Usage: verify_30a_ub.py [--skip-small-n] <cert_30a_ub.json>\n")
        raise SystemExit(2)

    cert = load_cert_zero_float(cert_path)
    prefix_checks, inner_checks = verify_certificate(cert)

    small_n_perms = 0
    dominoes = 0
    if not skip_small_n:
        small_n_perms, dominoes = run_exhaustive_small_n_audit(cert["x"], cert["y"])

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    C_hi = cert["C_hi"]
    sys.stdout.write(
        "PASS [PYTHON ZERO-FLOAT]: C_30 < "
        + str(C_hi.numerator)
        + "/"
        + str(C_hi.denominator)
        + " | L="
        + str(cert["L"])
        + " ("
        + str(cert["N"])
        + " states), s="
        + str(cert["s"])
        + " | prefix_checks="
        + str(prefix_checks)
        + " | inner_checks="
        + str(inner_checks)
        + " | small_n_perms="
        + str(small_n_perms)
        + " | dominoes_1_7="
        + str(dominoes)
        + " | sha256="
        + cert["sha256"][:16]
        + "... | "
        + str(elapsed_ms)
        + " ms\n"
    )


if __name__ == "__main__":
    main()
