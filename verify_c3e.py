#!/usr/bin/env python3
"""
Standalone, zero-dependency, zero-float verifier for the C_3e lower bound:
    C_3e = sup_A log|A - A| / log|A + A| > 1.2725583638973319

Construction: 2nd-level nested carry-free projection of the 2-variable
projected numerical semigroup M_1 = {71s + 72t : s, t in <4, 5> cap [0, U]}:
    M_2 = {A * x + B * y : x, y in M_1},   (A, B) = (14035, 14036), U = 220.

All arithmetic is exact Python int fixed-point outward-rounded interval
arithmetic at scale 10^50. Zero floats, zero float divisions, zero third-party
dependencies.
"""

import sys
import time

SCALE = 10 ** 50


def igcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)


def ceil_div(num, den):
    assert den > 0
    return -((-num) // den)


def iv_mul(a, b):
    """Outward-rounded product of two non-negative scaled intervals."""
    alo, ahi = a
    blo, bhi = b
    assert alo >= 0 and blo >= 0
    lo = (alo * blo) // SCALE
    hi = ceil_div(ahi * bhi, SCALE)
    return (lo, hi)


def iv_exp_neg_rat(p, q):
    """
    Outward-rounded interval for exp(-p / q) at scale SCALE,
    valid for integers 0 <= p < q.
    Uses the alternating Taylor series:
      sum_{k=0}^{2m+1} (-1)^k (p/q)^k / k! <= exp(-p/q) <= sum_{k=0}^{2m} (-1)^k (p/q)^k / k!
    """
    assert 0 <= p < q
    # Exact integer rational accumulation: S = num / den
    # S_even = sum_{k=0}^{2m} (-1)^k p^k / (q^k k!)
    # S_odd  = S_even - p^{2m+1} / (q^{2m+1} (2m+1)!)
    m = 45
    n_max = 2 * m + 1
    fact = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        fact[k] = fact[k - 1] * k
    p_pow = [1] * (n_max + 1)
    q_pow = [1] * (n_max + 1)
    for k in range(1, n_max + 1):
        p_pow[k] = p_pow[k - 1] * p
        q_pow[k] = q_pow[k - 1] * q

    den = q_pow[n_max] * fact[n_max]
    num_even = 0
    for k in range(0, 2 * m + 1):
        term_num = p_pow[k] * q_pow[n_max - k] * (fact[n_max] // fact[k])
        if k % 2 == 0:
            num_even += term_num
        else:
            num_even -= term_num
    num_odd = num_even - p_pow[n_max]

    assert 0 < num_odd < num_even < den
    lo = (num_odd * SCALE) // den
    hi = ceil_div(num_even * SCALE, den)
    return (lo, hi)


def iv_ln_rat_gt1(num, den):
    """
    Outward-rounded interval for ln(num / den) at scale SCALE, for num >= den > 0.
    Reduces num / den = 2^e * u with 1 <= u < 2, then uses
      ln(u) = 2 * sum_{j=0}^{M} t^{2j+1} / (2j+1) + R_M,
    where t = (u - 1) / (u + 1) in [0, 1/3], and
      0 <= R_M <= 2 * t^{2M+3} / ((2M+3) * (1 - t^2)).
    """
    assert num >= den > 0
    # Find integer e >= 0 such that den * 2^e <= num < den * 2^(e+1)
    e = 0
    d_shift = den
    while d_shift * 2 <= num:
        d_shift *= 2
        e += 1
    # Now u = num / d_shift in [1, 2)
    # Compute ln(u) and, if e > 0, ln(2)
    def ln_reduced(a, b):
        # 1 <= a / b <= 2, t = (a - b) / (a + b) in [0, 1/3]
        tn = a - b
        td = a + b
        if tn == 0:
            return (0, 0)
        M = 65  # (1/3)^133 < 10^(-63) << 10^(-50)
        # Guard scale 10^65 for term-by-term outward rounding
        g = 10 ** 65
        # t_pow_lo <= t^{2j+1} * g <= t_pow_hi
        # Exact rational power: t^{2j+1} = tn^{2j+1} / td^{2j+1}
        tn2 = tn * tn
        td2 = td * td
        pn = tn
        pd = td
        sum_lo = 0
        sum_hi = 0
        for j in range(M + 1):
            denom = (2 * j + 1) * pd
            t_lo = (2 * pn * g) // denom
            t_hi = ceil_div(2 * pn * g, denom)
            sum_lo += t_lo
            sum_hi += t_hi
            pn *= tn2
            pd *= td2
        # Remainder bound: 2 * t^{2M+3} / ((2M+3) * (1 - t^2))
        # Here pn / pd = t^{2M+3}, and 1 - t^2 = (td^2 - tn^2) / td^2
        rem_num = 2 * pn * td2
        rem_den = (2 * M + 3) * pd * (td2 - tn2)
        rem_hi = ceil_div(rem_num * g, rem_den)
        sum_hi += rem_hi
        ratio = g // SCALE
        return (sum_lo // ratio, ceil_div(sum_hi, ratio))

    u_lo, u_hi = ln_reduced(num, d_shift)
    if e == 0:
        return (u_lo, u_hi)
    ln2_lo, ln2_hi = ln_reduced(2, 1)
    return (u_lo + e * ln2_lo, u_hi + e * ln2_hi)


def iv_ln_scaled(val_iv):
    """Outward-rounded interval for ln(x) where val_iv = (lo, hi) at scale SCALE, lo >= SCALE."""
    lo, hi = val_iv
    assert lo >= SCALE
    ln_lo = iv_ln_rat_gt1(lo, SCALE)[0]
    ln_hi = iv_ln_rat_gt1(hi, SCALE)[1]
    return (ln_lo, ln_hi)


def verify_certificate(
    U=220,
    gaps=(1, 2, 3, 6, 7, 11),
    a1=71,
    b1=72,
    w1=16081466450610438,
    w2=16088727277398987,
    A=14035,
    B=14036,
    tau_den=10 ** 17,
    R_num=12725583638973319,
    R_den=10 ** 16,
    N=10 ** 30,
    Q_override=None,
    verbose=True,
):
    """
    Rigorous zero-float verification of C_3e > R_num / R_den.
    Returns (ok, details_dict).
    """
    # 1. Basic parameter and carry-free checks
    if igcd(a1, b1) != 1:
        return (False, {"error": f"gcd(a1, b1) = {igcd(a1, b1)} != 1"})
    if igcd(A, B) != 1:
        return (False, {"error": f"gcd(A, B) = {igcd(A, B)} != 1"})
    if not (0 < A < B):
        return (False, {"error": "Require 0 < A < B"})
    if w1 <= 0 or w2 <= 0 or N <= 0 or R_num <= R_den:
        return (False, {"error": "Invalid positive parameters"})

    gap_set = set(gaps)
    if 0 in gap_set:
        return (False, {"error": "0 must be in S_0"})
    S0 = [m for m in range(U + 1) if m not in gap_set]

    B1_max = (a1 + b1) * U
    B2_max = (A + B) * B1_max
    Q = (2 * B2_max + 1) if Q_override is None else Q_override
    if Q <= 2 * B2_max:
        return (False, {"error": f"Carry-free violation: Q={Q} <= 2*B2_max={2 * B2_max}"})

    # 2. Exact 1D minimum-cost tables k1 (differences) and m1 (sums) on S0
    k1 = {}
    m1 = {}
    for x in S0:
        for z in S0:
            d = x - z
            c = x + z
            if d not in k1 or c < k1[d]:
                k1[d] = c
            if c not in m1 or c < m1[c]:
                m1[c] = c

    # 3. Exact 2-variable projected tables D1 and S1 on M1 = {a1*s + b1*t : s, t in S0}
    # Store exact integer cost AND (c1, c2) achieving it so exp(-tau*cost) = y1^c1 * y2^c2.
    D1 = {}
    for d1, c1 in k1.items():
        ad1 = a1 * d1
        wc1 = w1 * c1
        for d2, c2 in k1.items():
            v = ad1 + b1 * d2
            c = wc1 + w2 * c2
            prev = D1.get(v)
            if prev is None or c < prev[0]:
                D1[v] = (c, c1, c2)

    S1 = {}
    for s1, c1 in m1.items():
        as1 = a1 * s1
        wc1 = w1 * c1
        for s2, c2 in m1.items():
            v = as1 + b1 * s2
            c = wc1 + w2 * c2
            prev = S1.get(v)
            if prev is None or c < prev[0]:
                S1[v] = (c, c1, c2)

    # 4. Compute exact outward-rounded intervals for the 4 base exponentials:
    #    y1 = exp(-w1 / tau_den), y2 = exp(-w2 / tau_den)
    #    x1 = exp(-R * w1 / tau_den), x2 = exp(-R * w2 / tau_den)
    y1_iv = iv_exp_neg_rat(w1, tau_den)
    y2_iv = iv_exp_neg_rat(w2, tau_den)
    tauD_den = tau_den * R_den
    x1_iv = iv_exp_neg_rat(R_num * w1, tauD_den)
    x2_iv = iv_exp_neg_rat(R_num * w2, tauD_den)

    maxc = 2 * U
    py1 = [(SCALE, SCALE)] * (maxc + 1)
    py2 = [(SCALE, SCALE)] * (maxc + 1)
    px1 = [(SCALE, SCALE)] * (maxc + 1)
    px2 = [(SCALE, SCALE)] * (maxc + 1)
    for i in range(1, maxc + 1):
        py1[i] = iv_mul(py1[i - 1], y1_iv)
        py2[i] = iv_mul(py2[i - 1], y2_iv)
        px1[i] = iv_mul(px1[i - 1], x1_iv)
        px2[i] = iv_mul(px2[i - 1], x2_iv)

    # 5. Evaluate Z_S1 (upper & lower) and Z_D1 (upper & lower), caching per-label intervals
    yS1_lo = {}
    yS1_hi = {}
    Z_S1_lo = 0
    Z_S1_hi = 0
    for u, (_, c1, c2) in S1.items():
        lo, hi = iv_mul(py1[c1], py2[c2])
        yS1_lo[u] = lo
        yS1_hi[u] = hi
        Z_S1_lo += lo
        Z_S1_hi += hi

    xD1_lo = {}
    xD1_hi = {}
    Z_D1_lo = 0
    Z_D1_hi = 0
    for u, (_, c1, c2) in D1.items():
        lo, hi = iv_mul(px1[c1], px2[c2])
        xD1_lo[u] = lo
        xD1_hi[u] = hi
        Z_D1_lo += lo
        Z_D1_hi += hi

    # 6. Rigorous UPPER bound on Z_S2 via disjoint one-directional dropped set L_S^+:
    #    L_S^+ = {(u, v) in S1 x S1 : (u-B, v+A) in S1 x S1 and c(u)+c(v) > c(u-B)+c(v+A)}.
    #    Every equivalence class C_z has a minimum-cost representative (u*, v*) (smallest u* on ties)
    #    which is NEVER in L_S^+, so Z_S2 <= Z_S1^2 - sum_{(u,v) in L_S^+} y^{c(u)+c(v)}.
    #    We subtract a LOWER bound on sum_{L_S^+} from an UPPER bound on Z_S1^2.
    du_map = {}
    for u, (cu, _, _) in S1.items():
        ub = u - B
        if ub in S1:
            d = cu - S1[ub][0]
            du_map[d] = du_map.get(d, 0) + yS1_lo[u]
    dv_map = {}
    for v, (cv, _, _) in S1.items():
        va = v + A
        if va in S1:
            d = S1[va][0] - cv
            dv_map[d] = dv_map.get(d, 0) + yS1_lo[v]

    du_keys = sorted(du_map)
    dv_keys = sorted(dv_map)
    pref = [0] * (len(dv_keys) + 1)
    for i, key in enumerate(dv_keys):
        pref[i + 1] = pref[i] + dv_map[key]

    # Exact lower bound on sum_{du > dv} (sum yS1_lo[u]) * (sum yS1_lo[v]) / SCALE
    dS_plus_lo = 0
    j = 0
    for du in du_keys:
        while j < len(dv_keys) and dv_keys[j] < du:
            j += 1
        if j > 0:
            dS_plus_lo += (du_map[du] * pref[j]) // SCALE

    Z_S1_sq_hi = ceil_div(Z_S1_hi * Z_S1_hi, SCALE)
    Z_S2_hi = Z_S1_sq_hi - dS_plus_lo
    if Z_S2_hi <= SCALE:
        return (False, {"error": "Invalid Z_S2_hi <= 1"})

    # 7. Rigorous LOWER bound on Z_D2 via union bound over ALL k >= 1:
    #    For every equivalence class C_d, max_{t in C_d} t >= sum_{t in C_d} t - sum_{i<j} min(t_i, t_j).
    #    We sum the pairwise min over ALL k = 1 .. k_max where k_max = (max(D1) - min(D1)) // A.
    #    We subtract an UPPER bound on sum_{k>=1} dD_k from a LOWER bound on Z_D1^2.
    min_D1 = min(D1)
    max_D1 = max(D1)
    k_max = (max_D1 - min_D1) // A
    dD_all_hi = 0
    k_counts = []
    for k in range(1, k_max + 1):
        kA = k * A
        kB = k * B
        du_d = {}
        for u, (cu, _, _) in D1.items():
            ub = u - kB
            if ub in D1:
                d = cu - D1[ub][0]
                e = du_d.get(d)
                if e is None:
                    du_d[d] = [xD1_hi[u], xD1_hi[ub]]
                else:
                    e[0] += xD1_hi[u]
                    e[1] += xD1_hi[ub]
        if not du_d:
            k_counts.append((k, 0))
            continue
        dv_d = {}
        for v, (cv, _, _) in D1.items():
            va = v + kA
            if va in D1:
                d = D1[va][0] - cv
                e = dv_d.get(d)
                if e is None:
                    dv_d[d] = [xD1_hi[v], xD1_hi[va]]
                else:
                    e[0] += xD1_hi[v]
                    e[1] += xD1_hi[va]
        if not dv_d:
            k_counts.append((k, 0))
            continue
        du_keys = sorted(du_d)
        dv_keys = sorted(dv_d)
        pref_lo = [0] * (len(dv_keys) + 1)
        for i, key in enumerate(dv_keys):
            pref_lo[i + 1] = pref_lo[i] + dv_d[key][0]
        suff_hi = [0] * (len(dv_keys) + 1)
        for i in range(len(dv_keys) - 1, -1, -1):
            suff_hi[i] = suff_hi[i + 1] + dv_d[dv_keys[i]][1]
        dD_k_hi = 0
        j = 0
        for du in du_keys:
            while j < len(dv_keys) and dv_keys[j] < du:
                j += 1
            su_hi, su_lo = du_d[du]
            if j > 0:
                dD_k_hi += ceil_div(su_hi * pref_lo[j], SCALE)
            if j < len(dv_keys):
                dD_k_hi += ceil_div(su_lo * suff_hi[j], SCALE)
        dD_all_hi += dD_k_hi
        k_counts.append((k, dD_k_hi))

    Z_D1_sq_lo = (Z_D1_lo * Z_D1_lo) // SCALE
    Z_D1_sq_hi = ceil_div(Z_D1_hi * Z_D1_hi, SCALE)
    Z_D2_lo = Z_D1_sq_lo - dD_all_hi
    if Z_D2_lo <= SCALE:
        return (False, {"error": "Invalid Z_D2_lo <= 1"})

    # 8. Outward-rounded logarithms:
    #    Delta_lo = ln(Z_D2_lo) - R * ln(Z_S2_hi)
    ln_ZD2_lo = iv_ln_rat_gt1(Z_D2_lo, SCALE)[0]
    ln_ZS2_hi = iv_ln_rat_gt1(Z_S2_hi, SCALE)[1]
    R_ln_ZS2_hi = ceil_div(R_num * ln_ZS2_hi, R_den)
    delta_lo = ln_ZD2_lo - R_ln_ZS2_hi

    # 9. Explicit finite-N penalty bound:
    #    log|A_N - A_N| - R * log|A_N + A_N| >= N * Delta - K * (ln(3) + 0.5*ln(N) + Z_D2)
    #    where K = |D_2| <= |D_1|^2 and 1 / p_0 = Z_D2 <= Z_D1^2.
    K_upper = len(D1) * len(D1)
    ln3_hi = iv_ln_rat_gt1(3, 1)[1]
    lnN_hi = iv_ln_rat_gt1(N, 1)[1]
    # penalty_per_label_hi = ln3_hi + ceil(lnN_hi / 2) + Z_D1_sq_hi (all at scale SCALE)
    pen_per_label_hi = ln3_hi + ceil_div(lnN_hi, 2) + Z_D1_sq_hi
    total_penalty_hi = K_upper * pen_per_label_hi  # at scale SCALE
    main_term_lo = N * delta_lo                    # at scale SCALE
    net_margin_lo = main_term_lo - total_penalty_hi

    # Non-degeneracy check: n_0 >= N / Z_D1^2 >= 1 and n_{4*a1*A} >= 1
    # Check N * SCALE >= Z_D1_sq_hi and N * x1^4 >= Z_D1_sq_hi
    nondeg_ok = (N * SCALE > Z_D1_sq_hi) and (N * px1[4][0] > Z_D1_sq_hi)

    ok = (delta_lo > 0) and (net_margin_lo > 0) and nondeg_ok
    details = {
        "U": U,
        "A": A,
        "B": B,
        "Q": Q,
        "B2_max": B2_max,
        "len_S0": len(S0),
        "len_D1": len(D1),
        "len_S1": len(S1),
        "K_upper": K_upper,
        "k_max": k_max,
        "delta_lo_scaled": delta_lo,
        "main_term_lo_int": main_term_lo // SCALE,
        "total_penalty_hi_int": ceil_div(total_penalty_hi, SCALE),
        "net_margin_lo_int": net_margin_lo // SCALE,
        "nondeg_ok": nondeg_ok,
        "R_str": f"{R_num // R_den}.{R_num % R_den:016d}" if R_den == 10 ** 16 else f"{R_num}/{R_den}",
    }
    if verbose:
        # Format delta_lo nicely without floats
        sign = "+" if delta_lo >= 0 else "-"
        ad = abs(delta_lo)
        # scale is 10^50 -> print in units of 10^(-15)
        u15 = 10 ** 35
        print(f"Target R             = {details['R_str']}")
        print(f"Parameters           : U={U}, (a1,b1)=({a1},{b1}), (A,B)=({A},{B}), N=10^{len(str(N))-1}")
        print(f"Carry-free check     : B2_max={B2_max}, Q={Q} = 2*B2_max+1 (PASS)")
        print(f"M1 sizes             : |S0|={len(S0)}, |D1|={len(D1)}, |S1|={len(S1)}, K <= {K_upper}")
        print(f"All k>=1 diff layers : k_max={k_max} (exact union bound over k=1..{k_max})")
        print(f"Per-coord Delta_lo   = {sign}{ad // u15}.{(ad % u15) // (10 ** 29):06d} x 10^-15")
        print(f"Main term N*Delta_lo > {details['main_term_lo_int']}")
        print(f"Finite-N penalty_hi  < {details['total_penalty_hi_int']}")
        print(f"Net log margin_lo    > {details['net_margin_lo_int']}  ({'CERTIFIED' if ok else 'REJECTED'})")
    return (ok, details)


def run_negative_controls():
    controls = [
        ("C1: Overclaimed R = 1.2725583638973321", dict(R_num=12725583638973321)),
        ("C2: Carry-free violation Q = 2*B2_max", dict(Q_override=2 * (14035 + 14036) * (71 + 72) * 220)),
        ("C3: Non-coprime (A, B) = (14034, 14036)", dict(A=14034, B=14036)),
        ("C4: Too-small N = 10^20 (finite-N penalty dominates)", dict(N=10 ** 20)),
        ("C5: Corrupted semigroup (1 inserted into S_0)", dict(gaps=(2, 3, 6, 7, 11))),
        ("C6: Bad 2nd-level scale (A, B) = (10000, 10001)", dict(A=10000, B=10001)),
        ("C7: Unprojected M_1 ceiling (A=10^9, B=10^9+1, no M_2 collisions)", dict(A=10 ** 9, B=10 ** 9 + 1)),
    ]
    rejected = 0
    print("\n=== Planted Negative Controls ===")
    for name, kwargs in controls:
        ok, info = verify_certificate(verbose=False, **kwargs)
        status = "REJECTED (PASS)" if not ok else "ACCEPTED (FAIL!)"
        reason = info.get("error", f"net_margin_lo={info.get('net_margin_lo_int')}")
        print(f"  [{status}] {name} -> {reason}")
        if not ok:
            rejected += 1
    return rejected, len(controls)


def main():
    t0 = time.monotonic_ns()
    print("=== C_3e Zero-Float Exact Certificate Verifier ===")
    ok, details = verify_certificate(verbose=True)
    if not ok:
        print("PRIMARY CERTIFICATE FAILED!")
        sys.exit(1)

    rejected, total = run_negative_controls()
    dt_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"\nNegative controls rejected: {rejected}/{total}")
    print(f"Elapsed: {dt_ms // 1000}.{dt_ms % 1000:03d}s")
    if rejected != total:
        print("NEGATIVE CONTROL FAILURE!")
        sys.exit(1)
    print(f"VERIFIED: C_3e > {details['R_str']} (strictly beats 1.2725583638973314*)")


if __name__ == "__main__":
    main()
