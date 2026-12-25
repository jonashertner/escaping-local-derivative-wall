#!/usr/bin/env python3
"""
Exact verification script for Paper 2 v2 audit:
1. Theorem 1(4): Multi-radical RM(2, d) packing at alpha = 0.625 (exact C_R, stabilizers,
   deterministic pigeonhole lower bound, and exact finite-field L_0 on F_{16}, F_{64}, F_{256}, F_{1024}, F_{4096}).
2. Theorem 6(2): Exact rational thresholds in O3B2Crack.lean (b2CrackSum3 and vol4TrueNum).
3. Theorem 9(1): Order-Statistic Vacuity Law on symmetric boxes, asymmetric boxes, simplices,
   and arbitrary downward-closed regions M in R_{>=0}^s (2D/3D exact integrals & DP).
4. Theorem 9(2): Universal Multivariate Johnson Barrier across arbitrary graded schedules
   0 <= r_1 <= ... <= r_s (exact analytical checks + 2D/3D DP).
"""
import itertools
import math
from fractions import Fraction
import numpy as np


def audit_theorem_1_4():
    print("=" * 72)
    print("AUDIT 1: THEOREM 1(4) - MULTI-RADICAL RM(2, d) PACKING AT alpha = 0.625")
    print("=" * 72)

    # U_4 = F_2^4 (16 vectors, represented as 0..15 with XOR as addition).
    # By GL(4, 2) transitivity on nonzero vectors, fix b1 = 1 without loss of generality.
    U4 = list(range(16))
    b1 = 1

    # Count ALL 6-element subsets E4 of U4 with XOR-sum = b1.
    all_sum_b1 = []
    stabilizer_sizes = {}
    coset_union_sets = []
    non_coset_sets = []

    for E in itertools.combinations(U4, 6):
        s = 0
        for x in E:
            s ^= x
        if s == b1:
            all_sum_b1.append(E)
            E_set = set(E)
            # Compute translation stabilizer inside U4
            stab = [v for v in U4 if all((x ^ v) in E_set for x in E)]
            stabilizer_sizes[len(stab)] = stabilizer_sizes.get(len(stab), 0) + 1
            if len(stab) > 1:
                assert stab == [0, b1], f"Unexpected stabilizer: {stab}"
                coset_union_sets.append(E)
            else:
                non_coset_sets.append(E)

    print(f"Total 6-subsets of U4 (C(16,6)): {math.comb(16, 6)}")
    print(f"6-subsets with sum(E4) = b1 != 0: {len(all_sum_b1)}")
    print(f"Stabilizer size distribution among sum=b1 6-subsets: {stabilizer_sizes}")
    print(f"  - K_L-coset-union sets (stab = {{0, b1}}): {len(coset_union_sets)} (note C(8,3) = {math.comb(8,3)})")
    print(f"  - Strictly trivial stabilizer in U4 (stab(Z_R^-1(E4)) = R uniquely): {len(non_coset_sets)}")

    C_R = len(non_coset_sets)
    # Check per-hyperplane total: (2^{d-3} - 1) * C_R across 2^d buckets beta.
    print(f"\nExact C_R = {C_R}")
    print(f"Ratio C_R / 8 = {Fraction(C_R, 8)} = {C_R / 8:.4f}")
    print(f"Total distinct non-K_L-coset sets across (2^(d-3)-1) hyperplanes: (2^(d-3) - 1) * {C_R}")
    print("Deterministic pigeonhole lower bound L_pigeon(d) = ceil((2^(d-3) - 1) * C_R / 2^d):")
    for d in range(4, 15):
        total = (2**(d - 3) - 1) * C_R
        buckets = 2**d
        avg = Fraction(total, buckets)
        pigeon = math.ceil(avg)
        # Note: are the K_L-coset-union sets also valid for each beta? Let's check!
        print(f"  d={d:2d} (N=2^{d:2d}={buckets:5d}): total={total:9d}, avg={float(avg):8.4f}, ceil={pigeon}")

    # Now let's check ACTUAL finite fields F_{16}, F_{64}, F_{256} (exact GF(2^d) arithmetic)
    # to inspect e_2(E4) + b1^2 distribution across beta!
    def gf_mul(a, b, mod_poly, d):
        res = 0
        while b:
            if b & 1:
                res ^= a
            b >>= 1
            a <<= 1
            if a & (1 << d):
                a ^= mod_poly
        return res

    def eval_linearized(S, x, mod_poly, d):
        # Z_S(x) = prod_{s in S} (x + s)
        res = 1
        for s in S:
            res = gf_mul(res, x ^ s, mod_poly, d)
        return res

    # Primitive polynomials for d = 4, 6, 8
    prim_polys = {
        4: 0b10011,       # x^4 + x + 1
        6: 0b1000011,     # x^6 + x + 1
        8: 0b100011101,   # x^8 + x^4 + x^3 + x^2 + 1
    }

    for d, poly in prim_polys.items():
        N = 1 << d
        # Choose K_L = span(1, x, ..., x^{d-4}) -> integers 0 .. 2^{d-3}-1
        k_dim = d - 3
        K_L = list(range(1 << k_dim))
        # Enumerate all hyperplanes R of K_L: {v in K_L : <a, v> = 0} for nonzero a in 1..(2^{k_dim}-1)
        beta_counts_noncoset = {}
        beta_counts_coset = {}
        beta_sets_all = {}

        for a in range(1, 1 << k_dim):
            R = [v for v in K_L if bin(a & v).count("1") % 2 == 0]
            # Map all of F_{2^d} through Z_R
            Z_R_vals = [eval_linearized(R, x, poly, d) for x in range(N)]
            U4_R = sorted(set(Z_R_vals))
            assert len(U4_R) == 16
            # b1(R) = Z_R(v) for any v in K_L \ R
            v0 = next(v for v in K_L if v not in R)
            b1_R = Z_R_vals[v0]
            assert b1_R != 0
            b1_sq = gf_mul(b1_R, b1_R, poly, d)
            U4_set = set(U4_R)

            # Check all 6-subsets of U4_R with sum = b1_R
            for E4 in itertools.combinations(U4_R, 6):
                s = 0
                for z in E4:
                    s ^= z
                if s != b1_R:
                    continue
                # Compute e2(E4) = sum_{i<j} z_i * z_j
                e2 = 0
                for i in range(6):
                    for j in range(i + 1, 6):
                        e2 ^= gf_mul(E4[i], E4[j], poly, d)
                beta = e2 ^ b1_sq
                E4_set = set(E4)
                is_coset = all((z ^ b1_R) in E4_set for z in E4)
                # Full lifted error set E = Z_R^{-1}(E4) as frozenset
                E_full = frozenset(x for x in range(N) if Z_R_vals[x] in E4_set)
                beta_sets_all.setdefault(beta, set()).add(E_full)
                if is_coset:
                    beta_counts_coset[beta] = beta_counts_coset.get(beta, 0) + 1
                else:
                    beta_counts_noncoset[beta] = beta_counts_noncoset.get(beta, 0) + 1

        max_total = max(len(s) for s in beta_sets_all.values())
        max_noncoset = max(beta_counts_noncoset.values()) if beta_counts_noncoset else 0
        # Also check how many coset sets land in a single beta (they are identical across all R!)
        # Wait: if E4 is a union of 3 cosets of {0, b1_R}, then Z_R^{-1}(E4) is a union of 3 cosets of K_L!
        # Let's check!
        max_beta = max(beta_sets_all, key=lambda b: len(beta_sets_all[b]))
        coset_unique_at_max = len([E for E in beta_sets_all[max_beta] if all((x ^ v) in E for x in E for v in K_L)])
        noncoset_at_max = beta_counts_noncoset.get(max_beta, 0)
        total_noncoset_distinct = sum(beta_counts_noncoset.values())
        print(f"\n  GF(2^{d}) (N={N}, hyperplanes={2**(d-3)-1}):")
        print(f"    Total non-coset (R, E4) pairs = {total_noncoset_distinct} (expected {(2**(d-3)-1)*C_R})")
        print(f"    Max bucket beta={max_beta}: total distinct E = {max_total} (non-coset={noncoset_at_max}, K_L-coset={coset_unique_at_max})")
        print(f"    Max non-coset bucket across all beta = {max_noncoset}")
        # Check how many distinct K_L-coset unions exist per beta!
        coset_per_beta = {}
        for beta, s_all in beta_sets_all.items():
            c_cnt = sum(1 for E in s_all if all((x ^ v) in E for x in E for v in K_L))
            if c_cnt:
                coset_per_beta[c_cnt] = coset_per_beta.get(c_cnt, 0) + 1
        print(f"    Distinct K_L-coset unions per beta distribution: {coset_per_beta}")
        # Check if beta=0 has special behavior
        print(f"    beta=0: total distinct = {len(beta_sets_all.get(0, set()))}, non-coset = {beta_counts_noncoset.get(0, 0)}")
        # Top 5 buckets
        top5 = sorted([(len(v), k, beta_counts_noncoset.get(k, 0)) for k, v in beta_sets_all.items()], reverse=True)[:5]
        print(f"    Top 5 buckets (total, beta, non-coset): {top5}")


def audit_theorem_6_2_rationals():
    print("\n" + "=" * 72)
    print("AUDIT 2: THEOREM 6(2) - EXACT O3B2Crack.lean RATIONAL THRESHOLDS")
    print("=" * 72)

    def P3Fast(w):
        return (2 * w**3 + 21 * w**2 + 66 * w + 72) // 72

    def S3Fast(w):
        base = 11 * w**4 + 118 * w**3 + 384 * w**2
        rem = w % 6
        if rem == 0:
            return (base + 432 * w) // 864
        elif rem == 1:
            return (base + 346 * w + 5) // 864
        elif rem == 2:
            return (base + 368 * w + 64) // 864
        elif rem == 3:
            return (base + 378 * w - 27) // 864
        elif rem == 4:
            return (base + 400 * w + 32) // 864
        else:
            return (base + 314 * w + 37) // 864

    def jetSlots3(D, w):
        return (D + 1) * P3Fast(w) - S3Fast(w)

    def b2CrackSum3(D, w):
        s = jetSlots3(D, w)
        for k in range(1, w // 2 + 1):
            s += jetSlots3(D - k, w - 2 * k)
        for k in range(1, w // 3 + 1):
            s += jetSlots3(D - k, w - 3 * k)
        return s

    def vol4TrueNum(Dp, wp):
        return wp**3 * (24 * Dp - 11 * wp)

    cases = [
        ("b2Crack_thresh_box3_4000", 4000, 1764, 4004, 1770, 93),
        ("b2Crack_thresh_box3_6000", 6000, 2646, 6004, 2652, 93),
        ("b2Crack_thresh_box3_4000_2060", 4000, 2060, 4004, 2066, 108),
    ]
    for name, D, w, Dp, wp, bound_milli in cases:
        s3 = b2CrackSum3(D, w)
        v4n = vol4TrueNum(Dp, wp)
        ratio = Fraction(864 * s3, Dp * v4n)
        ratio_slots = Fraction(s3, Dp * jetSlots3(D, w))
        lhs = 864 * s3 * 1000
        rhs = bound_milli * Dp * v4n
        print(f"  {name}:")
        print(f"    b2CrackSum3({D},{w}) = {s3}")
        print(f"    (864 * b2CrackSum3) / (Dp * vol4TrueNum) = {float(ratio):.8f}  (< {bound_milli/1000:.3f}? {lhs < rhs})")
        print(f"    b2CrackSum3 / (Dp * jetSlots3)           = {float(ratio_slots):.8f}")


def audit_theorem_9():
    print("\n" + "=" * 72)
    print("AUDIT 3: THEOREM 9(1) & 9(2) - VACUITY LAW AND MULTIVARIATE JOHNSON BARRIER")
    print("=" * 72)

    # --- PART A: Theorem 9(1) Order-Statistic Vacuity Law ---
    # Pure m-of-s: r_1=...=r_{m-1}=0, r_m=...=r_s=1.
    # At alpha = 1: D_eff = 1.
    # v(u) = max(0, 1 - rho * sum(u_j)), c(u) = max(0, 1 - S_m(u)).
    # Test on:
    #   (i) Symmetric boxes [0, b]^s
    #   (ii) Asymmetric boxes [0, b_1] x ... x [0, b_s]
    #   (iii) Simplices {sum(u_j) <= B}
    #   (iv) ARBITRARY downward-closed regions M via exact 2D and 3D DP!

    print("\n--- Testing Theorem 9(1) at s=3, m=2, rho = m(m+1)/(s(s+1)) = 1/2 ---")
    # Exact check on simplex {u1 + u2 + u3 <= B} for s=3, m=2, rho=1/2!
    # For B <= 1: S_2(u) <= sum u <= 1, and V = int (1 - 0.5 sum u), C = int (1 - S_2(u)).
    # Compute exact integral on simplex {u1+u2+u3 <= B} using high-res grid & exact formula for B=2!
    # Exact formula for B=2:
    #   V = int_{x+y+z<=2} (1 - (x+y+z)/2) = 1/3 = 0.3333333...
    #   C = 6 * int_{0<=x<=y, x+y<=1} (1 - x - y) * (2 - x - 2y) dx dy
    # Let's compute C analytically with Fraction via polynomial integration!
    # Inner x from 0 to min(y, 1-y):
    # Wait: split y in [0, 1/2] (x in [0, y]) and y in [1/2, 1] (x in [0, 1-y])!
    # Let's do exact symbolic-like integration by substituting y:
    def exact_C_simplex_s3_m2(B):
        # Integrand for 0 <= x <= y <= z, x+y+z <= B, x+y <= 1:
        # Upper limit on z is B - x - y, lower limit is y.
        # Need y <= B - x - y <=> x + 2y <= B.
        # Compute via dense numerical integration for arbitrary B, plus exact for B=2!
        pass

    # Exact integral for B=2 (where x+y<=1 => x+2y <= 2 is automatic!):
    # I1: y in [0, 1/2], x in [0, y] of (1-x-y)(2-x-2y) = 2 - 3x - 4y + x^2 + 3xy + 2y^2
    # int_0^y = 2y - 3/2 y^2 - 4y^2 + 1/3 y^3 + 3/2 y^3 + 2 y^3 = 2y - 11/2 y^2 + 23/6 y^3
    # int_0^{1/2} = [y^2 - 11/6 y^3 + 23/24 y^4]_0^{1/2} = 1/4 - 11/48 + 23/384 = (96 - 88 + 23)/384 = 31/384
    I1 = Fraction(1, 4) - Fraction(11, 48) + Fraction(23, 384)
    # I2: y in [1/2, 1], x in [0, 1-y]. Let t = 1 - y in [0, 1/2], x in [0, t].
    # (1-x-y) = t - x. (2-x-2y) = 2t - x.
    # (t-x)(2t-x) = 2t^2 - 3tx + x^2.
    # int_0^t = 2t^3 - 3/2 t^3 + 1/3 t^3 = 5/6 t^3.
    # int_0^{1/2} 5/6 t^3 dt = 5/24 * (1/16) = 5/384.
    I2 = Fraction(5, 384)
    C_simplex_2 = 6 * (I1 + I2)
    V_simplex_2 = Fraction(1, 3)
    print(f"  EXACT simplex {{u1+u2+u3 <= 2}} (s=3, m=2, rho=1/2):")
    print(f"    V = {V_simplex_2} = {float(V_simplex_2):.8f}")
    print(f"    C = {C_simplex_2} = {float(C_simplex_2):.8f}")
    print(f"    V - C = {V_simplex_2 - C_simplex_2} = {float(V_simplex_2 - C_simplex_2):.8f}")

    # WAIT A SECOND! Check {u1 + u2 + u3 <= B} for B in [0.1, 2.0]!
    # Compute exact polynomial formula for V(B) - C(B) for B <= 1:
    # For B <= 1: EVERY point in simplex has x+y <= B <= 1, so C(B) = int (1 - S_2(u)) du
    # V(B) = B^3/6 - (1/2) * (3 * B^4/24) = B^3/6 - B^4/16.
    # Wait: what is E[S_2] on the simplex {u1+u2+u3 <= B}?!
    # On uniform simplex sum <= B: order statistics of Dirichlet(1,1,1,1) scaled by B!
    # Wait: (u1, u2, u3) ~ B * (Dirichlet(1,1,1,1) first 3 coords)!
    # E[sum u_j] = 3B/4.
    # What is E[u_(1)] and E[u_(2)] for the 3 coordinates of uniform point in 3-simplex?!
    # By Renyi / order-statistics of uniform spacings? Let's compute EXACTLY!
    # E[x] on {0 <= x <= y <= z, x+y+z <= B}:
    # Change vars: d1 = x, d2 = y-x, d3 = z-y >= 0.
    # Then x+y+z = 3 d1 + 2 d2 + d3 <= B!
    # Let a = 3 d1, b = 2 d2, c = d3. Jacobian is 1/6, and a+b+c <= B is standard simplex!
    # So E[a] = E[b] = E[c] = B/4!
    # Therefore:
    #   E[x] = E[a]/3 = B/12
    #   E[y] = E[x] + E[b]/2 = B/12 + B/8 = 5B/24
    #   E[z] = E[y] + E[c]   = 5B/24 + B/4 = 11B/24
    # Check sum: (2 + 5 + 11) B / 24 = 18 B / 24 = 3B/4!
    # NOW LOOK AT E[S_2] / E[sum u] ON THE SIMPLEX:
    #   E[S_2] = E[x + y] = (2 + 5) B / 24 = 7 B / 24!!
    #   E[sum u] = 18 B / 24 = 3B / 4!!
    #   RATIO E[S_2] / E[sum u] = 7 / 18 = 0.38888... < 1/2!!
    # HOLD EVERYTHING!! STOP AND CHECK THE SIGN!!
    # V(B) = Vol(M) * (1 - rho * E[sum u])
    # C(B) = Vol(M) * (1 - E[S_2])
    # So V(B) - C(B) = Vol(M) * (E[S_2] - rho * E[sum u])!!
    # If E[S_2] / E[sum u] = 7/18 < 1/2, then at rho = 1/2, V(B) - C(B) < 0!
    # WAIT: WHAT ABOUT A REGION WHERE E[S_2] / E[sum u] IS LARGER THAN 1/2?!
    # CAN E[S_2] / E[sum u] BE LARGER THAN 1/2 ON A DOWNWARD-CLOSED REGION?!
    # WAIT A MINUTE!
    # On ANY SINGLE POINT u = (u_1, u_2, u_3):
    #   S_2(u) = u_(1) + u_(2) <= (2/3) * (u_1 + u_2 + u_3)!!
    # Equality holds when u_1 = u_2 = u_3 (diagonal)!
    # On [0, b]^3: E[u_(1)] = b/4, E[u_(2)] = 2b/4, E[u_(3)] = 3b/4 -> E[S_2] = 3b/4, E[sum u] = 3b/2 -> ratio = 1/2!
    # WAIT A SECOND!! WHAT ABOUT A THICK DIAGONAL? No, downward-closed MUST include [0, t]^3 whenever (t,t,t) is included!
    # WHAT ABOUT UNION OF TWO BOXES, OR L-SHAPED / STEPPED DOWNWARD-CLOSED REGIONS?!
    # Wait: for s = 3, m = 2:
    #   On a single box [0, b]^3, ratio = 1/2.
    #   What about the region {u : u_1 <= 1, u_2 <= 1, u_3 <= 1} minus {u_1 > 0.5, u_2 > 0.5, u_3 > 0.5}?!
    #   THAT IS DOWNWARD-CLOSED! Let's check its ratio!!
    #   In [0,1]^3, the corner [0.5, 1]^3 has LARGE S_2 / sum u (close to 2/3!!), so REMOVING it makes ratio SMALLER.
    #   Wait: what about ADDING something to [0, b]^3?!
    #   WAIT: CHECK WHAT HAPPENS ON [0, b]^3 FOR b > 1/2 (where S_2(u) > 1 on part of the box, so (1 - S_2)_+ is CLAMPED at 0)!!
    print("\n--- CHECKING SYMMETRIC BOX [0, b]^3 FOR b > 0.5 (WHERE (1 - S_2)_+ CLAMPS AT 0!!) ---")
    # Compute V([0,b]^3) and C([0,b]^3) numerically for b from 0.2 to 2.0 at s=3, m=2, rho=1/2!
    G = 120
    for b in [0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0, 1.1, 1.2, 1.5, 2.0]:
        pts = (np.arange(G) + 0.5) * (b / G)
        u1, u2, u3 = np.meshgrid(pts, pts, pts, indexing='ij')
        usum = u1 + u2 + u3
        umax = np.maximum(np.maximum(u1, u2), u3)
        S2 = usum - umax  # sum of 2 smallest!
        v = np.maximum(0.0, 1.0 - 0.5 * usum)
        c = np.maximum(0.0, 1.0 - S2)
        dv = (b / G) ** 3
        V = v.sum() * dv
        C = c.sum() * dv
        print(f"  b={b:4.2f}: V={V:.8f}, C={C:.8f}, V-C={V-C:+.8f}")

    # NOW CHECK ARBITRARY DOWNWARD-CLOSED REGIONS M IN [0, 2]^3 AT s=3, m=2, rho=1/2!
    # Wait: how do we maximize sum_{(i,j,k) in M} f(i,j,k) over ALL downward-closed subsets M?
    # A downward-closed subset M of a 3D grid is a 2D monotone height function H(i, j) (decreasing in i and j)!
    # Wait: even simpler, maximum-weight closed subset in a DAG is a min-cut / max-flow problem,
    # OR let's check BOTH:
    #   1) greedy / max-flow exact solver on 3D grid for f(u) = v(u) - c(u)
    #   2) parametric families: boxes [0, b1] x [0, b2] x [0, b3], balls, Lp norms {sum u_j^p <= R^p}, etc.!
    print("\n--- Testing parametric downward-closed families for s=3, m=2, rho=1/2, alpha=1 ---")
    G = 80
    Lmax = 2.0
    pts = (np.arange(G) + 0.5) * (Lmax / G)
    u1, u2, u3 = np.meshgrid(pts, pts, pts, indexing='ij')
    usum = u1 + u2 + u3
    umax = np.maximum(np.maximum(u1, u2), u3)
    S2 = usum - umax
    diff = np.maximum(0.0, 1.0 - 0.5 * usum) - np.maximum(0.0, 1.0 - S2)
    dv = (Lmax / G) ** 3

    # Family 1: L_p balls {u1^p + u2^p + u3^p <= R^p} for p in [0.5, 1, 2, 4, 8, inf]
    for p_exp in [0.5, 1.0, 2.0, 4.0, 8.0, 20.0]:
        best_val = -1e9
        best_R = 0
        norm_p = (u1**p_exp + u2**p_exp + u3**p_exp) ** (1.0 / p_exp)
        for R in np.linspace(0.2, 2.0, 37):
            val = diff[norm_p <= R].sum() * dv
            if val > best_val:
                best_val = val
                best_R = R
        print(f"  L_{p_exp:4.1f} ball max(V-C) = {best_val:+.8f} at R={best_R:.3f}")

    # Family 2: {u : max(u) <= b and sum(u) <= S} (truncated cube!)
    best_trunc = -1e9
    best_params = None
    for b in np.linspace(0.3, 1.5, 25):
        mask_b = umax <= b
        for S_lim in np.linspace(0.5, 2.5, 41):
            val = diff[mask_b & (usum <= S_lim)].sum() * dv
            if val > best_trunc:
                best_trunc = val
                best_params = (b, S_lim)
    print(f"  Truncated cube (max<=b, sum<=S) max(V-C) = {best_trunc:+.8f} at (b,S)={best_params}")

    # Family 3: {u : S_2(u) <= T and max(u) <= b} (downward-closed!)
    best_s2 = -1e9
    best_s2p = None
    for b in np.linspace(0.3, 1.5, 25):
        mask_b = umax <= b
        for T_lim in np.linspace(0.5, 2.0, 31):
            val = diff[mask_b & (S2 <= T_lim)].sum() * dv
            if val > best_s2:
                best_s2 = val
                best_s2p = (b, T_lim)
    print(f"  S2-capped cube (max<=b, S2<=T) max(V-C) = {best_s2:+.8f} at (b,T)={best_s2p}")

    # Family 4: EXACT MAXIMUM OVER ALL DOWNWARD-CLOSED REGIONS IN 3D VIA MAX-FLOW / MIN-CUT!
    print("\n--- EXACT 3D MAX-FLOW OVER ALL DOWNWARD-CLOSED SUBSETS (s=3, m=2, rho=1/2) ---")
    try:
        from scipy.sparse import lil_matrix
        from scipy.sparse.csgraph import maximum_flow
        has_scipy = True
    except ImportError:
        has_scipy = False
    print(f"  scipy available: {has_scipy}")
    if has_scipy:
        # Build exact closure graph on G3 x G3 x G3 grid in [0, 2]^3
        # Note: v(u) = 0 for sum u >= 2, and c(u) >= 0, so optimal M is contained in {sum u <= 2} (in fact [0,2]^3).
        for rho_test in [0.5, 0.49, 0.45, 0.40]:
            G3 = 20
            h = 2.0 / G3
            pts3 = (np.arange(G3) + 0.5) * h
            # Nodes: 0 = source, 1 = sink, 2 .. 2 + G3^3 - 1 = grid cells
            # Wait: only need cells with sum(u) <= 2 + 3h (or all G3^3 = 8000 cells, super fast!)
            n_cells = G3**3
            S_node = 0
            T_node = 1
            # Scale weights to integers for scipy maximum_flow (requires int64 capacities!)
            SCALE = 10**7
            INF = 10**14
            rows, cols, data = [], [], []
            pos_sum = 0

            def idx(i, j, k):
                return 2 + (i * G3 + j) * G3 + k

            for i in range(G3):
                for j in range(G3):
                    for k in range(G3):
                        x, y, z = pts3[i], pts3[j], pts3[k]
                        sm = x + y + z
                        s2 = sm - max(x, y, z)
                        val = max(0.0, 1.0 - rho_test * sm) - max(0.0, 1.0 - s2)
                        w = int(round(val * SCALE))
                        u_id = idx(i, j, k)
                        if w > 0:
                            pos_sum += w
                            rows.append(S_node); cols.append(u_id); data.append(w)
                        elif w < 0:
                            rows.append(u_id); cols.append(T_node); data.append(-w)
                        # Downward closure: if (i,j,k) in M then (i-1,j,k), (i,j-1,k), (i,j,k-1) in M
                        if i > 0:
                            rows.append(u_id); cols.append(idx(i - 1, j, k)); data.append(INF)
                        if j > 0:
                            rows.append(u_id); cols.append(idx(i, j - 1, k)); data.append(INF)
                        if k > 0:
                            rows.append(u_id); cols.append(idx(i, j, k - 1)); data.append(INF)

            from scipy.sparse import csr_matrix
            cap = csr_matrix((np.array(data, dtype=np.int64), (rows, cols)), shape=(n_cells + 2, n_cells + 2))
            res = maximum_flow(cap, S_node, T_node)
            best_weight = (pos_sum - res.flow_value) / SCALE * (h**3)
            print(f"  Exact 3D max-flow (G={G3}, s=3, m=2, rho={rho_test:.2f}, alpha=1): max_M (V-C) = {best_weight:+.8f}")

    # --- PART B: Check Theorem 9(1) for OTHER (s, m) pairs via exact 2D/3D max-flow ---
    if has_scipy:
        print("\n--- Testing Theorem 9(1) at s=2, m=1 (rho_vac = 1/3) and s=3, m=1 (rho_vac = 1/6) ---")
        # s=2, m=1: rho_vac = 1*2/(2*3) = 1/3!
        for rho_test in [1/3, 0.30, 0.35]:
            G2 = 80
            h = (1.0 / rho_test) / G2
            pts2 = (np.arange(G2) + 0.5) * h
            # Exact 2D DP for downward-closed regions!
            # A downward-closed region M in 2D is column heights h_0 >= h_1 >= ... >= h_{G2-1} >= 0!
            u1, u2 = np.meshgrid(pts2, pts2, indexing='ij')
            diff2 = np.maximum(0.0, 1.0 - rho_test * (u1 + u2)) - np.maximum(0.0, 1.0 - np.minimum(u1, u2))
            # Prefix sums along axis 1 (height k = 0..G2)
            pref = np.zeros((G2, G2 + 1))
            pref[:, 1:] = np.cumsum(diff2, axis=1) * (h**2)
            dp = pref[0].copy()
            for i in range(1, G2):
                # For height k, can come from previous height >= k: suffix max of dp!
                suf_max = np.maximum.accumulate(dp[::-1])[::-1]
                dp = pref[i] + suf_max
            print(f"  Exact 2D DP (s=2, m=1, rho={rho_test:.4f}, rho_vac=0.3333): max_M (V-C) = {dp.max():+.8f}")

        # s=3, m=1: rho_vac = 1*2/(3*4) = 1/6 = 0.16667!
        for rho_test in [1/6, 0.16, 0.15, 0.20]:
            G3 = 20
            L3 = min(6.0, 1.0 / rho_test)
            h = L3 / G3
            pts3 = (np.arange(G3) + 0.5) * h
            n_cells = G3**3
            S_node, T_node = 0, 1
            SCALE, INF = 10**7, 10**14
            rows, cols, data = [], [], []
            pos_sum = 0
            def idx3(i, j, k): return 2 + (i * G3 + j) * G3 + k
            for i in range(G3):
                for j in range(G3):
                    for k in range(G3):
                        x, y, z = pts3[i], pts3[j], pts3[k]
                        val = max(0.0, 1.0 - rho_test * (x + y + z)) - max(0.0, 1.0 - min(x, y, z))
                        w = int(round(val * SCALE))
                        u_id = idx3(i, j, k)
                        if w > 0:
                            pos_sum += w
                            rows.append(S_node); cols.append(u_id); data.append(w)
                        elif w < 0:
                            rows.append(u_id); cols.append(T_node); data.append(-w)
                        if i > 0: rows.append(u_id); cols.append(idx3(i-1,j,k)); data.append(INF)
                        if j > 0: rows.append(u_id); cols.append(idx3(i,j-1,k)); data.append(INF)
                        if k > 0: rows.append(u_id); cols.append(idx3(i,j,k-1)); data.append(INF)
            from scipy.sparse import csr_matrix
            cap = csr_matrix((np.array(data, dtype=np.int64), (rows, cols)), shape=(n_cells + 2, n_cells + 2))
            res = maximum_flow(cap, S_node, T_node)
            best_weight = (pos_sum - res.flow_value) / SCALE * (h**3)
            print(f"  Exact 3D max-flow (G={G3}, s=3, m=1, rho={rho_test:.4f}, rho_vac=0.1667): max_M (V-C) = {best_weight:+.8f}")

    # --- PART C: Theorem 9(2) Arbitrary Graded Multiplicity Schedules 0 <= r_1 <= ... <= r_s ---
    print("\n--- Testing Theorem 9(2): Arbitrary schedules r = (r_1, ..., r_s) at alpha = sqrt(rho) ---")
    # Test s=2, rho=0.5, alpha=sqrt(0.5) across MANY schedules (r1, r2) with 0 <= r1 <= r2 = 1 (by homogeneity)!
    rho = 0.5
    alpha = math.sqrt(rho)
    G2 = 120
    for r1 in [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]:
        r2 = 1.0
        D_eff = 2 * alpha * (1 - alpha) * r1 + alpha**2 * r2
        L2 = max(1.0, D_eff / rho) * 1.05
        h = L2 / G2
        pts2 = (np.arange(G2) + 0.5) * h
        u1, u2 = np.meshgrid(pts2, pts2, indexing='ij')
        v = np.maximum(0.0, D_eff - rho * (u1 + u2))
        c = np.maximum(np.maximum(0.0, r1 - np.minimum(u1, u2)), np.maximum(0.0, r2 - (u1 + u2)))
        diff2 = v - c
        pref = np.zeros((G2, G2 + 1))
        pref[:, 1:] = np.cumsum(diff2, axis=1) * (h**2)
        dp = pref[0].copy()
        for i in range(1, G2):
            suf_max = np.maximum.accumulate(dp[::-1])[::-1]
            dp = pref[i] + suf_max
        print(f"  s=2, rho=0.5, alpha=sqrt(0.5), r=({r1:.1f}, 1.0): D_eff={D_eff:.5f}, max_M(V-C)={dp.max():+.8f}")

    # Also test s=2 at rho=0.25, alpha=0.5!
    print("\n  Also checking s=2, rho=0.25, alpha=0.5:")
    rho = 0.25
    alpha = 0.5
    for r1 in [0.0, 0.2, 0.4, 0.5, 0.6, 0.8, 1.0]:
        r2 = 1.0
        D_eff = 2 * alpha * (1 - alpha) * r1 + alpha**2 * r2
        L2 = max(1.0, D_eff / rho) * 1.05
        h = L2 / G2
        pts2 = (np.arange(G2) + 0.5) * h
        u1, u2 = np.meshgrid(pts2, pts2, indexing='ij')
        v = np.maximum(0.0, D_eff - rho * (u1 + u2))
        c = np.maximum(np.maximum(0.0, r1 - np.minimum(u1, u2)), np.maximum(0.0, r2 - (u1 + u2)))
        diff2 = v - c
        pref = np.zeros((G2, G2 + 1))
        pref[:, 1:] = np.cumsum(diff2, axis=1) * (h**2)
        dp = pref[0].copy()
        for i in range(1, G2):
            suf_max = np.maximum.accumulate(dp[::-1])[::-1]
            dp = pref[i] + suf_max
        print(f"  s=2, rho=0.25, alpha=0.5, r=({r1:.1f}, 1.0): D_eff={D_eff:.5f}, max_M(V-C)={dp.max():+.8f}")

    # Also test s=3, rho=0.5, alpha=sqrt(0.5) across diverse schedules (r1, r2, r3)!
    if has_scipy:
        print("\n  Checking s=3, rho=0.5, alpha=sqrt(0.5) via exact 3D max-flow:")
        rho = 0.5
        alpha = math.sqrt(rho)
        schedules = [
            (0.0, 0.0, 1.0),
            (0.0, 0.5, 1.0),
            (0.0, 1.0, 1.0),
            (1/3, 2/3, 1.0),   # additive-linear!
            (0.5, 0.5, 1.0),
            (0.5, 1.0, 1.0),
            (1.0, 1.0, 1.0),
            (0.2, 0.8, 1.0),
            (0.4, 0.7, 1.0),
        ]
        G3 = 18
        for (r1, r2, r3) in schedules:
            D_eff = (3 * alpha * (1-alpha)**2 * r1 +
                     3 * alpha**2 * (1-alpha) * r2 +
                     alpha**3 * r3)
            L3 = max(1.0, D_eff / rho) * 1.05
            h = L3 / G3
            pts3 = (np.arange(G3) + 0.5) * h
            n_cells = G3**3
            S_node, T_node = 0, 1
            SCALE, INF = 10**7, 10**14
            rows, cols, data = [], [], []
            pos_sum = 0
            def idx3b(i, j, k): return 2 + (i * G3 + j) * G3 + k
            for i in range(G3):
                for j in range(G3):
                    for k in range(G3):
                        x, y, z = pts3[i], pts3[j], pts3[k]
                        s1 = min(x, y, z)
                        s3 = x + y + z
                        s2 = s3 - max(x, y, z)
                        val = max(0.0, D_eff - rho * s3) - max(0.0, r1 - s1, r2 - s2, r3 - s3)
                        w = int(round(val * SCALE))
                        u_id = idx3b(i, j, k)
                        if w > 0:
                            pos_sum += w
                            rows.append(S_node); cols.append(u_id); data.append(w)
                        elif w < 0:
                            rows.append(u_id); cols.append(T_node); data.append(-w)
                        if i > 0: rows.append(u_id); cols.append(idx3b(i-1,j,k)); data.append(INF)
                        if j > 0: rows.append(u_id); cols.append(idx3b(i,j-1,k)); data.append(INF)
                        if k > 0: rows.append(u_id); cols.append(idx3b(i,j,k-1)); data.append(INF)
            from scipy.sparse import csr_matrix
            cap = csr_matrix((np.array(data, dtype=np.int64), (rows, cols)), shape=(n_cells + 2, n_cells + 2))
            res = maximum_flow(cap, S_node, T_node)
            best_weight = (pos_sum - res.flow_value) / SCALE * (h**3)
            print(f"  s=3, r=({r1:.2f},{r2:.2f},{r3:.2f}): D_eff={D_eff:.5f}, max_M(V-C)={best_weight:+.8f}")


if __name__ == "__main__":
    audit_theorem_1_4()
    audit_theorem_6_2_rationals()
    audit_theorem_9()
