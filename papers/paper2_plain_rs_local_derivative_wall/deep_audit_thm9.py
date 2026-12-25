#!/usr/bin/env python3
"""
Deep mathematical investigation of:
1. Theorem 9(1): Does V(M) <= C(M) hold for ALL downward-closed M at rho = m(m+1)/(s(s+1))?
   Let's check exact integrals of the max-flow maximizer AND exact analytical formulas on boxes/truncated boxes!
2. Theorem 9(2): Does V(M) <= C(M) hold for ALL graded schedules 0 <= r_1 <= ... <= r_s at alpha <= sqrt(rho)?
   Check s=2 and s=3 at high grid resolution AND exact piecewise integrals!
3. Also check WHY s=3, m=1, rho=1/6 gave +0.031725 in 3D max-flow!
"""
import math
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow


def solve_2d_exact_dp(rho, alpha, r1, r2, G=300):
    D_eff = 2 * alpha * (1 - alpha) * r1 + alpha**2 * r2
    L = max(1.0, D_eff / rho) * 1.02
    h = L / G
    # Use 2x2 Gauss-Legendre quadrature inside each grid cell to avoid piecewise-linear midpoint bias!
    gl_x = np.array([0.5 - 0.5 / math.sqrt(3), 0.5 + 0.5 / math.sqrt(3)])
    cell_diff = np.zeros((G, G))
    for gx in gl_x:
        for gy in gl_x:
            u1 = (np.arange(G) + gx) * h
            u2 = (np.arange(G) + gy) * h
            U1, U2 = np.meshgrid(u1, u2, indexing='ij')
            v = np.maximum(0.0, D_eff - rho * (U1 + U2))
            c = np.maximum(np.maximum(0.0, r1 - np.minimum(U1, U2)),
                           np.maximum(0.0, r2 - (U1 + U2)))
            cell_diff += 0.25 * (v - c)
    pref = np.zeros((G, G + 1))
    pref[:, 1:] = np.cumsum(cell_diff, axis=1) * (h**2)
    dp = pref[0].copy()
    back = np.zeros((G, G + 1), dtype=int)
    for i in range(1, G):
        # Track argmax of suffix
        suf_max = np.empty(G + 1)
        suf_arg = np.empty(G + 1, dtype=int)
        best_v = -1e100
        best_k = G
        for k in range(G, -1, -1):
            if dp[k] > best_v:
                best_v = dp[k]
                best_k = k
            suf_max[k] = best_v
            suf_arg[k] = best_k
        dp = pref[i] + suf_max
        back[i] = suf_arg
    best_val = dp.max()
    # Reconstruct optimal height profile
    k = int(np.argmax(dp))
    heights = [0] * G
    heights[G - 1] = k
    for i in range(G - 1, 0, -1):
        k = back[i, k]
        heights[i - 1] = k
    return best_val, h, heights


def solve_3d_maxflow(rho, alpha, r1, r2, r3, G=24, L_override=None):
    D_eff = (3 * alpha * (1 - alpha)**2 * r1 +
             3 * alpha**2 * (1 - alpha) * r2 +
             alpha**3 * r3)
    L = L_override if L_override else (D_eff / rho)
    h = L / G
    # Average over 2x2x2 Gauss-Legendre points per cell to eliminate midpoint error!
    gl = [0.5 - 0.5 / math.sqrt(3), 0.5 + 0.5 / math.sqrt(3)]
    n_cells = G**3
    S_node, T_node = 0, 1
    SCALE, INF = 10**8, 10**15
    rows, cols, data = [], [], []
    pos_sum = 0
    vals = np.zeros((G, G, G))
    for gx in gl:
        for gy in gl:
            for gz in gl:
                u = (np.arange(G) + gx) * h
                v_ = (np.arange(G) + gy) * h
                w_ = (np.arange(G) + gz) * h
                X, Y, Z = np.meshgrid(u, v_, w_, indexing='ij')
                S3 = X + Y + Z
                S1 = np.minimum(np.minimum(X, Y), Z)
                S2 = S3 - np.maximum(np.maximum(X, Y), Z)
                vv = np.maximum(0.0, D_eff - rho * S3)
                cc = np.maximum(0.0, np.maximum(r1 - S1, np.maximum(r2 - S2, r3 - S3)))
                vals += 0.125 * (vv - cc)

    def idx(i, j, k):
        return 2 + (i * G + j) * G + k

    for i in range(G):
        for j in range(G):
            for k in range(G):
                w = int(round(vals[i, j, k] * SCALE))
                u_id = idx(i, j, k)
                if w > 0:
                    pos_sum += w
                    rows.append(S_node); cols.append(u_id); data.append(w)
                elif w < 0:
                    rows.append(u_id); cols.append(T_node); data.append(-w)
                if i > 0: rows.append(u_id); cols.append(idx(i-1,j,k)); data.append(INF)
                if j > 0: rows.append(u_id); cols.append(idx(i,j-1,k)); data.append(INF)
                if k > 0: rows.append(u_id); cols.append(idx(i,j,k-1)); data.append(INF)

    cap = csr_matrix((np.array(data, dtype=np.int64), (rows, cols)), shape=(n_cells + 2, n_cells + 2))
    res = maximum_flow(cap, S_node, T_node)
    best_weight = (pos_sum - res.flow_value) / SCALE * (h**3)
    return best_weight, vals, h


print("=== 1. HIGH-PRECISION CHECK OF s=2, m=1 (rho_vac = 1/3) ===")
for rho in [1/3, 0.34, 0.35, 0.36, 0.38, 0.40]:
    val, h, heights = solve_2d_exact_dp(rho, 1.0, 1.0, 1.0, G=200)
    nz = [(i * h, heights[i] * h) for i in range(len(heights)) if heights[i] > 0]
    shape_desc = f"max_x={nz[-1][0]:.3f}, max_y={nz[0][1]:.3f}" if nz else "EMPTY"
    print(f"  s=2, m=1, rho={rho:.4f}: max_M(V-C) = {val:+.8f} ({shape_desc})")

print("\n=== 2. HIGH-PRECISION CHECK OF s=3, m=2 (rho_vac = 1/2) & s=3, m=1 (rho_vac = 1/6) ===")
for (m, r_tup, rhos) in [
    (2, (0.0, 1.0, 1.0), [0.50, 0.49, 0.51, 0.52]),
    (1, (1.0, 1.0, 1.0), [1/6, 0.18, 0.20, 0.22, 0.25]),
]:
    for rho in rhos:
        val, vals, h = solve_3d_maxflow(rho, 1.0, *r_tup, G=24)
        print(f"  s=3, m={m}, rho={rho:.4f}: max_M(V-C) = {val:+.8f}")

print("\n=== 3. ANALYTICAL CHECK: WHAT HAPPENS ON [0, b]^s WHEN b -> 0 vs b > 1/m? ===")
# Wait! For s=2, m=1, rho = 1/3:
# Check the region M = [0, b]^2 \ {u1 + u2 > 1/rho} OR M = {u1 <= b, u2 <= b, u1 + u2 <= S}!
# Let's print the actual 2D optimal region for s=2, m=1, rho = 0.34!
val, h, heights = solve_2d_exact_dp(0.34, 1.0, 1.0, 1.0, G=100)
print(f"\nOptimal 2D region for s=2, m=1, rho=0.34: val={val:+.8f}")
for i in range(0, 100, 5):
    if heights[i] > 0:
        print(f"  x={i*h:.3f}: y_max={heights[i]*h:.3f}")

print("\n=== 4. CHECKING Theorem 9(2) WITH GAUSS-LEGENDRE QUADRATURE (eliminating midpoint error!) ===")
for (rho, alpha) in [(0.5, math.sqrt(0.5)), (0.25, 0.5), (0.1, math.sqrt(0.1))]:
    print(f"\n  s=2, rho={rho}, alpha=sqrt(rho)={alpha:.6f}:")
    for r1 in [0.0, 0.25, 0.5, 0.75, 1.0]:
        val, h, heights = solve_2d_exact_dp(rho, alpha, r1, 1.0, G=200)
        print(f"    r=({r1:.2f}, 1.00): max_M(V-C) = {val:+.10f}")

print("\n  s=3, rho=0.5, alpha=sqrt(0.5) with Gauss-Legendre 2x2x2:")
rho = 0.5
alpha = math.sqrt(rho)
for r_tup in [(0.0, 0.0, 1.0), (0.0, 0.5, 1.0), (0.0, 1.0, 1.0),
              (1/3, 2/3, 1.0), (0.4, 0.7, 1.0), (0.5, 0.8, 1.0),
              (0.5, 1.0, 1.0), (1.0, 1.0, 1.0)]:
    val, _, _ = solve_3d_maxflow(rho, alpha, *r_tup, G=22)
    print(f"    r={tuple(round(x,2) for x in r_tup)}: max_M(V-C) = {val:+.10f}")
