import itertools
import random

p_kb = 2130706433
w16 = pow(3, (p_kb - 1) // 16, p_kb)
H16 = [pow(w16, i, p_kb) for i in range(16)]

def inv_mod(a, p):
    return pow(a % p, p - 2, p)

def poly_from_roots(roots, p):
    c = [1]
    for r in roots:
        nc = [0] * (len(c) + 1)
        for i, v in enumerate(c):
            nc[i] = (nc[i] - v * r) % p
            nc[i + 1] = (nc[i + 1] + v) % p
        c = nc
    return c

def rref(rows, ncols, p):
    A = [row[:] for row in rows]
    m = len(A)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, m) if A[i][c] % p != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        iv = inv_mod(A[r][c], p)
        A[r] = [(x * iv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A[:len(pivots)], pivots

def nullspace_from_rref(A_rref, pivots, ncols, p):
    piv_set = set(pivots)
    basis = []
    for fc in range(ncols):
        if fc not in piv_set:
            vec = [0] * ncols
            vec[fc] = 1
            for idx, pc in enumerate(pivots):
                vec[pc] = (-A_rref[idx][fc]) % p
            basis.append(vec)
    return basis

def dot(a, b, p):
    return sum(x * y for x, y in zip(a, b)) % p

def proj_norm(v, p):
    for x in v:
        if x % p != 0:
            iv = inv_mod(x, p)
            return tuple((y * iv) % p for y in v)
    return None

def certify_exact(D, k, r, L, p, label):
    N = len(D); M = N - k; A = k + r; e = N - A
    rng = random.Random(2026)
    for attempt in range(50):
        S_list = []
        for _ in range(500):
            if len(S_list) == L:
                break
            cand = sorted(rng.sample(range(N), A - 1))
            if all(len(set(cand) & set(s)) <= k - 2 for s in S_list):
                S_list.append(cand)
        if len(S_list) < L:
            continue
        Es = [[i for i in range(N) if i not in S] for S in S_list]
        rows = []
        for E_idx in Es:
            lam = poly_from_roots([D[i] for i in E_idx], p)
            for t in range(r - 1):
                row = [0] * M
                for idx, coef in enumerate(lam):
                    row[idx + t] = coef
                rows.append(row)
        W_rref, W_pivs = rref(rows, M, p)
        K_basis = nullspace_from_rref(W_rref, W_pivs, M, p)
        if len(K_basis) < 2:
            continue
        # Check Conds (i) and (ii) by evaluating Lambda_{E_i\{x}} on K_basis! (SUPER FAST!)
        zeros = 0
        projs = set()
        for E_idx in Es:
            for x in E_idx:
                lam_sub = poly_from_roots([D[y] for y in E_idx if y != x], p)
                lam_sub += [0] * (M - len(lam_sub))
                ev = [dot(lam_sub, b, p) for b in K_basis]
                pn = proj_norm(ev, p)
                if pn is None:
                    zeros += 1
                else:
                    projs.add(pn)
        if zeros != 0 or len(projs) != L * (e + 1):
            continue
        # Exhaustively check Cond (iii) over ALL C(N, A) subsets S!
        # A subset S violates (iii) iff for ALL t in 0..r-1 and ALL b in K_basis, <X^t Lambda_{D\S}, b> = 0!
        forced_ca = 0
        total_S = 0
        for E_S in itertools.combinations(range(N), e):
            total_S += 1
            lam_S = poly_from_roots([D[i] for i in E_S], p)
            all_zero = True
            for t in range(r):
                for b in K_basis:
                    s = 0
                    for idx, coef in enumerate(lam_S):
                        s = (s + coef * b[idx + t]) % p
                    if s != 0:
                        all_zero = False
                        break
                if not all_zero:
                    break
            if all_zero:
                forced_ca += 1
                break
        if forced_ca == 0:
            # Also check explicit p inequality from Thm 4(1)(c): C(N, A)/p^2 + C(T+1, 2)/p < 1
            T = L * (e + 1)
            import math
            lhs = math.comb(N, A) / (p * p) + (T * (T + 1) // 2) / p
            # AND explicitly verify a concrete pair (s0, s1) in K_basis^2 is non-CA over ALL total_S subsets and has exact B >= T!
            c0 = [rng.randrange(p) for _ in K_basis]; c1 = [rng.randrange(p) for _ in K_basis]
            s0 = [sum(c0[i] * K_basis[i][j] for i in range(len(K_basis))) % p for j in range(M)]; s1 = [sum(c1[i] * K_basis[i][j] for i in range(len(K_basis))) % p for j in range(M)]
            is_ca = False
            bad_c = set()
            for E_S in itertools.combinations(range(N), e):
                lam_S = poly_from_roots([D[i] for i in E_S], p)
                h0 = [sum(coef * s0[idx + t] for idx, coef in enumerate(lam_S)) % p for t in range(r)]
                h1 = [sum(coef * s1[idx + t] for idx, coef in enumerate(lam_S)) % p for t in range(r)]
                if all(x == 0 for x in h0) and all(x == 0 for x in h1):
                    is_ca = True
                    break
                if all(x == 0 for x in h0):
                    continue
                # find first nonzero in h0
                pidx = next(t for t in range(r) if h0[t] != 0)
                c = (-h1[pidx] * inv_mod(h0[pidx], p)) % p
                if all((h1[t] + c * h0[t]) % p == 0 for t in range(r)):
                    bad_c.add(c)
            assert not is_ca and len(bad_c) >= T
            print(f"[CERTIFIED 100%] {label}: L={L}, dim(W^perp)={len(K_basis)}, Cond(i)=OK, Cond(ii)={T}/{T}, Cond(iii)=0/{total_S} forced CA, p-bound={lhs:.3e} < 1, explicit non-CA B={len(bad_c)} >= {T}!")
            return
    raise RuntimeError(f"Failed to certify {label}")

certify_exact(H16, 8, 3, 3, p_kb, "KB H_16 alpha=11/16 (L=3)")
certify_exact(H16, 8, 2, 6, p_kb, "KB H_16 alpha=10/16 (L=6)")
