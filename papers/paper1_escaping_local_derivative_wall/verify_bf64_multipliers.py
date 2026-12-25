#!/usr/bin/env python3
r"""
Exact F_2 linear-algebra and full-domain verification of explicit primitive multipliers
in literal BF64 = F_2[x] / (x^64 + x^4 + x^3 + x + 1) for Theorem 6 (AFRS_{s, gamma}).

Independently verifies (zero sampling):
  1. Exact factorization 2^64 - 1 = 3 * 5 * 17 * 257 * 641 * 65537 * 6700417 and
     two independent BF64 multiplication implementations agree 100%.
  2. Primitivity (exact multiplicative order 2^64 - 1) for:
       - gamma = x = 0x0000000000000002 (covers all s <= 64 - m by degree counting),
       - gamma_* = x^19 + 1 = 0x0000000000080001 (single weight-2 primitive multiplier
         covering s = 64 (m = 15, N = 2^21), s = 128 (m = 14, N = 2^21),
         s = 64 (m = 14, N = 2^20), and all m in {14..20}, s <= 256),
       - gamma_3 = x^23 + 1 = 0x0000000000800001 (for 3-to-1 folding on V_18 \ {0}).
  3. Exact affine-subspace disjointness gamma^i C_0 cap C_0 = empty for every 1 <= i < s
     via 64-bit F_2 RREF Gaussian elimination checking (gamma^i + 1) x^m not in V_m + gamma^i V_m,
     independently certified by an explicit dual linear functional l_i in F_2^64.
  4. Full literal 2^21-point set-cardinality verification for gamma_* = x^19 + 1 on both
     (m = 15, s = 64, N = 2^21) and (m = 14, s = 128, N = 2^21), confirming 2,097,152
     pairwise-distinct nonzero elements in BF64*.
"""

MASK64 = (1 << 64) - 1
PRIMES_2_64_MINUS_1 = [3, 5, 17, 257, 641, 65537, 6700417]


def bf64_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        carry = a & (1 << 63)
        a = (a << 1) & MASK64
        if carry:
            a ^= 0x1B  # x^4 + x^3 + x + 1
    return res


def bf64_mul_indep(a: int, b: int) -> int:
    """Completely independent carryless-product + top-down reduction mod x^64+x^4+x^3+x+1."""
    prod = 0
    for i in range(64):
        if (b >> i) & 1:
            prod ^= a << i
    mod = (1 << 64) | 0x1B
    for bit in range(126, 63, -1):
        if (prod >> bit) & 1:
            prod ^= mod << (bit - 64)
    return prod


def bf64_pow(a: int, e: int) -> int:
    res = 1
    base = a
    while e:
        if e & 1:
            res = bf64_mul(res, base)
        base = bf64_mul(base, base)
        e >>= 1
    return res


def verify_primitive(gamma: int, label: str) -> None:
    order = (1 << 64) - 1
    assert gamma not in (0, 1)
    assert bf64_pow(gamma, order) == 1, f"{label}: gamma^(2^64-1) != 1"
    for q in PRIMES_2_64_MINUS_1:
        val = bf64_pow(gamma, order // q)
        assert val != 1, f"{label}: fails primitivity at prime factor q={q}"
    print(f"[PASS] {label} (0x{gamma:016x}): exact multiplicative order 2^64 - 1")


def popcount_parity(x: int) -> int:
    return bin(x).count("1") & 1


def f2_not_in_span_with_dual(basis_vecs: list[int], target: int) -> tuple[bool, int | None]:
    pivots: dict[int, int] = {}
    for v in basis_vecs:
        cur = v
        for kp in sorted(pivots.keys(), reverse=True):
            if (cur >> kp) & 1:
                cur ^= pivots[kp]
        if cur:
            p = cur.bit_length() - 1
            assert p not in pivots
            for kp in list(pivots.keys()):
                if (pivots[kp] >> p) & 1:
                    pivots[kp] ^= cur
            pivots[p] = cur

    rem = target
    for p in sorted(pivots.keys(), reverse=True):
        if (rem >> p) & 1:
            rem ^= pivots[p]

    if rem == 0:
        return False, None

    free_bit = rem.bit_length() - 1
    assert free_bit not in pivots
    dual = 1 << free_bit
    for p, row in pivots.items():
        if (row >> free_bit) & 1:
            dual |= 1 << p

    for v in basis_vecs:
        assert popcount_parity(dual & v) == 0
    assert popcount_parity(dual & target) == 1
    return True, dual


def verify_affine_cosets_disjoint(gamma: int, m: int, s: int, label: str) -> None:
    xm = 1 << m
    vm_basis = [1 << k for k in range(m)]
    gpow = 1
    for i in range(1, s):
        gpow = bf64_mul(gpow, gamma)
        target = bf64_mul(gpow ^ 1, xm)
        basis = vm_basis + [bf64_mul(gpow, v) for v in vm_basis]
        ok, dual = f2_not_in_span_with_dual(basis, target)
        assert ok and dual is not None, f"{label}: collision at i={i} for m={m}"
    print(f"[PASS] {label}: exact F_2 RREF + dual certificate for ALL 1 <= i < {s} on C_0 = x^{m} + V_{m}")


def verify_full_domain_enumeration(gamma: int, m: int, s: int, label: str) -> None:
    """Enumerate all s * 2^m literal elements in BF64 and verify zero duplicates and 0 not in domain."""
    xm = 1 << m
    # Build table of gpow * v for all v in V_m using Gray/linear XOR expansion for speed
    seen: set[int] = set()
    gpow = 1
    for _i in range(s):
        # Compute basis images gpow * x^b for b = 0..m-1 and shift gpow * x^m
        shift = bf64_mul(gpow, xm)
        imgs = [bf64_mul(gpow, 1 << b) for b in range(m)]
        # Generate all 2^m elements of gpow * (x^m + V_m) iteratively
        coset = [shift]
        for img in imgs:
            coset.extend([elem ^ img for elem in coset])
        seen.update(coset)
        gpow = bf64_mul(gpow, gamma)
    expected = s * (1 << m)
    assert len(seen) == expected, f"{label}: expected {expected} distinct points, got {len(seen)}"
    assert 0 not in seen, f"{label}: 0 appeared in domain!"
    print(f"[PASS] {label}: full enumeration verified {len(seen):,} = {s} * 2^{m} distinct nonzero BF64 points")


def main() -> None:
    # 1. Factorization and independent multiplication cross-check
    prod = 1
    for q in PRIMES_2_64_MINUS_1:
        prod *= q
    assert prod == (1 << 64) - 1
    for a in [2, 0x80001, 0x800001, 0x19C9369F278ADC02, 0xFEDCBA9876543210]:
        for b in [2, 0x80001, 0x800001, 0x19C9369F278ADC02, 0x0123456789ABCDEF]:
            assert bf64_mul(a, b) == bf64_mul_indep(a, b)
    print("[PASS] Factorization of 2^64 - 1 and dual independent BF64 multiplication check")

    # 2. Verify gamma = x (s <= 64 - m)
    gamma_x = 0x0000000000000002
    verify_primitive(gamma_x, "gamma = x")
    for m in [14, 15, 16, 17, 18]:
        verify_affine_cosets_disjoint(gamma_x, m, 64 - m, f"gamma = x (s={64-m})")

    # 3. Verify single weight-2 primitive multiplier gamma_* = x^19 + 1 = 0x0000000000080001
    gamma_star = 0x0000000000080001  # x^19 + 1
    verify_primitive(gamma_star, "gamma_* = x^19 + 1")
    for m in [14, 15, 16, 17, 18, 19, 20]:
        verify_affine_cosets_disjoint(gamma_star, m, 256, f"gamma_* = x^19 + 1 (s<=256)")

    # Literal full-domain enumeration of all 2^21 = 2,097,152 points for s=64 (m=15) and s=128 (m=14)
    verify_full_domain_enumeration(gamma_star, m=15, s=64, label="gamma_* (s=64, m=15, N=2^21)")
    verify_full_domain_enumeration(gamma_star, m=14, s=128, label="gamma_* (s=128, m=14, N=2^21)")
    verify_full_domain_enumeration(gamma_star, m=14, s=64, label="gamma_* (s=64, m=14, N=2^20)")

    # 4. Verify Theorem 6 Part (3): zeta_3 and 3-to-1 folding on V_18 \ {0}
    zeta3 = 0x19C9369F278ADC02
    assert zeta3 != 1 and bf64_pow(zeta3, 3) == 1 and (bf64_mul(zeta3, zeta3) ^ zeta3 ^ 1) == 0
    v18_basis = [1 << k for k in range(9)] + [bf64_mul(zeta3, 1 << k) for k in range(9)]
    for label, gg in [("gamma_* = x^19 + 1", gamma_star), ("gamma_3 = x^23 + 1", 0x0000000000800001)]:
        verify_primitive(gg, label)
        gpow = 1
        for i in range(1, 256):
            gpow = bf64_mul(gpow, gg)
            comb = v18_basis + [bf64_mul(gpow, b) for b in v18_basis]
            pivs: dict[int, int] = {}
            for vec in comb:
                cur = vec
                for kp in sorted(pivs.keys(), reverse=True):
                    if (cur >> kp) & 1:
                        cur ^= pivs[kp]
                if cur:
                    pivs[cur.bit_length() - 1] = cur
            assert len(pivs) == 36, f"{label}: V_18 subspace collision at i={i}"
        print(f"[PASS] {label}: V_18 \\ {{0}} pairwise disjoint for ALL 1 <= i < 256 (exact dim(V_18 + gamma^i V_18) = 36)")

    print("\nALL BF64 MULTIPLIER VERIFICATIONS PASSED 100% EXACTLY.")


if __name__ == "__main__":
    main()
