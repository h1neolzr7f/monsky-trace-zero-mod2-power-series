#!/usr/bin/env python3
"""Stage 1: Independent Mod-2 Power Series & Algebraic Verification of mo-138495 Disproof.

Pure Python 3 standard library only (zero code shared with Lean 4). Independently verifies:
  1. Static Lean 4 hygiene of lean/mo-138495.lean and lean/OMAStatements/S_mo_138495.lean
     (SHA-256 digests, exact line/byte/declaration counts, zero forbidden tokens).
  2. Exact truncated power-series arithmetic over F_2[[x]] / (x^D) (D = 4000) via bitmasks:
     - Quartic modular identity F^4 + G_3 * F + G_3^4 = 0 (mod x^D),
     - Mod-3 support split F = F_1 + G_9 with supp(G_3), supp(G_9) subset 0 (mod 3)
       and supp(F_1) subset 1 (mod 3),
     - Cube-root identity F_1^3 = G_3 (mod x^D).
  3. Exhaustive verification of the fixed-point-free Eisenstein involution tau on oddPairs(r)
     for every r in [0, 4000], tracking chamber transitions and verifying |T| == 0 (mod 2).
  4. Exhaustive irreducibility check of X^4 + X + 1 in F_2[X], plus exact 4x4 left-multiplication
     matrices and traces of {1, F, F^2, F^3} in L_3 / K_3 over F_2[T].
  5. Explicit counterexample witness g = G_3 * F^2 = G_3 * G_9^2 + G_3 * F_1^2:
     - All nonzero exponents of g are odd (and 5 mod 8),
     - Disjoint mod-3 supports: G_3 * G_9^2 on 0 (mod 3) (square) and G_3 * F_1^2 on 2 (mod 3) (nonsquare),
     - Exact F_2 Gaussian elimination confirming no rational relation in L_3 = F_2(G_3, F)
       of G_3-degree <= 12 exists for either F_1 or G_3 * G_9^2 (corroborating the norm proof).
"""
from datetime import datetime, timezone
import hashlib
import json
import math
import os
import re
import sys
import time


# ---------- Layer 1: Static Lean 4 Hygiene ----------

def strip_lean_comments(src: str) -> str:
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def audit_lean_hygiene(proof_path: str, stmt_path: str) -> dict:
    raw_proof = open(proof_path, "rb").read()
    raw_stmt = open(stmt_path, "rb").read()
    proof_txt = raw_proof.decode("utf-8")
    stmt_txt = raw_stmt.decode("utf-8")
    stripped = strip_lean_comments(proof_txt)

    forbidden_patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "axiom": r"\baxiom\b",
        "native_decide": r"\bnative_decide\b",
        "unsafe": r"\bunsafe\b",
        "extern": r"@\[extern\b",
        "implemented_by": r"\bimplemented_by\b",
        "partial": r"\bpartial\s+def\b",
    }
    forbidden_hits = {
        k: len(re.findall(pat, stripped)) for k, pat in forbidden_patterns.items()
    }
    assert all(v == 0 for v in forbidden_hits.values()), f"Forbidden token found: {forbidden_hits}"

    theorem_lemma_count = len(re.findall(
        r"^\s*(?:private\s+|@\[[^\]]+\]\s*)*(?:theorem|lemma)\s+",
        proof_txt,
        flags=re.M,
    ))
    def_count = len(re.findall(
        r"^\s*(?:private\s+|@\[[^\]]+\]\s*|noncomputable\s+)*(?:def|abbrev|structure)\s+",
        proof_txt,
        flags=re.M,
    ))
    instance_count = len(re.findall(
        r"^\s*(?:private\s+|noncomputable\s+|local\s+)*instance\b",
        proof_txt,
        flags=re.M,
    ))

    has_disproof_sig = "theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138495.main)" in proof_txt
    assert has_disproof_sig, "Missing OMA.disproof signature"

    return {
        "proof_sha256": hashlib.sha256(raw_proof).hexdigest(),
        "statement_sha256": hashlib.sha256(raw_stmt).hexdigest(),
        "lines": len(proof_txt.splitlines()),
        "bytes": len(raw_proof),
        "statement_lines": len(stmt_txt.splitlines()),
        "statement_bytes": len(raw_stmt),
        "theorem_and_lemma_count": theorem_lemma_count,
        "definition_and_structure_count": def_count,
        "instance_count": instance_count,
        "forbidden_token_hits": forbidden_hits,
        "has_exact_disproof_signature": has_disproof_sig,
    }


# ---------- Layer 2: Exact Bitmask Arithmetic in F_2[[x]] / (x^D) ----------

def ps_mask(deg: int) -> int:
    return (1 << deg) - 1


def ps_mul(a: int, b: int, deg: int) -> int:
    mask = ps_mask(deg)
    a &= mask
    b &= mask
    res = 0
    while b:
        lsb = b & -b
        shift = lsb.bit_length() - 1
        res ^= (a << shift) & mask
        b ^= lsb
    return res


def ps_sq(a: int, deg: int) -> int:
    # In char 2, (sum a_n x^n)^2 = sum a_n x^{2n}
    res = 0
    x = a & ps_mask(deg)
    while x:
        lsb = x & -x
        n = lsb.bit_length() - 1
        if 2 * n < deg:
            res |= 1 << (2 * n)
        x ^= lsb
    return res


def ps_pow4(a: int, deg: int) -> int:
    return ps_sq(ps_sq(a, deg), deg)


def ps_exponents(a: int, limit: int = 12) -> list[int]:
    out = []
    x = a
    while x and len(out) < limit:
        lsb = x & -x
        out.append(lsb.bit_length() - 1)
        x ^= lsb
    return out


def ps_all_exponents(a: int) -> list[int]:
    out = []
    x = a
    while x:
        lsb = x & -x
        out.append(lsb.bit_length() - 1)
        x ^= lsb
    return out


def build_series(deg: int) -> dict[str, int]:
    F = 0
    k = 1
    while k * k < deg:
        F |= 1 << (k * k)
        k += 2

    G3 = 0
    m = 1
    while 3 * m * m < deg:
        G3 |= 1 << (3 * m * m)
        m += 2

    G9 = 0
    m = 1
    while 9 * m * m < deg:
        G9 |= 1 << (9 * m * m)
        m += 2

    F1 = F ^ G9
    return {"F": F, "G3": G3, "G9": G9, "F1": F1}


def verify_power_series(deg: int = 4000) -> dict:
    s = build_series(deg)
    F, G3, G9, F1 = s["F"], s["G3"], s["G9"], s["F1"]

    # 1. Verify F^4 + G_3 * F + G_3^4 == 0 (mod x^deg)
    F4 = ps_pow4(F, deg)
    G3_F = ps_mul(G3, F, deg)
    G3_4 = ps_pow4(G3, deg)
    rel = F4 ^ G3_F ^ G3_4
    assert rel == 0, f"Quartic relation failed at lowest bit {(rel & -rel).bit_length() - 1}"

    # Verify ps_sq agrees with direct ps_mul(F, F)
    assert ps_sq(F, deg) == ps_mul(F, F, deg)

    # 2. Verify mod-3 supports
    g3_exps = ps_all_exponents(G3)
    g9_exps = ps_all_exponents(G9)
    f1_exps = ps_all_exponents(F1)
    assert all(n % 3 == 0 for n in g3_exps)
    assert all(n % 3 == 0 for n in g9_exps)
    assert all(n % 3 == 1 for n in f1_exps)

    # 3. Verify cube-root identity F1^3 == G3 (mod x^deg)
    F1_sq = ps_sq(F1, deg)
    F1_cube = ps_mul(F1_sq, F1, deg)
    assert F1_cube == G3, "Cube-root identity F1^3 = G3 failed!"

    # 4. Verify witness g = G_3 * F^2 and its mod-3 split
    F_sq = ps_sq(F, deg)
    G9_sq = ps_sq(G9, deg)
    g = ps_mul(G3, F_sq, deg)
    g_part0 = ps_mul(G3, G9_sq, deg)
    g_part2 = ps_mul(G3, F1_sq, deg)
    assert (g_part0 ^ g_part2) == g, "Split G3*F^2 = G3*G9^2 + G3*F1^2 failed!"

    g_exps = ps_all_exponents(g)
    g0_exps = ps_all_exponents(g_part0)
    g2_exps = ps_all_exponents(g_part2)

    assert len(g_exps) > 0 and all(n % 2 == 1 for n in g_exps), "g has even exponent!"
    assert all(n % 8 == 5 for n in g_exps), "g exponent not 5 mod 8!"
    assert len(g0_exps) > 0 and all(n % 3 == 0 for n in g0_exps), "G3*G9^2 not supported on 0 mod 3!"
    assert len(g2_exps) > 0 and all(n % 3 == 2 for n in g2_exps), "G3*F1^2 not supported on 2 mod 3!"
    assert g0_exps[0] == 21 and g2_exps[0] == 5

    return {
        "truncation_degree": deg,
        "quartic_relation_F4_G3F_G34_zero": True,
        "cube_root_identity_F1_cube_eq_G3": True,
        "support_G3_mod3_zero": True,
        "support_G9_mod3_zero": True,
        "support_F1_mod3_one": True,
        "witness_g_nonzero_terms_below_D": len(g_exps),
        "witness_g_all_exponents_odd": True,
        "witness_g_all_exponents_5_mod_8": True,
        "witness_part0_nonzero_terms_below_D": len(g0_exps),
        "witness_part2_nonzero_terms_below_D": len(g2_exps),
        "witness_part0_all_0_mod_3": True,
        "witness_part2_all_2_mod_3": True,
        "leading_exponents": {
            "F": ps_exponents(F, 8),
            "G3": ps_exponents(G3, 8),
            "G9": ps_exponents(G9, 6),
            "F1": ps_exponents(F1, 8),
            "G3_F_sq": ps_exponents(g, 8),
            "G3_G9_sq": ps_exponents(g_part0, 8),
            "G3_F1_sq": ps_exponents(g_part2, 8),
        },
        "_series": s,
        "_g_part0": g_part0,
    }


# ---------- Layer 3: Exhaustive Eisenstein Involution tau Verification ----------

def tau_map(p: tuple[int, int]) -> tuple[int, int]:
    k, m = p
    if k % 4 == m % 4:
        return (abs(k - 3 * m) // 2, (k + m) // 2)
    return ((k + 3 * m) // 2, abs(k - m) // 2)


def chamber_of(p: tuple[int, int]) -> str:
    k, m = p
    if k % 4 == m % 4:
        return "1a" if 3 * m <= k else "1b"
    return "2b" if m <= k else "2a"


def verify_eisenstein_involution(max_r: int = 4000) -> dict:
    # Build oddPairs(r) for all 0 <= r <= max_r
    buckets: dict[int, list[tuple[int, int]]] = {}
    max_k = int(math.isqrt(max_r)) + 1
    max_m = int(math.isqrt(max_r // 3)) + 1
    for k in range(1, max_k + 1, 2):
        k2 = k * k
        for m in range(1, max_m + 1, 2):
            r = k2 + 3 * m * m
            if r <= max_r:
                buckets.setdefault(r, []).append((k, m))

    total_odd_pairs = 0
    total_A = 0
    total_B = 0
    total_T = 0
    transitions: dict[str, int] = {}

    for r in range(max_r + 1):
        pairs = set(buckets.get(r, []))
        total_odd_pairs += len(pairs)
        A = {p for p in pairs if p[0] == p[1]}
        B = {p for p in pairs if p[0] == 3 * p[1]}
        T = {p for p in pairs if p[0] != p[1] and p[0] != 3 * p[1]}
        assert A.isdisjoint(B)
        assert len(A) + len(B) + len(T) == len(pairs)
        total_A += len(A)
        total_B += len(B)
        total_T += len(T)

        # Check A and B match 4*k^2 and 12*m^2
        is_4k2 = (r % 4 == 0) and (math.isqrt(r // 4) ** 2 == r // 4) and (math.isqrt(r // 4) % 2 == 1)
        is_12m2 = (r % 12 == 0) and (math.isqrt(r // 12) ** 2 == r // 12) and (math.isqrt(r // 12) % 2 == 1)
        assert len(A) == (1 if is_4k2 else 0)
        assert len(B) == (1 if is_12m2 else 0)

        # Check tau is a fixed-point-free involution on T
        assert len(T) % 2 == 0
        for p in T:
            q = tau_map(p)
            assert q in T, f"tau({p}) = {q} not in T for r={r}"
            assert q != p, f"Fixed point tau({p}) = {p}"
            assert tau_map(q) == p, f"tau(tau({p})) != {p}"
            edge = f"{chamber_of(p)}->{chamber_of(q)}"
            transitions[edge] = transitions.get(edge, 0) + 1

    return {
        "max_r_checked": max_r,
        "total_odd_pairs_checked": total_odd_pairs,
        "diagonal_A_count_k_eq_m": total_A,
        "diagonal_B_count_k_eq_3m": total_B,
        "interior_T_count_paired_by_tau": total_T,
        "tau_fixed_point_free_involution_all_r": True,
        "chamber_transitions": dict(sorted(transitions.items())),
    }


# ---------- Layer 4: Irreducibility of X^4 + X + 1 & Power-Basis Traces ----------

def poly_f2_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def verify_irreducibility_and_traces() -> dict:
    # Target polynomial p(X) = X^4 + X + 1 = 0b10011 = 19
    p = (1 << 4) | (1 << 1) | 1
    # Check roots in F_2
    eval0 = 1
    eval1 = (1 ^ 1 ^ 1)
    assert eval0 == 1 and eval1 == 1

    # Check all products of monic deg 1 * monic deg 3 and monic deg 2 * monic deg 2
    deg1_polys = [(1 << 1) | c0 for c0 in range(2)]
    deg2_polys = [(1 << 2) | (c1 << 1) | c0 for c1 in range(2) for c0 in range(2)]
    deg3_polys = [(1 << 3) | (c2 << 2) | (c1 << 1) | c0 for c2 in range(2) for c1 in range(2) for c0 in range(2)]

    factorizations_tested = 0
    for a in deg1_polys:
        for b in deg3_polys:
            factorizations_tested += 1
            assert poly_f2_mul(a, b) != p
    for a in deg2_polys:
        for b in deg2_polys:
            factorizations_tested += 1
            assert poly_f2_mul(a, b) != p
    # Specifically check (X^2 + X + 1)^2 == X^4 + X^2 + 1
    q2 = (1 << 2) | (1 << 1) | 1
    assert poly_f2_mul(q2, q2) == ((1 << 4) | (1 << 2) | 1)

    # Power basis {1, F, F^2, F^3} over K_3 = F_2(T), where F^4 = T*F + T^4.
    # Represent elements of F_2[T] as int bitmasks (bit d = coeff of T^d).
    T = 1 << 1
    T4 = 1 << 4

    def reduce_ext(coeffs: list[int]) -> list[int]:
        # coeffs[k] is coeff of F^k in F_2[T]
        c = list(coeffs)
        while len(c) > 4:
            top = c.pop()
            if top:
                deg_top = len(c)  # was power deg_top >= 4
                shift = deg_top - 4
                c[shift + 1] ^= poly_f2_mul(top, T)
                c[shift + 0] ^= poly_f2_mul(top, T4)
        while len(c) < 4:
            c.append(0)
        return c

    def left_mul_matrix(elem_coeffs: list[int]) -> list[list[int]]:
        # Column j is elem * F^j reduced to basis {1, F, F^2, F^3}
        cols = []
        for j in range(4):
            prod = [0] * (len(elem_coeffs) + j)
            for i, ci in enumerate(elem_coeffs):
                prod[i + j] ^= ci
            cols.append(reduce_ext(prod))
        return [[cols[j][i] for j in range(4)] for i in range(4)]

    def poly_str(mask: int) -> str:
        if mask == 0:
            return "0"
        terms = []
        for d in range(mask.bit_length() - 1, -1, -1):
            if (mask >> d) & 1:
                if d == 0:
                    terms.append("1")
                elif d == 1:
                    terms.append("G3")
                else:
                    terms.append(f"G3^{d}")
        return " + ".join(terms)

    traces = {}
    diags = {}
    for k, name in [(0, "1"), (1, "F"), (2, "F^2"), (3, "F^3")]:
        vec = [0, 0, 0, 0]
        vec[k] = 1
        mat = left_mul_matrix(vec)
        diag = [mat[i][i] for i in range(4)]
        tr = 0
        for d_val in diag:
            tr ^= d_val
        traces[name] = poly_str(tr)
        diags[name] = [poly_str(d_val) for d_val in diag]

    assert traces == {"1": "0", "F": "0", "F^2": "0", "F^3": "G3"}
    assert diags["F^2"] == ["0", "0", "0", "0"]

    return {
        "X4_plus_X_plus_1_irreducible_over_F2": True,
        "factorizations_tested_over_F2": factorizations_tested,
        "power_basis_traces": traces,
        "F_sq_left_mul_diagonal": diags["F^2"],
        "trace_G3_F_sq_is_zero": True,
    }


# ---------- Layer 5: Exact F_2 Linear-Algebra Non-Membership Certificate ----------

def f2_bitmask_rank(col_masks: list[int]) -> int:
    # Compute rank over F_2 of a set of column bitmasks (each int is a vector in F_2^D)
    basis: dict[int, int] = {}
    for v in col_masks:
        x = v
        while x:
            piv = x.bit_length() - 1
            if piv in basis:
                x ^= basis[piv]
            else:
                basis[piv] = x
                break
    return len(basis)


def verify_non_membership_in_L3(series: dict[str, int], g_part0: int, deg: int = 4000, max_g3_deg: int = 12) -> dict:
    # Test whether h in {F1, G3*G9^2} can equal (c0(G3) + c1(G3)*F + c2(G3)*F^2 + c3(G3)*F^3) / d(G3)
    # with deg(c_i), deg(d) <= max_g3_deg.
    # Equivalent to nontrivial F_2-linear dependence among:
    #   {G3^j * F^i : 0 <= i <= 3, 0 <= j <= max_g3_deg} union {G3^j * h : 0 <= j <= max_g3_deg}
    # Total columns = 5 * (max_g3_deg + 1). Full rank => no rational representation of degree <= max_g3_deg!
    F = series["F"]
    G3 = series["G3"]
    F1 = series["F1"]

    G3_pows = [1]
    for _ in range(max_g3_deg):
        G3_pows.append(ps_mul(G3_pows[-1], G3, deg))

    F_pows = [1, F, ps_sq(F, deg), ps_mul(ps_sq(F, deg), F, deg)]

    base_cols = []
    for i in range(4):
        for j in range(max_g3_deg + 1):
            base_cols.append(ps_mul(G3_pows[j], F_pows[i], deg))

    base_rank = f2_bitmask_rank(base_cols)
    expected_base = 4 * (max_g3_deg + 1)
    assert base_rank == expected_base, f"Base columns not independent: {base_rank} < {expected_base}"

    f1_cols = base_cols + [ps_mul(G3_pows[j], F1, deg) for j in range(max_g3_deg + 1)]
    f1_rank = f2_bitmask_rank(f1_cols)
    expected_total = 5 * (max_g3_deg + 1)
    assert f1_rank == expected_total, f"Unexpected dependence for F1: rank {f1_rank} < {expected_total}"

    g0_cols = base_cols + [ps_mul(G3_pows[j], g_part0, deg) for j in range(max_g3_deg + 1)]
    g0_rank = f2_bitmask_rank(g0_cols)
    assert g0_rank == expected_total, f"Unexpected dependence for G3*G9^2: rank {g0_rank} < {expected_total}"

    return {
        "max_G3_polynomial_degree_tested": max_g3_deg,
        "truncation_degree": deg,
        "base_columns_count": expected_base,
        "base_columns_F2_rank": base_rank,
        "F1_augmented_columns_count": expected_total,
        "F1_augmented_F2_rank": f1_rank,
        "F1_nullspace_dim": expected_total - f1_rank,
        "G3_G9_sq_augmented_columns_count": expected_total,
        "G3_G9_sq_augmented_F2_rank": g0_rank,
        "G3_G9_sq_nullspace_dim": expected_total - g0_rank,
        "certifies_no_L3_relation_up_to_degree": max_g3_deg,
    }


def main():
    t0 = time.perf_counter()
    proof_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-138495.lean"
    stmt_path = sys.argv[2] if len(sys.argv) > 2 else "lean/OMAStatements/S_mo_138495.lean"
    out_path = sys.argv[3] if len(sys.argv) > 3 else "reports/verification_report.json"

    hygiene = audit_lean_hygiene(proof_path, stmt_path)
    t1 = time.perf_counter()
    ps_res = verify_power_series(deg=4000)
    series = ps_res.pop("_series")
    g_part0 = ps_res.pop("_g_part0")
    t2 = time.perf_counter()
    tau_res = verify_eisenstein_involution(max_r=4000)
    t3 = time.perf_counter()
    alg_res = verify_irreducibility_and_traces()
    t4 = time.perf_counter()
    nonmem_res = verify_non_membership_in_L3(series, g_part0, deg=4000, max_g3_deg=12)
    t5 = time.perf_counter()

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-138495",
        "polarity": "disproof",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "power_series_verification": ps_res,
        "eisenstein_involution_verification": tau_res,
        "irreducibility_and_trace_verification": alg_res,
        "non_membership_linear_algebra_certificate": nonmem_res,
        "timings_sec": {
            "hygiene": round(t1 - t0, 4),
            "power_series_mod_x4000": round(t2 - t1, 4),
            "eisenstein_involution": round(t3 - t2, 4),
            "irreducibility_and_traces": round(t4 - t3, 4),
            "non_membership_f2_linalg": round(t5 - t4, 4),
            "total": round(t5 - t0, 4),
        },
        "all_checks_passed": True,
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
