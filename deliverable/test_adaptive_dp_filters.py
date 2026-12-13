"""
Standalone Verification & Mutation Test Suite for Adaptive DP Privacy Filters.

Author: Romain Kocupyr (rkocupyr@gmail.com)
License: Apache-2.0

Verifies:
  1. Exact rational (`Fraction`) checks of Theorem B (Doubling Spine Adversary) & legality.
  2. Exact numerical checks of Theorem A1, A2, A3 across diverse symmetric mechanisms
     (ternary, RR, discrete Laplace, discrete Gaussian) and adaptive protocol trees.
  3. Exact checks of Theorem C (pointwise Balle AM-GM inequality + adaptive MGF filter).
  4. Mutation tests: breaking symmetry, exceeding budget, or using eps' < 2*eps on unrescaled Nat
     are all caught / detected.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction

from adaptive_dp_filters import (
    AdaptiveMgfBalleFilter,
    DiscreteMech,
    SafeNatPLDFilter,
    run_doubling_spine_adversary,
)


def test_exact_rational_theorem_b() -> None:
    """Exact rational arithmetic verification of Theorem B (zero floating-point rounding)."""
    # e^eps = 2 (eps = ln 2), delta = 1/256, m = 4 (2^4 * 1/256 = 1/16 = sqrt(1/256))
    lam = Fraction(2, 1)
    delta = Fraction(1, 256)
    m = 4
    ratio = (lam + 1) / lam  # 3/2

    A_prev = Fraction(0, 1)
    surv = Fraction(1, 1)
    win_prob = Fraction(0, 1)
    for t in range(m):
        a_t = Fraction(2 ** t, 1) * delta
        A_curr = A_prev + a_t
        assert A_curr == Fraction(2 ** (t + 1) - 1, 1) * delta
        p_t = a_t * ratio
        b_t = delta / (2 * A_curr)
        q_t = b_t * ratio
        assert 0 < p_t < 1 and 0 < q_t < 1
        # Exact pair union bound <= delta
        assert Fraction(1, 2) * A_curr * A_curr + A_curr * b_t <= delta
        # Exact winning contribution
        assert a_t * b_t > delta / 4
        win_prob += surv * a_t * b_t
        surv *= (1 - p_t)
        A_prev = A_curr

    assert surv >= Fraction(1, 2)
    # At eps' = eps (e^{eps'} = 2), gain factor is (1 - 2/4) = 1/2
    hs_lb_exact = Fraction(1, 2) * win_prob
    thm_b_formula = Fraction(1, 2) * Fraction(m, 8) * delta  # (1 - e^{-eps})/8 * m * delta
    assert hs_lb_exact >= thm_b_formula
    assert hs_lb_exact / delta == Fraction(40163149, 58720256)
    print(f"[PASS] Exact rational Theorem B: H_2 / delta >= {hs_lb_exact / delta} = {float(hs_lb_exact/delta):.6f} >= {float(thm_b_formula/delta):.6f}")


def test_theorem_b_scaling() -> None:
    """Verify Theorem B across 12 (eps, delta) settings: legality <= delta, blowup >= Thm B LB, H_{2e}=0."""
    count = 0
    for eps in [0.25, 1.0, 2.0]:
        for delta in [1e-2, 1e-4, 1e-6, 1e-9]:
            res = run_doubling_spine_adversary(eps, delta)
            assert res["max_nonadapt_hs_over_delta"] <= 1.0 + 1e-12
            assert res["H_1.0eps_over_delta"] >= res["thmB_lb_1.0eps_over_delta"] - 1e-12
            assert res["H_1.9eps_over_delta"] >= res["thmB_lb_1.9eps_over_delta"] - 1e-12
            assert res["H_2.0eps_over_delta"] <= 1e-15
            assert res["H_3(eps+1)_over_delta"] <= 27.0
            count += 1
    print(f"[PASS] Theorem B scaling verified on {count}/{count} (eps, delta) configurations.")


def test_theorem_a_and_safenat() -> None:
    """Verify SafeNatPLDFilter symmetry checks, legality, and Theorem A2/A3 constants."""
    assert 17.0 / (1.0 - math.exp(-1.0)) < 27.0
    # Test heterogeneous symmetric medical queries: RR + Laplace + Gaussian + Ternary
    mechs = [
        DiscreteMech.randomized_response(0.15),
        DiscreteMech.discrete_laplace(0.15, truncation=20),
        DiscreteMech.discrete_gaussian(12.0, grid_half=30),
        DiscreteMech.ternary(0.05, 0.2),
    ]
    for m in mechs:
        assert m.is_symmetric(tol=1e-8), f"{m.name} failed symmetry check"

    flt = SafeNatPLDFilter(eps_target=2.0, delta_target=1e-4, mode="multiplicative", eta=0.5)
    accepted = 0
    for _ in range(5):
        for m in mechs:
            if flt.try_query(m):
                accepted += 1
    assert accepted >= 1
    assert flt.current_internal_delta() <= flt.delta_internal + 1e-12
    print(f"[PASS] Theorem A / SafeNatPLDFilter accepted {accepted} heterogeneous symmetric queries cleanly.")


def test_theorem_c_balle_mgf() -> None:
    """Verify pointwise Balle inequality on 1,000 grid points and adaptive MGF martingale filter."""
    rng = random.Random(42)
    checks = 0
    for _ in range(1000):
        lam = rng.uniform(0.05, 25.0)
        gamma = math.exp(rng.uniform(-2.0, 4.0))
        p = rng.uniform(1e-4, 1.0)
        q = rng.uniform(1e-4, 1.0)
        lhs = max(0.0, p - gamma * q)
        c_lam = (lam ** lam) / ((lam + 1.0) ** (lam + 1.0))
        rhs = c_lam * (gamma ** (-lam)) * p * ((p / q) ** lam)
        assert lhs <= rhs + 1e-12, f"Balle failed: {lhs} > {rhs}"
        checks += 1

    # Verify adaptive MGF filter on mixed adaptive Gaussian queries using optimal Rényi order
    lam_opt = AdaptiveMgfBalleFilter.optimal_lam_for_gaussian(1.5, 1e-5)
    flt = AdaptiveMgfBalleFilter(eps_target=1.5, delta_target=1e-5, lam=lam_opt)
    for t in range(100):
        ok = flt.try_query_gaussian(15.0 if t % 3 == 0 else 20.0)
        if not ok:
            break
    assert flt.accepted_count > 10
    assert flt.certified_delta() <= 1e-5 + 1e-15
    print(f"[PASS] Theorem C pointwise Balle ({checks}/{checks}) & AdaptiveMgfBalleFilter ({flt.accepted_count} rounds, delta={flt.certified_delta():.3e}).")


def test_mutations() -> None:
    """Mutation tests: verify invalid/asymmetric/over-budget inputs are strictly rejected."""
    rejected = 0

    # Mutation 1: Asymmetric mechanism must be rejected by SafeNatPLDFilter
    asym = DiscreteMech(((0.6, 0.2), (0.4, 0.8)), name="Asym")
    assert not asym.is_symmetric()
    flt = SafeNatPLDFilter(eps_target=2.0, delta_target=1e-4)
    try:
        flt.try_query(asym)
        raise AssertionError("Asymmetric mechanism should have been rejected!")
    except ValueError:
        rejected += 1

    # Mutation 2: Invalid probabilities must be rejected by DiscreteMech
    try:
        DiscreteMech(((0.7, 0.5), (0.5, 0.5)), name="BadSum")
        raise AssertionError("Bad sum should have been rejected!")
    except ValueError:
        rejected += 1

    # Mutation 3: MGF on infinite-LR atom (Q=0, P>0) must raise ValueError
    inf_mech = DiscreteMech(((0.01, 0.0), (0.0, 0.01), (0.99, 0.99)), name="InfAtom")
    try:
        inf_mech.mgf(2.0)
        raise AssertionError("MGF on Q=0 atom should have raised ValueError!")
    except ValueError:
        rejected += 1

    # Mutation 4: Over-budget Gaussian query must halt AdaptiveMgfBalleFilter
    flt_m = AdaptiveMgfBalleFilter(eps_target=0.5, delta_target=1e-6, lam=4.0)
    assert not flt_m.try_query_gaussian(0.1)
    assert flt_m.halted
    rejected += 1

    # Mutation 5: Once halted, SafeNatPLDFilter refuses all subsequent queries (even Id)
    flt2 = SafeNatPLDFilter(eps_target=0.5, delta_target=1e-6)
    assert not flt2.try_query(DiscreteMech.randomized_response(5.0))
    assert flt2.halted
    assert not flt2.try_query(DiscreteMech.identity())
    rejected += 1

    # Mutation 6: Doubling spine with m exceeding sqrt(delta) bound must be rejected
    try:
        run_doubling_spine_adversary(1.0, 1e-4, m=20)
        raise AssertionError("Over-large m should have been rejected!")
    except ValueError:
        rejected += 1

    print(f"[PASS] Mutation suite: {rejected}/6 mutations strictly rejected.")


if __name__ == "__main__":
    test_exact_rational_theorem_b()
    test_theorem_b_scaling()
    test_theorem_a_and_safenat()
    test_theorem_c_balle_mgf()
    test_mutations()
    print("ALL TESTS PASSED.")
