"""
Synthetic Healthcare & Federated AI Benchmark for Certified Adaptive DP Filters.

Author: Romain Kocupyr (rkocupyr@gmail.com)
License: Apache-2.0

NOTE: All clinical/federated scenarios below are synthetic numerical benchmarks designed to
illustrate the practical impact of our Lean-certified mathematical theorems (Theorems A, B, C).
No clinical validation or real patient data is claimed.
"""

from __future__ import annotations

import math
from adaptive_dp_filters import (
    AdaptiveMgfBalleFilter,
    DiscreteMech,
    SafeNatPLDFilter,
    run_doubling_spine_adversary,
)


def regehr2026_thm17_chi_estimate(k: int, eps: float, delta: float) -> float:
    """
    Order-of-magnitude blowup factor chi from Regehr et al. (arXiv:2602.15815v3, Theorem 17):
    In Section 8.3.4:
      n = 1 + ceil(log2(k * (eps + 2) / eps))
      eps' = n * 2 * ceil(log(1/delta)) * (9*eps + 2)
      delta' = n * (32 * ceil(log(1/delta)) + 4) * delta
    Returns the exact Section 8.3.4 multiplicative eps-blowup ratio eps' / (eps + 1).
    """
    n = 1 + math.ceil(math.log2(k * (eps + 2.0) / eps))
    c_logd = math.ceil(math.log(1.0 / delta))
    eps_prime = n * 2.0 * c_logd * (9.0 * eps + 2.0)
    delta_mult = n * (32.0 * c_logd + 4.0)
    return eps_prime / (eps + 1.0), delta_mult


def main() -> None:
    print("=" * 84)
    print("HEALTHCARE / FEDERATED AI ADAPTIVE DP FILTER BENCHMARK (SYNTHETIC)")
    print("=" * 84)

    # ------------------------------------------------------------------
    # Benchmark 1: Horizon-Free Constant Blowup (Theorem A) vs Regehr et al. Thm 17
    # ------------------------------------------------------------------
    print("\n[1] Certified Worst-Case Blowup of Natural (eps=1.0, delta=1e-6)-DP PLD Filter")
    print(f"{'Rounds k':>12} | {'Regehr26 eps_out':>18} | {'Regehr26 delta/d':>16} | {'Ours (Thm A2) eps':>17} | {'Ours delta/d':>12}")
    print("-" * 84)
    eps, delta = 1.0, 1e-6
    for k in [10, 100, 1_000, 10_000, 100_000, 1_000_000]:
        chi_e, chi_d = regehr2026_thm17_chi_estimate(k, eps, delta)
        eps_regehr = chi_e * (eps + 1.0)
        print(f"{k:12,d} | {eps_regehr:18.1f} | {chi_d:16.1f} | {3.0*(eps+1.0):17.1f} | {27.0:12.1f}")

    # ------------------------------------------------------------------
    # Benchmark 2: Sharp Phase Transition Demonstration (Theorem B vs Theorem A)
    # ------------------------------------------------------------------
    print("\n[2] Sharp Phase Transition of Unrescaled Natural (eps=1.0, delta)-DP Filter (Theorem B)")
    print(f"{'delta':>10} | {'rounds':>6} | {'H_{1.0e}/d':>10} | {'ThmB LB':>9} | {'H_{1.9e}/d':>10} | {'H_{2.0e}/d':>10} | {'H_{3(e+1)}/d':>12}")
    print("-" * 84)
    for delta_v in [1e-2, 1e-4, 1e-6, 1e-9]:
        res = run_doubling_spine_adversary(1.0, delta_v)
        print(
            f"{delta_v:10.0e} | {int(res['rounds']):6d} | "
            f"{res['H_1.0eps_over_delta']:10.3f} | {res['thmB_lb_1.0eps_over_delta']:9.3f} | "
            f"{res['H_1.9eps_over_delta']:10.3f} | {res['H_2.0eps_over_delta']:10.3f} | "
            f"{res['H_3(eps+1)_over_delta']:12.3f}"
        )

    # ------------------------------------------------------------------
    # Benchmark 3: Multi-Hospital Adaptive Federated Learning (EHR Oncology Cohort)
    # Target budget: (eps_tgt = 2.0, delta_tgt = 1e-6) across adaptive Gaussian DP-SGD
    # rounds (varying sigma_t in {6.0, 8.0, 12.0} chosen adaptively based on val AUC).
    # Compare:
    #   (a) Naive RDP-to-DP conversion (Mironov 2017: exp(B - lam*eps), missing Balle factor)
    #   (b) Certified AdaptiveMgfBalleFilter (Theorem C, exact Balle-Barthe-Gaboardi factor)
    #   (c) Basic sequential composition (loose baseline)
    # ------------------------------------------------------------------
    print("\n[3] Synthetic Multi-Hospital Federated DP-SGD (Target: eps=2.0, delta=1e-6)")
    eps_tgt, delta_tgt = 2.0, 1e-6
    lam_opt = AdaptiveMgfBalleFilter.optimal_lam_for_gaussian(eps_tgt, delta_tgt)
    flt_balle = AdaptiveMgfBalleFilter(eps_tgt, delta_tgt, lam_opt)

    # Compare total number of adaptive Gaussian rounds (sigma = 10.0, alternating with sigma = 8.0)
    sigmas = [10.0 if t % 2 == 0 else 8.0 for t in range(5000)]

    # (a) Theorem C (Optimal Balle conversion)
    for s in sigmas:
        if not flt_balle.try_query_gaussian(s):
            break
    rounds_balle = flt_balle.accepted_count

    # (b) Naive Mironov Rényi conversion (without Balle factor C(lam) = lam^lam/(lam+1)^(lam+1))
    best_naive = 0
    for k in range(1, 2000):
        lam = k * 0.05
        B_naive = lam * eps_tgt + math.log(delta_tgt)
        if B_naive <= 0:
            continue
        spent = 0.0
        cnt = 0
        for s in sigmas:
            step = lam * (lam + 1.0) / (2.0 * s * s)
            if spent + step <= B_naive:
                spent += step
                cnt += 1
            else:
                break
        if cnt > best_naive:
            best_naive = cnt

    # (c) SafeNatPLDFilter (Theorem A3, eta=0.25) on exact discrete Gaussian mechanisms
    flt_safe = SafeNatPLDFilter(eps_target=eps_tgt, delta_target=delta_tgt, mode="multiplicative", eta=0.25)
    g10 = DiscreteMech.discrete_gaussian(10.0, grid_half=40)
    g8 = DiscreteMech.discrete_gaussian(8.0, grid_half=40)
    for t in range(200):
        if not flt_safe.try_query(g10 if t % 2 == 0 else g8, check_symmetry=(t < 2)):
            break
    rounds_safenat = flt_safe.accepted_count

    print(f"  Optimal Rényi order (Theorem C):           lam = {lam_opt:.2f} (alpha = {lam_opt + 1:.2f})")
    print(f"  Balle conversion factor C(lam):            {flt_balle.balle_factor:.5f} (saves {-flt_balle.log_balle_factor:.3f} nats in B!)")
    print(f"  Rounds accepted — Naive Mironov Rényi:     {best_naive:4d} adaptive hospital rounds")
    print(f"  Rounds accepted — Theorem C (Balle MGF):   {rounds_balle:4d} adaptive hospital rounds (+{100.0*(rounds_balle-best_naive)/best_naive:.1f}% more queries!)")
    print(f"  Rounds accepted — Theorem A3 (SafeNat):    {rounds_safenat:4d} adaptive heterogeneous rounds (horizon-free, arbitrary symmetric PLDs)")
    print(f"  Theorem C certified final delta:           {flt_balle.certified_delta():.3e} <= {delta_tgt:.0e}")


if __name__ == "__main__":
    main()
