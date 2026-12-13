"""
Certified Adaptive Differential Privacy Filters for Healthcare & Federated AI.

Author: Romain Kocupyr (rkocupyr@gmail.com)
License: Apache-2.0

Implements:
  1. `DiscreteMech`: exact finite-support binary-hypothesis mechanism (P, Q),
     hockey-stick divergence H_gamma(P || Q), symmetry check, non-adaptive convolution,
     and exact Rényi/MGF computation.
  2. `SafeNatPLDFilter` (Theorems A1/A2/A3): horizon-free constant-rescaled natural
     (eps, delta)-DP PLD filter guaranteeing exact (eps_tgt, delta_tgt)-DP for arbitrarily
     many adaptive symmetric queries (eliminating both log(k) and log(1/delta) blowup).
  3. `AdaptiveMgfBalleFilter` (Theorem C): exact zero-blowup adaptive MGF/Rényi filter
     using the certified optimal Balle-Barthe-Gaboardi conversion.
  4. `DoublingSpineAdversary` (Theorem B): explicit symmetric ternary adversary proving
     unavoidable Omega(delta * min(ln k, ln(1/delta))) blowup of the unrescaled natural
     filter for every eps' < 2*eps.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Sequence, Tuple


@dataclass(frozen=True)
class DiscreteMech:
    """Finite-support binary-hypothesis mechanism represented by probability pairs (p_i, q_i)."""
    outcomes: Tuple[Tuple[float, float], ...]
    name: str = "mech"

    def __post_init__(self) -> None:
        sp = sum(p for p, _ in self.outcomes)
        sq = sum(q for _, q in self.outcomes)
        if abs(sp - 1.0) > 1e-9 or abs(sq - 1.0) > 1e-9:
            raise ValueError(f"Probabilities must sum to 1 (got P={sp}, Q={sq})")
        if any(p < -1e-12 or q < -1e-12 for p, q in self.outcomes):
            raise ValueError("Probabilities must be nonnegative")

    def hockey_stick(self, gamma: float) -> float:
        """Exact H_gamma(P || Q) = sum_i max(0, P_i - gamma * Q_i)."""
        return sum(max(0.0, p - gamma * q) for p, q in self.outcomes)

    def swap(self) -> "DiscreteMech":
        return DiscreteMech(tuple((q, p) for p, q in self.outcomes), name=f"{self.name}_swap")

    def is_symmetric(self, tol: float = 1e-9) -> bool:
        """Checks PLD symmetry H_gamma(P||Q) == H_gamma(Q||P) across all critical breakpoints."""
        ratios = set()
        for p, q in self.outcomes:
            if p > 0 and q > 0:
                ratios.add(p / q)
                ratios.add(q / p)
        ratios.update([0.5, 1.0, 2.0, 10.0, 1e6])
        sw = self.swap()
        for g in ratios:
            if abs(self.hockey_stick(g) - sw.hockey_stick(g)) > tol:
                return False
        return True

    def mgf(self, lam: float) -> float:
        """Exact E_P[(P/Q)^lam]. Raises ValueError if P is not absolutely continuous w.r.t. Q."""
        tot = 0.0
        for p, q in self.outcomes:
            if p > 0.0:
                if q <= 0.0:
                    raise ValueError("MGF undefined when P(i) > 0 and Q(i) = 0")
                tot += p * ((p / q) ** lam)
        return tot

    def convolve(self, other: "DiscreteMech", round_digits: int = 10) -> "DiscreteMech":
        """Exact non-adaptive product M1 (x) M2, merging outcomes with identical log-LR."""
        buckets: Dict[object, List[float]] = {}
        for p1, q1 in self.outcomes:
            if p1 == 0.0 and q1 == 0.0:
                continue
            for p2, q2 in other.outcomes:
                p, q = p1 * p2, q1 * q2
                if p == 0.0 and q == 0.0:
                    continue
                if q == 0.0:
                    key: object = "inf"
                elif p == 0.0:
                    key = "-inf"
                else:
                    key = round(math.log(p / q), round_digits)
                cur = buckets.get(key)
                if cur is None:
                    buckets[key] = [p, q]
                else:
                    cur[0] += p
                    cur[1] += q
        return DiscreteMech(tuple((pq[0], pq[1]) for pq in buckets.values()),
                            name=f"({self.name}*{other.name})")

    @staticmethod
    def identity() -> "DiscreteMech":
        return DiscreteMech(((1.0, 1.0),), name="Id")

    @staticmethod
    def ternary(p: float, eps: float) -> "DiscreteMech":
        """Symmetric 3-outcome mechanism T(p, eps) = p * RR(eps) + (1 - p) * Id."""
        if not (0.0 <= p <= 1.0):
            raise ValueError(f"p must lie in [0, 1], got {p}")
        if eps < 0.0:
            raise ValueError(f"eps must be >= 0, got {eps}")
        e = math.exp(eps)
        ph = p * e / (e + 1.0)
        pl = p / (e + 1.0)
        return DiscreteMech(((ph, pl), (pl, ph), (1.0 - p, 1.0 - p)), name=f"T({p:.4g},{eps:.4g})")

    @staticmethod
    def randomized_response(eps: float) -> "DiscreteMech":
        """Pure eps-DP randomized response RR(eps)."""
        return DiscreteMech.ternary(1.0, eps)

    @staticmethod
    def discrete_laplace(eps: float, truncation: int = 40) -> "DiscreteMech":
        """Symmetric discrete Laplace mechanism with privacy parameter eps (exact pure eps-DP)."""
        if eps <= 0:
            raise ValueError("eps must be > 0")
        # P(k) = ((e^eps - 1)/(e^eps + 1)) * e^{-eps |k|}, Q(k) = P(k - 1).
        # Truncated symmetrically on [-T, T] with exact renormalization so P and Q remain symmetric.
        # On [-T, T], pair outcomes so (P, Q) is strictly symmetric by taking a discrete symmetric PLD.
        # Even cleaner: exact 2-point dominating pair of Laplace(1/eps) is RR(eps) in worst case,
        # or geometric tail mixture of RR(eps): Laplace sensitivity-1 has exact PLD = RR(eps) on |x|>=1
        # plus continuous interior on [-eps, eps]. We build an exact symmetric grid approximation!
        K = truncation
        # For Laplace(0, 1/eps) vs Laplace(1, 1/eps):
        # z = +eps w.p. 1/2 (on x <= 0), z = -eps w.p. e^{-eps}/2 (on x >= 1),
        # and on x in (0, 1), P(x) = (eps/2)e^{-eps x}, Q(x) = (eps/2)e^{-eps(1-x)}, so z(x) = eps*(1 - 2x) in (-eps, eps)!
        outcomes: List[Tuple[float, float]] = []
        # Tail atoms: x <= 0 has P = 1/2, Q = e^{-eps}/2; x >= 1 has P = e^{-eps}/2, Q = 1/2
        p_tail = 0.5
        q_tail = 0.5 * math.exp(-eps)
        outcomes.append((p_tail, q_tail))
        outcomes.append((q_tail, p_tail))
        # Midpoint discretization of x in [0, 1] into K symmetric subintervals:
        # Subinterval j and K-1-j are mirror images (P_j = Q_{K-1-j}), preserving exact symmetry!
        dx = 1.0 / K
        for j in range(K):
            a, b = j * dx, (j + 1) * dx
            pj = 0.5 * (math.exp(-eps * a) - math.exp(-eps * b))
            qj = 0.5 * (math.exp(-eps * (1.0 - b)) - math.exp(-eps * (1.0 - a)))
            outcomes.append((pj, qj))
        return DiscreteMech(tuple(outcomes), name=f"Lap({eps:.4g})")

    @staticmethod
    def discrete_gaussian(sigma: float, grid_half: int = 80, max_z: float = 8.0) -> "DiscreteMech":
        """Symmetric discretized dominating pair for Gaussian mechanism N(0, sigma^2) vs N(1, sigma^2)."""
        if sigma <= 0:
            raise ValueError("sigma must be > 0")
        # Exact symmetric discretization on [-max_z * sigma + 0.5, +max_z * sigma + 0.5]
        # Mirror symmetry around x = 0.5 guarantees P(x_j) = Q(x_{-j}) identically!
        def cdf(x: float) -> float:
            return 0.5 * (1.0 + math.erf(x / (sigma * math.sqrt(2.0))))

        edges = [0.5 + (k / grid_half) * max_z * sigma for k in range(-grid_half, grid_half + 1)]
        outcomes: List[Tuple[float, float]] = []
        # Left tail (-inf, edges[0]) and right tail (edges[-1], +inf)
        p_left = cdf(edges[0])
        q_left = cdf(edges[0] - 1.0)
        p_right = 1.0 - cdf(edges[-1])
        q_right = 1.0 - cdf(edges[-1] - 1.0)
        # Note: by symmetry of Gaussian around 0.5, p_left == q_right and q_left == p_right!
        outcomes.append((p_left, q_left))
        outcomes.append((p_right, q_right))
        for a, b in zip(edges[:-1], edges[1:]):
            p_bin = cdf(b) - cdf(a)
            q_bin = cdf(b - 1.0) - cdf(a - 1.0)
            outcomes.append((p_bin, q_bin))
        return DiscreteMech(tuple(outcomes), name=f"Gauss(s={sigma:.4g})")


class SafeNatPLDFilter:
    """
    Horizon-Free Certified Safe Natural (eps, delta)-DP PLD Privacy Filter (Theorems A1/A2/A3).

    Guarantees EXACT (eps_target, delta_target)-DP across an UNBOUNDED / UNKNOWN number of
    adaptive symmetric queries (no log(k) or log(1/delta) blowup!).

    Two certified modes:
      - `mode="multiplicative"` (Theorem A3, valid for ALL eps_target > 0):
            eps_0 = eps_target / (3 * (1 + eta))
            delta_0 = ((1 - exp(-eta * eps_0)) / 17) * delta_target
      - `mode="additive"` (Theorem A2, valid when eps_target > 3):
            eps_0 = eps_target / 3 - 1
            delta_0 = delta_target / 27
    """

    def __init__(
        self,
        eps_target: float,
        delta_target: float,
        mode: str = "multiplicative",
        eta: float = 0.25,
    ) -> None:
        if eps_target <= 0 or not (0.0 < delta_target < 1.0):
            raise ValueError("Require eps_target > 0 and 0 < delta_target < 1")
        self.eps_target = eps_target
        self.delta_target = delta_target
        self.mode = mode
        if mode == "multiplicative":
            if eta <= 0:
                raise ValueError("Require eta > 0")
            self.eta = eta
            self.eps_internal = eps_target / (3.0 * (1.0 + eta))
            self.delta_internal = ((1.0 - math.exp(-eta * self.eps_internal)) / 17.0) * delta_target
        elif mode == "additive":
            if eps_target <= 3.0:
                raise ValueError("Additive mode requires eps_target > 3.0; use multiplicative mode")
            self.eta = 1.0 / (eps_target / 3.0 - 1.0)
            self.eps_internal = eps_target / 3.0 - 1.0
            self.delta_internal = delta_target / 27.0
        else:
            raise ValueError(f"Unknown mode: {mode}")

        self.cum_mech = DiscreteMech.identity()
        self.accepted_count = 0
        self.halted = False
        self.history: List[str] = []

    def try_query(self, mech: DiscreteMech, check_symmetry: bool = True) -> bool:
        """Accepts `mech` iff the filter is active, `mech` is symmetric, and non-adaptive composition <= delta_0."""
        if self.halted:
            return False
        if check_symmetry and not mech.is_symmetric():
            raise ValueError(f"Mechanism {mech.name} is not symmetric (violates L_sym precondition)")
        cand = self.cum_mech.convolve(mech)
        hs = cand.hockey_stick(math.exp(self.eps_internal))
        if hs <= self.delta_internal + 1e-15:
            self.cum_mech = cand
            self.accepted_count += 1
            self.history.append(mech.name)
            return True
        self.halted = True
        return False

    def current_internal_delta(self) -> float:
        return self.cum_mech.hockey_stick(math.exp(self.eps_internal))


class AdaptiveMgfBalleFilter:
    """
    Exact Zero-Blowup Adaptive MGF / Rényi Privacy Filter with Optimal Balle Conversion (Theorem C).

    Given target (eps_target, delta_target) and Rényi order lam > 0 (corresponding to alpha = lam + 1):
      H_{e^{eps_target}}(P_adapt || Q_adapt) <= (lam^lam / (lam + 1)^(lam + 1)) * exp(B - lam * eps_target) <= delta_target
    Solving for the exact maximum legal cumulative log-MGF budget B:
      B_max(lam) = lam * eps_target + ln(delta_target * (lam + 1)^(lam + 1) / lam^lam).

    Supports both discrete mechanisms (`DiscreteMech`) and exact closed-form Gaussian DP-SGD steps
    (where log E_P[(P/Q)^lam] = (lam * (lam + 1)) / (2 * sigma^2) for N(0, sigma^2) vs N(1, sigma^2)).
    """

    def __init__(self, eps_target: float, delta_target: float, lam: float) -> None:
        if eps_target <= 0 or not (0.0 < delta_target < 1.0) or lam <= 0:
            raise ValueError("Require eps_target > 0, 0 < delta_target < 1, and lam > 0")
        self.eps_target = eps_target
        self.delta_target = delta_target
        self.lam = lam
        # Balle factor C(lam) = lam^lam / (lam + 1)^(lam + 1)
        self.log_balle_factor = lam * math.log(lam) - (lam + 1.0) * math.log(lam + 1.0)
        self.balle_factor = math.exp(self.log_balle_factor)
        self.budget_B = lam * eps_target + math.log(delta_target) - self.log_balle_factor
        self.spent_B = 0.0
        self.accepted_count = 0
        self.halted = False

    @staticmethod
    def optimal_lam_for_gaussian(eps_target: float, delta_target: float) -> float:
        """Choose lam > 0 maximizing the total Gaussian inverse-variance capacity sum(1/sigma_t^2)."""
        best_lam = 1.0
        best_cap = -1.0
        # Capacity in terms of sum(1/sigma_t^2) = 2 * B_max(lam) / (lam * (lam + 1))
        for k in range(1, 2000):
            lam = k * 0.05
            log_c = lam * math.log(lam) - (lam + 1.0) * math.log(lam + 1.0)
            B = lam * eps_target + math.log(delta_target) - log_c
            if B > 0:
                cap = 2.0 * B / (lam * (lam + 1.0))
                if cap > best_cap:
                    best_cap = cap
                    best_lam = lam
        return best_lam

    def try_query_mech(self, mech: DiscreteMech) -> bool:
        if self.halted:
            return False
        step_log_mgf = math.log(mech.mgf(self.lam))
        if self.spent_B + step_log_mgf <= self.budget_B + 1e-15:
            self.spent_B += step_log_mgf
            self.accepted_count += 1
            return True
        self.halted = True
        return False

    def try_query_gaussian(self, sigma: float) -> bool:
        """Exact closed-form Gaussian step N(0, sigma^2) vs N(1, sigma^2): log MGF(lam) = lam*(lam+1)/(2*sigma^2)."""
        if self.halted:
            return False
        if sigma <= 0:
            raise ValueError("sigma must be > 0")
        step_log_mgf = self.lam * (self.lam + 1.0) / (2.0 * sigma * sigma)
        if self.spent_B + step_log_mgf <= self.budget_B + 1e-15:
            self.spent_B += step_log_mgf
            self.accepted_count += 1
            return True
        self.halted = True
        return False

    def certified_delta(self) -> float:
        """Exact certified upper bound on H_{e^{eps_target}} from spent_B."""
        return self.balle_factor * math.exp(self.spent_B - self.lam * self.eps_target)


def run_doubling_spine_adversary(eps: float, delta: float, m: Optional[int] = None) -> Dict[str, float]:
    """
    Constructs and exactly evaluates the Theorem B Doubling Spine Adversary
    accepted by the UNRESCALED natural (eps, delta)-DP PLD filter.

    Returns exact adaptive hockey-stick divergences at eps' = eps, 1.5*eps, 1.9*eps, 2.0*eps, 3.0*(eps+1),
    along with the certified Theorem B lower bound and legality verification.
    """
    if eps <= 0 or not (0.0 < delta <= 1.0 / 16.0):
        raise ValueError("Require eps > 0 and 0 < delta <= 1/16")
    m_max = int(math.floor(0.5 * math.log2(1.0 / delta)))
    if m is None:
        m = m_max
    if (2 ** m) * delta > math.sqrt(delta) + 1e-15:
        raise ValueError(f"m={m} violates 2^m * delta <= sqrt(delta) (max m={m_max})")

    lam = math.exp(eps)
    ratio = (lam + 1.0) / lam
    # Track exact transcript (P, Q) pairs and check non-adaptive legality at every round!
    cum_mech = DiscreteMech.identity()
    max_nonadapt_hs = 0.0
    transcripts: List[Tuple[float, float]] = []
    surv_p, surv_q = 1.0, 1.0

    for t in range(m):
        a_t = (2 ** t) * delta
        p_t = a_t * ratio
        b_t = 1.0 / (2.0 * ((2 ** (t + 1)) - 1.0))
        q_t = b_t * ratio
        M_t = DiscreteMech.ternary(p_t, eps)
        F_t = DiscreteMech.ternary(q_t, eps)
        cum_mech = cum_mech.convolve(M_t)
        # Check legality with cash-out F_t
        hs_with_F = cum_mech.convolve(F_t).hockey_stick(lam)
        max_nonadapt_hs = max(max_nonadapt_hs, hs_with_F)
        if hs_with_F > delta + 1e-12:
            raise AssertionError(f"Legality violated at step {t}: {hs_with_F} > {delta}")
        # Outcome 0 (+1) -> branch to F_t
        hp, hq = surv_p * M_t.outcomes[0][0], surv_q * M_t.outcomes[0][1]
        for fp, fq in F_t.outcomes:
            transcripts.append((hp * fp, hq * fq))
        # Outcome 1 (-1) -> halt
        transcripts.append((surv_p * M_t.outcomes[1][0], surv_q * M_t.outcomes[1][1]))
        # Outcome 2 (0) -> continue
        surv_p *= M_t.outcomes[2][0]
        surv_q *= M_t.outcomes[2][1]
    transcripts.append((surv_p, surv_q))

    adapt_mech = DiscreteMech(tuple(transcripts), name="DoublingSpine")
    return {
        "m": float(m),
        "rounds": float(m + 1),
        "max_nonadapt_hs_over_delta": max_nonadapt_hs / delta,
        "H_1.0eps_over_delta": adapt_mech.hockey_stick(math.exp(1.0 * eps)) / delta,
        "H_1.5eps_over_delta": adapt_mech.hockey_stick(math.exp(1.5 * eps)) / delta,
        "H_1.9eps_over_delta": adapt_mech.hockey_stick(math.exp(1.9 * eps)) / delta,
        "H_2.0eps_over_delta": adapt_mech.hockey_stick(math.exp(2.0 * eps)) / delta,
        "H_3(eps+1)_over_delta": adapt_mech.hockey_stick(math.exp(3.0 * (eps + 1.0))) / delta,
        "thmB_lb_1.0eps_over_delta": ((1.0 - math.exp(-eps)) / 8.0) * m,
        "thmB_lb_1.9eps_over_delta": ((1.0 - math.exp(-0.1 * eps)) / 8.0) * m,
    }
