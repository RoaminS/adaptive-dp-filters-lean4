# Constant-Factor Privacy Guarantees and a Sharp Phase Transition for Natural Approximate-DP Privacy Filters (Lean 4)

Self-contained **Lean 4** formalization (`Lean v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) resolving the two central open problems posed by **Regehr, Hu, Leeman, Manurangsi, Tholoniat, and Lécuyer** ([`arXiv:2602.15815v3`](https://arxiv.org/abs/2602.15815), November 2026) on the privacy blowup of the natural $(\varepsilon, \delta)$-DP Privacy Loss Distribution (PLD) filter $\operatorname{Nat}_{\mathcal{L}_{\mathrm{sym}}, R_{\varepsilon,\delta}}^k$:

1. **Horizon-Free Constant-Factor Upper Bounds (`DPFilters.nat_filter_constant_blowup_param`, `DPFilters.nat_filter_universal_constant`)**:
   For every $\varepsilon > 0$, $\delta > 0$, slack $c > 0$, and **every** finite horizon $k \in \mathbb{N}$, any finite-horizon adaptive protocol accepted by $\operatorname{Nat}_{\mathcal{L}_{\mathrm{sym}}, R_{\varepsilon,\delta}}$ satisfies
   $$\Bigl(3(\varepsilon + c),\; \frac{17}{1 - e^{-c}}\,\delta\Bigr)\text{-DP}$$
   in both directions ($P \| Q$ and $Q \| P$). Setting $c = 1$ yields the unconditional universal guarantee **$(3(\varepsilon + 1),\, 27\delta)$-DP**, completely eliminating both the $\log k$ and $\log(1/\delta)$ factors of Regehr et al. Theorem 17.
2. **Horizon-Free Calibrated Filter `SafeNat` (`DPFilters.safe_nat_filter_valid`)**:
   Rescaling $\varepsilon_0 = \frac{\varepsilon_{\mathrm{tgt}}}{3(1+\eta)}$ and $\delta_0 = \frac{1 - e^{-\eta\varepsilon_0}}{17}\delta_{\mathrm{tgt}}$ certifies exact $(\varepsilon_{\mathrm{tgt}}, \delta_{\mathrm{tgt}})$-DP for interactive systems with an unknown number of adaptive rounds.
3. **Sharp Quantitative Lower Bound Below $2\varepsilon$ (`DPFilters.nat_filter_lower_bound_below_two`)**:
   For every $\varepsilon > 0$, $\eta \in (0, 1]$, $\delta \in (0, 1/16]$, and every $m \in \mathbb{N}$ with $2^m \delta \le \sqrt{\delta}$, there exists a finite-horizon adaptive protocol $\mathcal{P}$ of depth $\le m + 1$ over finite-support symmetric mechanisms accepted by $\operatorname{Nat}_{\mathcal{L}_{\mathrm{sym}}, R_{\varepsilon,\delta}}$ satisfying
   $$H_{e^{(2-\eta)\varepsilon}}(\mathcal{P}_P \| \mathcal{P}_Q) \ge \frac{1 - e^{-\eta\varepsilon}}{8}\,m\,\delta = \Omega_{\varepsilon,\eta}\bigl(\delta \min(\ln k, \ln(1/\delta))\bigr).$$
   *(The internal proof constructs this witness from 3-outcome mechanisms, while the compared Lean statement certifies existence at the stated arbitrary finite-support protocol scope without constraining outcome cardinality.)*
   Combined with Theorems A1–A2, this brackets the exact constant-blowup threshold $\alpha^* \in [2, 3]$.

### Supporting Formalization (Prior Adaptive Rényi Filtering Baseline)

- **Finite-Tree Adaptive Rényi Filter with Balle et al. Conversion (`DPFilters.adaptive_mgf_filter_balle_bound`)**:
  As self-contained **supporting material** for the natural-filter contribution above (not claimed as a separate new contribution), we also formalize the finite-tree form of established adaptive Rényi filtering (**Feldman & Zrnic**, NeurIPS 2021; **Whitehouse, Ramdas, Rogers, & Wu**, ICML 2023) combined with the **Balle, Barthe, Gaboardi, Hsu, & Sato** (AISTATS 2020) conversion: for every $\lambda > 0$, $B \ge 0$, $\varepsilon \in \mathbb{R}$, and every finite-horizon protocol satisfying `proto.IsMgfLegal lam B`,
  $$H_{e^\varepsilon}(\mathcal{P}_P \| \mathcal{P}_Q) \le \frac{\lambda^\lambda}{(\lambda + 1)^{\lambda + 1}}\,e^{B - \lambda\varepsilon}.$$

## Scope and Honesty Notes

- **7 comparator declarations** (`comparator.json`): `DPFilters.sym_pld_ratio_balance`, `DPFilters.sym_prod_ge_one_half`, `DPFilters.nat_filter_constant_blowup_param`, `DPFilters.nat_filter_universal_constant`, `DPFilters.safe_nat_filter_valid`, `DPFilters.nat_filter_lower_bound_below_two`, `DPFilters.adaptive_mgf_filter_balle_bound`.
- **Formal model scope**: The Lean formalization covers arbitrary finite-support binary-hypothesis mechanisms (`Mech`, `Fin n`) and finite-horizon adaptive protocol trees (`Protocol`). Extension to continuous dominating pairs is discussed in the accompanying note via weak approximation of PLDs.
- **Synthetic benchmarks**: The Python benchmark (`deliverable/healthcare_benchmark.py`) is a synthetic numerical illustration of federated DP-SGD / interactive privacy accounting; it is distinct from the Lean theorems and makes no clinical validation claim.
- **Zero `sorry` and standard axioms**: Zero `sorry` occurrences and strictly `{propext, Classical.choice, Quot.sound}` refer specifically to the checked proof modules (`Solution.lean`, `DPFilters.lean`, `DPFilters/*.lean`). `Challenge.lean` intentionally contains **7 deliberate `sorry` placeholders** as the Palomar audit surface.

## Reproducible Verification

Pinned environment:
- Lean: `leanprover/lean4:v4.36.0` (see `lean-toolchain`)
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`)

```bash
# 1. Fetch precompiled Mathlib oleans and build all Lean proof modules
lake exe cache get
lake build

# 2. Run Lean 4 comparator against Challenge.lean and Solution.lean (7 declarations)
lake comparator --config comparator.json

# 3. Run standalone Python exact rational, numerical, and mutation tests
python3 -B deliverable/test_adaptive_dp_filters.py

# 4. Run synthetic healthcare / federated DP-SGD comparison benchmark
python3 -B deliverable/healthcare_benchmark.py
```

## Accompanying Note and Deliverables

- Accompanying note: [`paper/PAPER_NOTE.pdf`](paper/PAPER_NOTE.pdf) (source [`paper/PAPER_NOTE.tex`](paper/PAPER_NOTE.tex))
- Standalone Python reference filters & adversary: [`deliverable/adaptive_dp_filters.py`](deliverable/adaptive_dp_filters.py)
- Verification & mutation test suite: [`deliverable/test_adaptive_dp_filters.py`](deliverable/test_adaptive_dp_filters.py)
- Synthetic federated DP-SGD benchmark: [`deliverable/healthcare_benchmark.py`](deliverable/healthcare_benchmark.py)

## Author and License

- Author & Maintainer: **Romain Kocupyr**
- License: **Apache-2.0** (see [`LICENSE`](LICENSE))
