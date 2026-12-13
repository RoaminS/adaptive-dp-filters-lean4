module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import DPFilters.UpperBound

@[expose] public section
noncomputable section

namespace DPFilters

open scoped BigOperators Classical

/-- Pointwise optimal Balle–Barthe–Gaboardi Rényi-to-hockey-stick inequality (proved directly via
weighted AM-GM without calculus): for all `λ > 0`, `γ > 0`, and `p, q ≥ 0` with `p > 0 → q > 0`,
`max 0 (p - γ * q) ≤ (λ^λ / (λ + 1)^(λ + 1)) * γ^(-λ) * p * (p / q)^λ`. -/
lemma pointwise_balle_ineq {lam γ p q : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : 0 < p → 0 < q) :
    max 0 (p - γ * q) ≤
      (lam ^ lam / (lam + 1) ^ (lam + 1)) * γ ^ (-lam) * (if 0 < p then p * (p / q) ^ lam else 0) := by
  by_cases hp0 : 0 < p
  · rw [if_pos hp0]
    have hq0 : 0 < q := hac hp0
    have hrhs_nn : 0 ≤ (lam ^ lam / (lam + 1) ^ (lam + 1)) * γ ^ (-lam) * (p * (p / q) ^ lam) := by
      positivity
    apply max_le hrhs_nn
    by_cases hle : p ≤ γ * q
    · linarith
    · push_neg at hle
      -- Let `u = p / (γ * q) > 1`, and `t = (lam / (lam + 1)) * u > 0`
      set u := p / (γ * q)
      have hu : 1 < u := (one_lt_div (mul_pos hγ hq0)).mpr hle
      have hu_pos : 0 < u := by linarith
      set t := (lam / (lam + 1)) * u
      have ht_pos : 0 < t := by positivity
      -- Weighted AM-GM: `t = (t^(lam + 1))^(1 / (lam + 1)) * 1^(lam / (lam + 1)) ≤ t^(lam + 1) / (lam + 1) + lam / (lam + 1)`
      have hamgm : (lam + 1) * t - lam ≤ t ^ (lam + 1) := by
        have hw1 : 0 ≤ 1 / (lam + 1) := by positivity
        have hw2 : 0 ≤ lam / (lam + 1) := by positivity
        have hw_sum : 1 / (lam + 1) + lam / (lam + 1) = 1 := by
          field_simp [ne_of_gt (by linarith : 0 < lam + 1)]; ring
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
          (Real.rpow_nonneg (le_of_lt ht_pos) (lam + 1)) zero_le_one hw_sum
        have hpow_inv : (t ^ (lam + 1)) ^ (1 / (lam + 1)) = t := by
          rw [← Real.rpow_mul (le_of_lt ht_pos), mul_one_div_cancel (ne_of_gt (by linarith : 0 < lam + 1)), Real.rpow_one]
        rw [hpow_inv, Real.one_rpow, mul_one, mul_one] at hgm
        have hmul := mul_le_mul_of_nonneg_left hgm (by linarith : 0 ≤ lam + 1)
        have hne : lam + 1 ≠ 0 := ne_of_gt (by linarith)
        have hring : (lam + 1) * (1 / (lam + 1) * t ^ (lam + 1) + lam / (lam + 1)) = t ^ (lam + 1) + lam := by
          field_simp [hne]
        linarith
      -- Substitute `t = (lam / (lam + 1)) * u` into `(lam + 1) * t - lam ≤ t^(lam + 1)`
      have hsub1 : (lam + 1) * t - lam = lam * (u - 1) := by
        dsimp [t]; field_simp [ne_of_gt (by linarith : 0 < lam + 1)]
      have hsub2 : t ^ (lam + 1) = (lam ^ (lam + 1) / (lam + 1) ^ (lam + 1)) * u ^ (lam + 1) := by
        dsimp [t]
        rw [Real.mul_rpow (by positivity) (le_of_lt hu_pos),
            Real.div_rpow (le_of_lt hlam) (by linarith : 0 ≤ lam + 1)]
      rw [hsub1, hsub2] at hamgm
      have hlam_pow : lam ^ (lam + 1) = lam * lam ^ lam := by
        rw [Real.rpow_add hlam, Real.rpow_one]; ring
      rw [hlam_pow] at hamgm
      -- Divide by `lam > 0` to get `u - 1 ≤ (lam^lam / (lam + 1)^(lam + 1)) * u^(lam + 1)`
      have hu_ineq : u - 1 ≤ (lam ^ lam / (lam + 1) ^ (lam + 1)) * u ^ (lam + 1) := by
        have hrew : lam * lam ^ lam / (lam + 1) ^ (lam + 1) * u ^ (lam + 1) =
            lam * ((lam ^ lam / (lam + 1) ^ (lam + 1)) * u ^ (lam + 1)) := by ring
        rw [hrew] at hamgm
        exact le_of_mul_le_mul_left hamgm hlam
      -- Multiply both sides by `γ * q > 0`!
      have hmul_gq := mul_le_mul_of_nonneg_left hu_ineq (le_of_lt (mul_pos hγ hq0))
      have hlhs_eq : (γ * q) * (u - 1) = p - γ * q := by
        dsimp [u]; field_simp [ne_of_gt hγ, ne_of_gt hq0]
      have hu_pow : (γ * q) * u ^ (lam + 1) = γ ^ (-lam) * (p * (p / q) ^ lam) := by
        rw [Real.rpow_add hu_pos, Real.rpow_one]
        have hu_div : u ^ lam = (p / q) ^ lam * γ ^ (-lam) := by
          have : u = (p / q) * γ⁻¹ := by dsimp [u]; field_simp [ne_of_gt hγ, ne_of_gt hq0]
          rw [this, Real.mul_rpow (le_of_lt (div_pos hp0 hq0)) (le_of_lt (inv_pos.mpr hγ)),
              Real.inv_rpow (le_of_lt hγ), Real.rpow_neg (le_of_lt hγ)]
        have hgu : (γ * q) * u = p := by dsimp [u]; field_simp [ne_of_gt hγ, ne_of_gt hq0]
        calc (γ * q) * (u ^ lam * u) = ((γ * q) * u) * u ^ lam := by ring
          _ = p * ((p / q) ^ lam * γ ^ (-lam)) := by rw [hgu, hu_div]
          _ = γ ^ (-lam) * (p * (p / q) ^ lam) := by ring
      rw [hlhs_eq] at hmul_gq
      calc p - γ * q
          ≤ (γ * q) * ((lam ^ lam / (lam + 1) ^ (lam + 1)) * u ^ (lam + 1)) := hmul_gq
        _ = (lam ^ lam / (lam + 1) ^ (lam + 1)) * ((γ * q) * u ^ (lam + 1)) := by ring
        _ = (lam ^ lam / (lam + 1) ^ (lam + 1)) * γ ^ (-lam) * (p * (p / q) ^ lam) := by rw [hu_pow]; ring
  · have hpeq : p = 0 := le_antisymm (not_lt.mp hp0) hp
    rw [if_neg hp0, hpeq, mul_zero, zero_sub, max_eq_left (by nlinarith)]

/-- Exact adaptive MGF martingale evaluation along a protocol tree. -/
private def protoMgfMartingale (lam : ℝ) : Protocol → ℝ → ℝ → ℝ → ℝ
  | .halt, p, q, mAcc => (if 0 < p then p * (p / q) ^ lam else 0) / mAcc
  | .query M next, p, q, mAcc =>
      ∑ i : Fin M.n, protoMgfMartingale lam (next i) (p * M.P i) (q * M.Q i) (mAcc * M.mgf lam)

private lemma mech_mgf_pos {M : Mech} (hac : M.AbsCont) (lam : ℝ) : 0 < M.mgf lam := by
  unfold Mech.mgf
  have hex : ∃ i : Fin M.n, 0 < M.P i := by
    by_contra h; push_neg at h
    have h0 : ∑ i : Fin M.n, M.P i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (M.P_nonneg i)
    linarith [M.P_sum]
  obtain ⟨i₀, hi₀⟩ := hex
  have hq0 : 0 < M.Q i₀ := hac i₀ hi₀
  calc 0 < M.P i₀ * (M.P i₀ / M.Q i₀) ^ lam := mul_pos hi₀ (Real.rpow_pos_of_pos (div_pos hi₀ hq0) _)
    _ = (if 0 < M.P i₀ then M.P i₀ * (M.P i₀ / M.Q i₀) ^ lam else 0) := (if_pos hi₀).symm
    _ ≤ ∑ i : Fin M.n, if 0 < M.P i then M.P i * (M.P i / M.Q i) ^ lam else 0 :=
          Finset.single_le_sum (f := fun i : Fin M.n => if 0 < M.P i then M.P i * (M.P i / M.Q i) ^ lam else 0)
            (fun i _ => by
              split_ifs with hpi
              · exact mul_nonneg (le_of_lt hpi) (Real.rpow_nonneg (le_of_lt (div_pos hpi (hac i hpi))) _)
              · exact le_rfl) (Finset.mem_univ i₀)

private lemma protoMgfMartingale_eq (lam B : ℝ) :
    ∀ (proto : Protocol) (p q mAcc : ℝ),
      0 ≤ p → 0 ≤ q → (0 < p → 0 < q) → 0 < mAcc →
      proto.IsMgfLegalFrom lam B mAcc →
      protoMgfMartingale lam proto p q mAcc = (if 0 < p then p * (p / q) ^ lam else 0) / mAcc
  | .halt, _, _, _, _, _, _, _, _ => rfl
  | .query M next, p, q, mAcc, hp, hq, hac_pq, hmAcc, hleg => by
      rcases hleg with ⟨hacM, _, hnext⟩
      have hmgf_pos : 0 < M.mgf lam := mech_mgf_pos hacM lam
      simp only [protoMgfMartingale]
      have hih : ∀ i : Fin M.n,
          protoMgfMartingale lam (next i) (p * M.P i) (q * M.Q i) (mAcc * M.mgf lam) =
          (if 0 < p * M.P i then (p * M.P i) * ((p * M.P i) / (q * M.Q i)) ^ lam else 0) / (mAcc * M.mgf lam) := by
        intro i
        apply protoMgfMartingale_eq lam B (next i) (p * M.P i) (q * M.Q i) (mAcc * M.mgf lam)
          (mul_nonneg hp (M.P_nonneg i)) (mul_nonneg hq (M.Q_nonneg i))
          (fun hpos => by
            have hp0 : 0 < p := by
              by_contra h; have h0 : p = 0 := le_antisymm (not_lt.mp h) hp
              rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
            have hpi : 0 < M.P i := by
              by_contra h; have h0 : M.P i = 0 := le_antisymm (not_lt.mp h) (M.P_nonneg i)
              rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
            exact mul_pos (hac_pq hp0) (hacM i hpi))
          (mul_pos hmAcc hmgf_pos) (hnext i)
      simp_rw [hih, ← Finset.sum_div]
      by_cases hp0 : 0 < p
      · have hq0 : 0 < q := hac_pq hp0
        rw [if_pos hp0]
        have hnum :
            (∑ i : Fin M.n, if 0 < p * M.P i then p * M.P i * (p * M.P i / (q * M.Q i)) ^ lam else 0) =
            (p * (p / q) ^ lam) * M.mgf lam := by
          unfold Mech.mgf
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          by_cases hpi : 0 < M.P i
          · have hqi : 0 < M.Q i := hacM i hpi
            rw [if_pos (mul_pos hp0 hpi), if_pos hpi]
            have hdiv : p * M.P i / (q * M.Q i) = (p / q) * (M.P i / M.Q i) := by ring
            rw [hdiv, Real.mul_rpow (le_of_lt (div_pos hp0 hq0)) (le_of_lt (div_pos hpi hqi))]
            ring
          · have hp_zero : M.P i = 0 := le_antisymm (not_lt.mp hpi) (M.P_nonneg i)
            simp [hp_zero]
        rw [hnum]
        field_simp [ne_of_gt hmAcc, ne_of_gt hmgf_pos]
      · have hp_zero : p = 0 := le_antisymm (not_lt.mp hp0) hp
        simp [hp_zero]

/-- **Theorem C (Exact Zero-Blowup Adaptive MGF / Optimal Balle-Conversion Privacy Filter):**
For any order `lam > 0`, budget `B ≥ 0`, target `ε : ℝ`, and any adaptive protocol `proto` accepted
by the adaptive MGF/Rényi filter (`proto.IsMgfLegal lam B`),
`H_{e^ε}(P_adapt ‖ Q_adapt) ≤ (lam^lam / (lam + 1)^(lam + 1)) * exp(B - lam * ε)`. -/
theorem adaptive_mgf_filter_balle_bound {lam B ε : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    (proto : Protocol) (hleg : proto.IsMgfLegal lam B) :
    proto.hockeyStick (Real.exp ε) ≤
      (lam ^ lam / (lam + 1) ^ (lam + 1)) * Real.exp (B - lam * ε) := by
  rw [protocol_hockeyStick_eq_evalHS]
  set C := (lam ^ lam / (lam + 1) ^ (lam + 1)) * Real.exp (B - lam * ε)
  have htree : ∀ (pr : Protocol) (p q mAcc : ℝ),
      0 ≤ p → 0 ≤ q → (0 < p → 0 < q) → 0 < mAcc →
      pr.IsMgfLegalFrom lam B mAcc →
      evalHS (Real.exp ε) pr p q ≤ C * protoMgfMartingale lam pr p q mAcc := by
    intro pr; induction pr with
    | halt =>
      intro p q mAcc hp hq hac hmAcc hleg'
      simp only [evalHS, protoMgfMartingale]
      have hpt := pointwise_balle_ineq hlam (Real.exp_pos ε) hp hq hac
      have hm_le : mAcc ≤ Real.exp B := hleg'
      have hexp_eq : Real.exp (B - lam * ε) = Real.exp B * (Real.exp ε) ^ (-lam) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos ε), Real.log_exp]
        congr 2; ring
      have hdiv_ge : 1 ≤ Real.exp B / mAcc := (one_le_div hmAcc).mpr hm_le
      have hterm_nn : 0 ≤ (if 0 < p then p * (p / q) ^ lam else 0) := by
        split_ifs with hp0
        · exact mul_nonneg (le_of_lt hp0) (Real.rpow_nonneg (le_of_lt (div_pos hp0 (hac hp0))) _)
        · exact le_rfl
      have hfac_nn : 0 ≤ (lam ^ lam / (lam + 1) ^ (lam + 1)) * (Real.exp ε) ^ (-lam) := by positivity
      calc max 0 (p - Real.exp ε * q)
          ≤ (lam ^ lam / (lam + 1) ^ (lam + 1)) * (Real.exp ε) ^ (-lam) *
              (if 0 < p then p * (p / q) ^ lam else 0) := hpt
        _ ≤ (lam ^ lam / (lam + 1) ^ (lam + 1)) * (Real.exp ε) ^ (-lam) *
              (if 0 < p then p * (p / q) ^ lam else 0) * (Real.exp B / mAcc) :=
              le_mul_of_one_le_right (mul_nonneg hfac_nn hterm_nn) hdiv_ge
        _ = C * ((if 0 < p then p * (p / q) ^ lam else 0) / mAcc) := by
              dsimp [C]; rw [hexp_eq]; ring
    | query M next ih =>
      intro p q mAcc hp hq hac hmAcc hleg'
      rcases hleg' with ⟨hacM, _, hnext⟩
      simp only [evalHS, protoMgfMartingale, Finset.mul_sum]
      apply Finset.sum_le_sum; intro i _
      exact ih i (p * M.P i) (q * M.Q i) (mAcc * M.mgf lam)
        (mul_nonneg hp (M.P_nonneg i)) (mul_nonneg hq (M.Q_nonneg i))
        (fun hpos => by
          have hp0 : 0 < p := by
            by_contra h; have h0 : p = 0 := le_antisymm (not_lt.mp h) hp
            rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
          have hpi : 0 < M.P i := by
            by_contra h; have h0 : M.P i = 0 := le_antisymm (not_lt.mp h) (M.P_nonneg i)
            rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
          exact mul_pos (hac hp0) (hacM i hpi))
        (mul_pos hmAcc (mech_mgf_pos hacM lam)) (hnext i)
  have h1 := htree proto 1 1 1 zero_le_one zero_le_one (fun _ => zero_lt_one) zero_lt_one hleg
  rw [protoMgfMartingale_eq lam B proto 1 1 1 zero_le_one zero_le_one (fun _ => zero_lt_one) zero_lt_one hleg] at h1
  simp only [zero_lt_one, ↓reduceIte, div_self (one_ne_zero), Real.one_rpow, mul_one, div_one] at h1
  exact h1

end DPFilters
