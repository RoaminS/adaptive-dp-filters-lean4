module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import DPFilters.UpperBound

@[expose] public section
noncomputable section

namespace DPFilters

open scoped BigOperators Classical

/-! ## Section 1: Symmetric Ternary Mechanism `T(p, ε)` and Hockey-Stick Bounds -/

/-- Hockey-stick divergence is antitone in `γ`. -/
lemma hockeyStick_antitone (M : Mech) {γ₁ γ₂ : ℝ} (hle : γ₁ ≤ γ₂) :
    hockeyStick M γ₂ ≤ hockeyStick M γ₁ := by
  unfold hockeyStick
  apply Finset.sum_le_sum; intro i _
  apply max_le_max le_rfl
  nlinarith [M.Q_nonneg i]

/-- Symmetric 3-outcome ("ternary") mechanism `T(p, ε) = p * RR(ε) + (1 - p) * Id`:
- `0` (`+1`): `P = p * e^ε / (e^ε + 1)`, `Q = p / (e^ε + 1)`
- `1` (`-1`): `P = p / (e^ε + 1)`, `Q = p * e^ε / (e^ε + 1)`
- `2` (`0`):  `P = Q = 1 - p`. -/
def ternaryMech (p ε : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Mech where
  n := 3
  P := fun i =>
    if i.val = 0 then p * Real.exp ε / (Real.exp ε + 1)
    else if i.val = 1 then p / (Real.exp ε + 1)
    else 1 - p
  Q := fun i =>
    if i.val = 0 then p / (Real.exp ε + 1)
    else if i.val = 1 then p * Real.exp ε / (Real.exp ε + 1)
    else 1 - p
  P_nonneg := fun i => by
    have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
    split_ifs
    · exact div_nonneg (mul_nonneg hp0 (le_of_lt (Real.exp_pos ε))) (le_of_lt hden)
    · exact div_nonneg hp0 (le_of_lt hden)
    · linarith
  Q_nonneg := fun i => by
    have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
    split_ifs
    · exact div_nonneg hp0 (le_of_lt hden)
    · exact div_nonneg (mul_nonneg hp0 (le_of_lt (Real.exp_pos ε))) (le_of_lt hden)
    · linarith
  P_sum := by
    rw [Fin.sum_univ_three]
    have hden : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    field_simp [hden]
    ring
  Q_sum := by
    rw [Fin.sum_univ_three]
    have hden : Real.exp ε + 1 ≠ 0 := by linarith [Real.exp_pos ε]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    field_simp [hden]
    ring

private lemma sum_ternary {p ε : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1}
    (f : Fin (ternaryMech p ε hp0 hp1).n → ℝ) :
    (∑ i : Fin (ternaryMech p ε hp0 hp1).n, f i) =
      f ⟨0, by change 0 < 3; omega⟩ + f ⟨1, by change 1 < 3; omega⟩ + f ⟨2, by change 2 < 3; omega⟩ :=
  Fin.sum_univ_three (fun i : Fin 3 => f i)

lemma ternaryMech_isSymmetric {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSymmetric (ternaryMech p ε hp0 hp1) := by
  intro γ _
  unfold hockeyStick Mech.swap ternaryMech
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

/-- Hit mass `a(p, ε) = p * e^ε / (e^ε + 1)` of `ternaryMech p ε`. -/
def hitMass (p ε : ℝ) : ℝ := p * Real.exp ε / (Real.exp ε + 1)

/-- One-step bound for `H_1(T(p, ε) ⊗ N)`: `H_1(T ⊗ N) ≤ a(p, ε) + H_1(N)`. -/
private lemma hockeyStick_one_ternary_prod {p ε : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : Mech) :
    hockeyStick ((ternaryMech p ε hp0 hp1).prod N) 1 ≤ hitMass p ε + hockeyStick N 1 := by
  rw [hockeyStick_prod_eq _ N zero_lt_one, sum_ternary]
  dsimp only [ternaryMech]
  simp only [show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ite_true, ite_false]
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hL : 1 ≤ Real.exp ε := Real.one_le_exp (le_of_lt hε)
  have ha_nn : 0 ≤ hitMass p ε := div_nonneg (mul_nonneg hp0 (le_of_lt (Real.exp_pos ε))) (le_of_lt hden)
  have hN_nn : 0 ≤ hockeyStick N 1 := hockeyStick_nonneg N 1
  have ht0 : (if p / (Real.exp ε + 1) = 0 then p * Real.exp ε / (Real.exp ε + 1)
      else if 0 < p * Real.exp ε / (Real.exp ε + 1) then
        p * Real.exp ε / (Real.exp ε + 1) * hockeyStick N (1 * (p / (Real.exp ε + 1)) / (p * Real.exp ε / (Real.exp ε + 1)))
      else 0) ≤ hitMass p ε := by
    unfold hitMass
    split_ifs with hq0 hp0'
    · exact le_rfl
    · have hle1 : hockeyStick N (1 * (p / (Real.exp ε + 1)) / (p * Real.exp ε / (Real.exp ε + 1))) ≤ 1 :=
        hockeyStick_le_one N (by positivity)
      nlinarith
    · exact ha_nn
  have ht1 : (if p * Real.exp ε / (Real.exp ε + 1) = 0 then p / (Real.exp ε + 1)
      else if 0 < p / (Real.exp ε + 1) then
        p / (Real.exp ε + 1) * hockeyStick N (1 * (p * Real.exp ε / (Real.exp ε + 1)) / (p / (Real.exp ε + 1)))
      else 0) ≤ (p / (Real.exp ε + 1)) * hockeyStick N 1 := by
    split_ifs with hq0 hp0'
    · have hp_eq : p = 0 := by
        have hmul : p * Real.exp ε = 0 := (div_eq_zero_iff.mp hq0).resolve_right (ne_of_gt hden)
        exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (Real.exp_pos ε))
      simp [hp_eq]
    · have harg : 1 * (p * Real.exp ε / (Real.exp ε + 1)) / (p / (Real.exp ε + 1)) = Real.exp ε := by
        have hppos : 0 < p := by
          by_contra h; have h0 : p = 0 := le_antisymm (not_lt.mp h) hp0
          rw [h0, zero_div] at hp0'; exact lt_irrefl 0 hp0'
        field_simp [ne_of_gt hden, ne_of_gt hppos]
      rw [harg]
      exact mul_le_mul_of_nonneg_left (hockeyStick_antitone N hL) (le_of_lt hp0')
    · exact mul_nonneg (div_nonneg hp0 (le_of_lt hden)) hN_nn
  have ht2 : (if 1 - p = 0 then 1 - p
      else if 0 < 1 - p then (1 - p) * hockeyStick N (1 * (1 - p) / (1 - p))
      else 0) ≤ (1 - p) * hockeyStick N 1 := by
    split_ifs with h10 h1p
    · simp [h10]
    · rw [one_mul, div_self (ne_of_gt h1p)]
    · exact mul_nonneg (by linarith) hN_nn
  have hcoeff : p / (Real.exp ε + 1) + (1 - p) ≤ 1 := by
    have : p / (Real.exp ε + 1) ≤ p := by
      rw [div_le_iff₀ hden]; nlinarith [Real.exp_pos ε]
    linarith
  nlinarith

/-- One-step bound for `H_{e^ε}(T(p, ε) ⊗ N)`: `H_{e^ε}(T ⊗ N) ≤ a(p, ε) * H_1(N) + H_{e^ε}(N)`. -/
private lemma hockeyStick_exp_ternary_prod {p ε : ℝ} (hε : 0 < ε) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : Mech) :
    hockeyStick ((ternaryMech p ε hp0 hp1).prod N) (Real.exp ε) ≤
      hitMass p ε * hockeyStick N 1 + hockeyStick N (Real.exp ε) := by
  rw [hockeyStick_prod_eq _ N (Real.exp_pos ε), sum_ternary]
  dsimp only [ternaryMech]
  simp only [show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ite_true, ite_false]
  have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
  have hL : 1 ≤ Real.exp ε := Real.one_le_exp (le_of_lt hε)
  have ha_nn : 0 ≤ hitMass p ε := div_nonneg (mul_nonneg hp0 (le_of_lt (Real.exp_pos ε))) (le_of_lt hden)
  have hN1_nn : 0 ≤ hockeyStick N 1 := hockeyStick_nonneg N 1
  have hNL_nn : 0 ≤ hockeyStick N (Real.exp ε) := hockeyStick_nonneg N (Real.exp ε)
  have ht0 : (if p / (Real.exp ε + 1) = 0 then p * Real.exp ε / (Real.exp ε + 1)
      else if 0 < p * Real.exp ε / (Real.exp ε + 1) then
        p * Real.exp ε / (Real.exp ε + 1) * hockeyStick N (Real.exp ε * (p / (Real.exp ε + 1)) / (p * Real.exp ε / (Real.exp ε + 1)))
      else 0) ≤ hitMass p ε * hockeyStick N 1 := by
    unfold hitMass
    split_ifs with hq0 hp0'
    · have hp_eq : p = 0 := (div_eq_zero_iff.mp hq0).resolve_right (ne_of_gt hden)
      simp [hp_eq]
    · have harg : Real.exp ε * (p / (Real.exp ε + 1)) / (p * Real.exp ε / (Real.exp ε + 1)) = 1 := by
        have hppos : 0 < p := by
          by_contra h; have h0 : p = 0 := le_antisymm (not_lt.mp h) hp0
          rw [h0, zero_mul, zero_div] at hp0'; exact lt_irrefl 0 hp0'
        field_simp [ne_of_gt hden, ne_of_gt hppos, ne_of_gt (Real.exp_pos ε)]
      rw [harg]
    · exact mul_nonneg ha_nn hN1_nn
  have ht1 : (if p * Real.exp ε / (Real.exp ε + 1) = 0 then p / (Real.exp ε + 1)
      else if 0 < p / (Real.exp ε + 1) then
        p / (Real.exp ε + 1) * hockeyStick N (Real.exp ε * (p * Real.exp ε / (Real.exp ε + 1)) / (p / (Real.exp ε + 1)))
      else 0) ≤ (p / (Real.exp ε + 1)) * hockeyStick N (Real.exp ε) := by
    split_ifs with hq0 hp0'
    · have hp_eq : p = 0 := by
        have hmul : p * Real.exp ε = 0 := (div_eq_zero_iff.mp hq0).resolve_right (ne_of_gt hden)
        exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (Real.exp_pos ε))
      simp [hp_eq]
    · have harg : Real.exp ε * (p * Real.exp ε / (Real.exp ε + 1)) / (p / (Real.exp ε + 1)) = Real.exp ε * Real.exp ε := by
        have hppos : 0 < p := by
          by_contra h; have h0 : p = 0 := le_antisymm (not_lt.mp h) hp0
          rw [h0, zero_div] at hp0'; exact lt_irrefl 0 hp0'
        field_simp [ne_of_gt hden, ne_of_gt hppos]
      rw [harg]
      have hsq : Real.exp ε ≤ Real.exp ε * Real.exp ε := by nlinarith [Real.exp_pos ε]
      exact mul_le_mul_of_nonneg_left (hockeyStick_antitone N hsq) (le_of_lt hp0')
    · exact mul_nonneg (div_nonneg hp0 (le_of_lt hden)) hNL_nn
  have ht2 : (if 1 - p = 0 then 1 - p
      else if 0 < 1 - p then (1 - p) * hockeyStick N (Real.exp ε * (1 - p) / (1 - p))
      else 0) ≤ (1 - p) * hockeyStick N (Real.exp ε) := by
    split_ifs with h10 h1p
    · simp [h10]
    · rw [mul_div_cancel_right₀ _ (ne_of_gt h1p)]
    · exact mul_nonneg (by linarith) hNL_nn
  have hcoeff : p / (Real.exp ε + 1) + (1 - p) ≤ 1 := by
    have : p / (Real.exp ε + 1) ≤ p := by rw [div_le_iff₀ hden]; nlinarith [Real.exp_pos ε]
    linarith
  nlinarith

/-! ## Section 2: Doubling Geometric Spine Adversary and Proof of Theorem B -/

private lemma spine_p_bounds {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    {m t : ℕ} (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) (ht : t < m) :
    0 ≤ (2 : ℝ) ^ t * δ * (Real.exp ε + 1) / Real.exp ε ∧
    (2 : ℝ) ^ t * δ * (Real.exp ε + 1) / Real.exp ε ≤ 1 := by
  constructor
  · positivity
  · have hsqrt_le : Real.sqrt δ ≤ 1 / 4 := by
      calc Real.sqrt δ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hδ16
        _ = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2t_le : (2 : ℝ) ^ (t + 1) * δ ≤ Real.sqrt δ :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (le_of_lt hδ0)).trans hm
    have ha_le : (2 : ℝ) ^ t * δ ≤ 1 / 8 := by
      have : 2 * ((2 : ℝ) ^ t * δ) = (2 : ℝ) ^ (t + 1) * δ := by rw [pow_succ]; ring
      linarith
    have hrat : (Real.exp ε + 1) / Real.exp ε < 2 := by
      rw [div_lt_iff₀ (Real.exp_pos ε)]; linarith [Real.one_lt_exp_iff.mpr hε]
    rw [mul_div_assoc]
    have : (2 : ℝ) ^ t * δ * ((Real.exp ε + 1) / Real.exp ε) ≤ (1 / 8) * 2 :=
      mul_le_mul ha_le (le_of_lt hrat) (by positivity) (by norm_num)
    linarith

private lemma cashout_q_bounds {ε : ℝ} (hε : 0 < ε) (t : ℕ) :
    0 ≤ (1 / (2 * ((2 : ℝ) ^ (t + 1) - 1))) * (Real.exp ε + 1) / Real.exp ε ∧
    (1 / (2 * ((2 : ℝ) ^ (t + 1) - 1))) * (Real.exp ε + 1) / Real.exp ε ≤ 1 := by
  have h2tp : 1 ≤ (2 : ℝ) ^ (t + 1) - 1 := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  constructor
  · positivity
  · have hb_le : 1 / (2 * ((2 : ℝ) ^ (t + 1) - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hrat : (Real.exp ε + 1) / Real.exp ε < 2 := by
      rw [div_lt_iff₀ (Real.exp_pos ε)]; linarith [Real.one_lt_exp_iff.mpr hε]
    rw [mul_div_assoc]
    have : 1 / (2 * ((2 : ℝ) ^ (t + 1) - 1)) * ((Real.exp ε + 1) / Real.exp ε) ≤ (1 / 2) * 2 :=
      mul_le_mul hb_le (le_of_lt hrat) (by positivity) (by norm_num)
    linarith

private def spineMech (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (m t : ℕ) (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) (ht : t < m) : Mech :=
  ternaryMech ((2 : ℝ) ^ t * δ * (Real.exp ε + 1) / Real.exp ε) ε
    (spine_p_bounds hε hδ0 hδ16 hm ht).1 (spine_p_bounds hε hδ0 hδ16 hm ht).2

private def cashoutMech (ε : ℝ) (hε : 0 < ε) (t : ℕ) : Mech :=
  ternaryMech ((1 / (2 * ((2 : ℝ) ^ (t + 1) - 1))) * (Real.exp ε + 1) / Real.exp ε) ε
    (cashout_q_bounds hε t).1 (cashout_q_bounds hε t).2

/-- Recursive spine adversary of `k` rounds starting at step index `t = m - k`. -/
private def buildSpine (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (m : ℕ) (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) :
    (k : ℕ) → k ≤ m → Protocol
  | 0, _ => .halt
  | k + 1, hk =>
      let t : ℕ := m - (k + 1)
      Protocol.query (spineMech ε δ hε hδ0 hδ16 m t hm (by omega)) fun i =>
        if i.val = 0 then Protocol.query (cashoutMech ε hε t) (fun _ => .halt)
        else if i.val = 2 then buildSpine ε δ hε hδ0 hδ16 m hm k (by omega)
        else .halt

/-- Depth of `buildSpine ... k` is at most `k + 1`. -/
private lemma buildSpine_depth_le (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (m : ℕ) (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) :
    ∀ (k : ℕ) (hk : k ≤ m), (buildSpine ε δ hε hδ0 hδ16 m hm k hk).depth ≤ k + 1
  | 0, _ => by simp [buildSpine, Protocol.depth]
  | k + 1, hk => by
      simp only [buildSpine, Protocol.depth]
      have hsup : Finset.univ.sup (fun i : Fin (spineMech ε δ hε hδ0 hδ16 m (m - (k + 1)) hm (by omega)).n =>
          (if i.val = 0 then Protocol.query (cashoutMech ε hε (m - (k + 1))) (fun _ => .halt)
           else if i.val = 2 then buildSpine ε δ hε hδ0 hδ16 m hm k (by omega)
           else .halt).depth) ≤ k + 1 := by
        apply Finset.sup_le; intro i _
        have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
          have hlt : i.val < 3 := i.isLt; omega
        rcases hi3 with h0 | h1 | h2
        · simp only [h0, ↓reduceIte, Protocol.depth]
          have hs0 : Finset.univ.sup (fun _ : Fin (cashoutMech ε hε (m - (k + 1))).n => (0 : ℕ)) ≤ 0 :=
            Finset.sup_le fun _ _ => le_rfl
          omega
        · simp [h1, Protocol.depth]
        · simp only [h2, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
          exact buildSpine_depth_le ε δ hε hδ0 hδ16 m hm k (by omega)
      have h := Nat.add_le_add_left hsup 1
      omega

/-- Exact legality invariant along the spine! -/
private lemma buildSpine_legal (ε δ : ℝ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (m : ℕ) (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) :
    ∀ (k : ℕ) (hk : k ≤ m) (acc : List Mech),
      hockeyStick (Mech.prodList acc) 1 ≤ ((2 : ℝ) ^ (m - k) - 1) * δ →
      hockeyStick (Mech.prodList acc) (Real.exp ε) ≤ (1 / 2 : ℝ) * (((2 : ℝ) ^ (m - k) - 1) * δ) ^ 2 →
      (buildSpine ε δ hε hδ0 hδ16 m hm k hk).IsNatLegalFrom ε δ acc
  | 0, hk, acc, _, hhs => by
      simp only [buildSpine, Protocol.IsNatLegalFrom]
      have hA_le : ((2 : ℝ) ^ (m - 0) - 1) * δ ≤ Real.sqrt δ := by
        simp only [Nat.sub_zero]; linarith
      have hA_nn : 0 ≤ ((2 : ℝ) ^ (m - 0) - 1) * δ := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - 0) := one_le_pow₀ (by norm_num)
        nlinarith
      have hsq : (((2 : ℝ) ^ (m - 0) - 1) * δ) ^ 2 ≤ δ := by
        calc (((2 : ℝ) ^ (m - 0) - 1) * δ) ^ 2 ≤ (Real.sqrt δ) ^ 2 :=
              sq_le_sq' (by linarith) hA_le
          _ = δ := Real.sq_sqrt (le_of_lt hδ0)
      linarith
  | k + 1, hk, acc, h1_acc, hhs_acc => by
      simp only [buildSpine, Protocol.IsNatLegalFrom]
      set t := m - (k + 1)
      have ht_lt : t < m := by omega
      have ht_eq : m - k = t + 1 := by omega
      have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
      set a := (2 : ℝ) ^ t * δ
      set A_prev := ((2 : ℝ) ^ t - 1) * δ
      set A_curr := ((2 : ℝ) ^ (t + 1) - 1) * δ
      let M_t := spineMech ε δ hε hδ0 hδ16 m t hm ht_lt
      let F_t := cashoutMech ε hε t
      have hA_add : A_prev + a = A_curr := by dsimp [A_prev, A_curr, a]; rw [pow_succ]; ring
      have hA_curr_le : A_curr ≤ Real.sqrt δ := by
        dsimp [A_curr]
        have hpow : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        have := (mul_le_mul_of_nonneg_right hpow (le_of_lt hδ0)).trans hm
        linarith
      have hA_curr_pos : 0 < A_curr := by
        dsimp [A_curr]
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      have hA_sq_le : A_curr ^ 2 ≤ δ := by
        calc A_curr ^ 2 ≤ (Real.sqrt δ) ^ 2 := sq_le_sq' (by linarith) hA_curr_le
          _ = δ := Real.sq_sqrt (le_of_lt hδ0)
      have hhitM : hitMass (a * (Real.exp ε + 1) / Real.exp ε) ε = a := by
        unfold hitMass; field_simp [ne_of_gt (Real.exp_pos ε), ne_of_gt hden]
      set b := 1 / (2 * ((2 : ℝ) ^ (t + 1) - 1))
      have hhitF : hitMass (b * (Real.exp ε + 1) / Real.exp ε) ε = b := by
        unfold hitMass; field_simp [ne_of_gt (Real.exp_pos ε), ne_of_gt hden]
      have hAb : b * A_curr = δ / 2 := by
        dsimp [b, A_curr]
        have hne : (2 : ℝ) ^ (t + 1) - 1 ≠ 0 := by
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
              _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        field_simp [hne]
      have h1_next : hockeyStick (Mech.prodList (M_t :: acc)) 1 ≤ A_curr := by
        calc hockeyStick (M_t.prod (Mech.prodList acc)) 1
            ≤ hitMass (a * (Real.exp ε + 1) / Real.exp ε) ε + hockeyStick (Mech.prodList acc) 1 :=
              hockeyStick_one_ternary_prod hε _ _ _
          _ ≤ a + A_prev := by rw [hhitM]; linarith
          _ = A_curr := by linarith
      have hhs_next : hockeyStick (Mech.prodList (M_t :: acc)) (Real.exp ε) ≤ (1 / 2 : ℝ) * A_curr ^ 2 := by
        have ha_nn : 0 ≤ a := by dsimp [a]; positivity
        calc hockeyStick (M_t.prod (Mech.prodList acc)) (Real.exp ε)
            ≤ hitMass (a * (Real.exp ε + 1) / Real.exp ε) ε * hockeyStick (Mech.prodList acc) 1 +
                hockeyStick (Mech.prodList acc) (Real.exp ε) :=
              hockeyStick_exp_ternary_prod hε _ _ _
          _ ≤ a * A_prev + (1 / 2 : ℝ) * A_prev ^ 2 := by rw [hhitM]; nlinarith
          _ ≤ (1 / 2 : ℝ) * (A_prev + a) ^ 2 := by nlinarith
          _ = (1 / 2 : ℝ) * A_curr ^ 2 := by rw [hA_add]
      refine ⟨ternaryMech_isSymmetric _ _, hhs_next.trans (by linarith), ?_⟩
      intro i
      have hi3 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by
        have hlt : i.val < 3 := i.isLt; omega
      rcases hi3 with h0 | h1 | h2
      · simp only [h0, ↓reduceIte, Protocol.IsNatLegalFrom]
        have hhs_F : hockeyStick (Mech.prodList (F_t :: M_t :: acc)) (Real.exp ε) ≤ δ := by
          have h2tp_pos : 0 < (2 : ℝ) ^ (t + 1) - 1 := by
            have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
              calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          have hb_nn : 0 ≤ b := by dsimp [b]; exact div_nonneg zero_le_one (by linarith)
          calc hockeyStick (F_t.prod (Mech.prodList (M_t :: acc))) (Real.exp ε)
              ≤ hitMass (b * (Real.exp ε + 1) / Real.exp ε) ε * hockeyStick (Mech.prodList (M_t :: acc)) 1 +
                  hockeyStick (Mech.prodList (M_t :: acc)) (Real.exp ε) :=
                hockeyStick_exp_ternary_prod hε _ _ _
            _ ≤ b * A_curr + (1 / 2 : ℝ) * A_curr ^ 2 := by rw [hhitF]; nlinarith
            _ ≤ δ / 2 + δ / 2 := by linarith
            _ = δ := by ring
        exact ⟨ternaryMech_isSymmetric _ _, hhs_F, fun _ => hhs_F⟩
      · simp only [h1, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega, ↓reduceIte, Protocol.IsNatLegalFrom]
        exact hhs_next.trans (by linarith)
      · simp only [h2, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte]
        have h1_rw : hockeyStick (Mech.prodList (M_t :: acc)) 1 ≤ ((2 : ℝ) ^ (m - k) - 1) * δ := by
          rw [ht_eq]; exact h1_next
        have hhs_rw : hockeyStick (Mech.prodList (M_t :: acc)) (Real.exp ε) ≤
            (1 / 2 : ℝ) * (((2 : ℝ) ^ (m - k) - 1) * δ) ^ 2 := by
          rw [ht_eq]; exact hhs_next
        exact buildSpine_legal ε δ hε hδ0 hδ16 m hm k (by omega) (M_t :: acc) h1_rw hhs_rw

/-- Lower bound on `evalHS (exp ((2 - η) * ε))` along the spine starting at surviving mass `s ∈ [0, 1]`! -/
private lemma buildSpine_evalHS_ge (ε η δ : ℝ) (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) (m : ℕ) (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) :
    ∀ (k : ℕ) (hk : k ≤ m) (s : ℝ), 0 ≤ s → s ≤ 1 →
      (1 - Real.exp (-(η * ε))) * (k : ℝ) * (δ / 4) *
          (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ (m - k)) * δ * ((Real.exp ε + 1) / Real.exp ε)) ≤
        evalHS (Real.exp ((2 - η) * ε)) (buildSpine ε δ hε hδ0 hδ16 m hm k hk) s s := by
  intro k
  induction k with
  | zero =>
    intro hk s _ _
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    unfold buildSpine evalHS
    exact le_max_left _ _
  | succ k ih =>
    intro hk s hs0 hs1
    set t := m - (k + 1)
    have ht_lt : t < m := by omega
    have ht_eq : m - k = t + 1 := by omega
    have hden : 0 < Real.exp ε + 1 := by linarith [Real.exp_pos ε]
    set a := (2 : ℝ) ^ t * δ
    set r := (Real.exp ε + 1) / Real.exp ε
    set p := a * (Real.exp ε + 1) / Real.exp ε
    set b := 1 / (2 * ((2 : ℝ) ^ (t + 1) - 1))
    set q := b * (Real.exp ε + 1) / Real.exp ε
    let M_t := spineMech ε δ hε hδ0 hδ16 m t hm ht_lt
    let F_t := cashoutMech ε hε t
    have hr_pos : 0 < r := div_pos hden (Real.exp_pos ε)
    have hp_eq : p = a * r := by dsimp [p, r]; ring
    have h1_sub_eta : 0 ≤ 1 - Real.exp (-(η * ε)) := by
      have : Real.exp (-(η * ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have hnonneg : ∀ (pr : Protocol) (x y : ℝ), 0 ≤ evalHS (Real.exp ((2 - η) * ε)) pr x y := by
      intro pr; induction pr with
      | halt => intro x y; unfold evalHS; exact le_max_left _ _
      | query M next ihp => intro x y; unfold evalHS; exact Finset.sum_nonneg fun i _ => ihp i _ _
    let i0 : Fin M_t.n := ⟨0, by change 0 < 3; omega⟩
    let i1 : Fin M_t.n := ⟨1, by change 1 < 3; omega⟩
    let i2 : Fin M_t.n := ⟨2, by change 2 < 3; omega⟩
    let f0 : Fin F_t.n := ⟨0, by change 0 < 3; omega⟩
    let f1 : Fin F_t.n := ⟨1, by change 1 < 3; omega⟩
    let f2 : Fin F_t.n := ⟨2, by change 2 < 3; omega⟩
    unfold buildSpine evalHS
    have hsum_step :
        (∑ i : Fin (spineMech ε δ hε hδ0 hδ16 m (m - (k + 1)) hm (by omega)).n,
          evalHS (Real.exp ((2 - η) * ε))
            (if i.val = 0 then Protocol.query (cashoutMech ε hε (m - (k + 1))) (fun _ => .halt)
             else if i.val = 2 then buildSpine ε δ hε hδ0 hδ16 m hm k (by omega)
             else .halt)
            (s * (spineMech ε δ hε hδ0 hδ16 m (m - (k + 1)) hm (by omega)).P i)
            (s * (spineMech ε δ hε hδ0 hδ16 m (m - (k + 1)) hm (by omega)).Q i)) =
        evalHS (Real.exp ((2 - η) * ε)) (Protocol.query F_t (fun _ => .halt)) (s * M_t.P i0) (s * M_t.Q i0) +
        evalHS (Real.exp ((2 - η) * ε)) .halt (s * M_t.P i1) (s * M_t.Q i1) +
        evalHS (Real.exp ((2 - η) * ε)) (buildSpine ε δ hε hδ0 hδ16 m hm k (by omega)) (s * M_t.P i2) (s * M_t.Q i2) := by
      change (∑ i : Fin 3,
        evalHS (Real.exp ((2 - η) * ε))
          (if i.val = 0 then Protocol.query (cashoutMech ε hε (m - (k + 1))) (fun _ => .halt)
           else if i.val = 2 then buildSpine ε δ hε hδ0 hδ16 m hm k (by omega)
           else .halt)
          (s * (spineMech ε δ hε hδ0 hδ16 m (m - (k + 1)) hm ht_lt).P i)
          (s * (spineMech ε δ hε hδ0 hδ16 m (m - (k + 1)) hm ht_lt).Q i)) = _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte]
      rfl
    rw [hsum_step]
    have ht1_nn : 0 ≤ evalHS (Real.exp ((2 - η) * ε)) .halt (s * M_t.P i1) (s * M_t.Q i1) := hnonneg _ _ _
    have ht0_ge : (1 - Real.exp (-(η * ε))) * (s * a * b) ≤
        evalHS (Real.exp ((2 - η) * ε)) (Protocol.query F_t (fun _ => .halt))
          (s * M_t.P i0) (s * M_t.Q i0) := by
      unfold evalHS
      have h3F := sum_ternary (p := (1 / (2 * ((2 : ℝ) ^ (t + 1) - 1))) * (Real.exp ε + 1) / Real.exp ε) (ε := ε)
        (hp0 := (cashout_q_bounds hε t).1) (hp1 := (cashout_q_bounds hε t).2)
        (fun i => max 0 (s * M_t.P i0 * F_t.P i - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q i)))
      change _ ≤ ∑ i : Fin F_t.n, max 0 (s * M_t.P i0 * F_t.P i - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q i))
      rw [show (∑ i : Fin F_t.n, max 0 (s * M_t.P i0 * F_t.P i - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q i))) =
          max 0 (s * M_t.P i0 * F_t.P f0 - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q f0)) +
          max 0 (s * M_t.P i0 * F_t.P f1 - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q f1)) +
          max 0 (s * M_t.P i0 * F_t.P f2 - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q f2)) from h3F]
      have hsub1 : 0 ≤ max 0 (s * M_t.P i0 * F_t.P f1 - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q f1)) :=
        le_max_left _ _
      have hsub2 : 0 ≤ max 0 (s * M_t.P i0 * F_t.P f2 - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q f2)) :=
        le_max_left _ _
      have hP0 : M_t.P i0 = a := by
        dsimp only [M_t, spineMech, ternaryMech, i0, a]
        simp only [↓reduceIte]
        field_simp [ne_of_gt (Real.exp_pos ε), ne_of_gt hden]
      have hQ0 : M_t.Q i0 = a / Real.exp ε := by
        dsimp only [M_t, spineMech, ternaryMech, i0, a]
        simp only [↓reduceIte]
        field_simp [ne_of_gt (Real.exp_pos ε), ne_of_gt hden]
      have hPF0 : F_t.P f0 = b := by
        dsimp only [F_t, cashoutMech, ternaryMech, f0, b]
        simp only [↓reduceIte]
        field_simp [ne_of_gt (Real.exp_pos ε), ne_of_gt hden]
      have hQF0 : F_t.Q f0 = b / Real.exp ε := by
        dsimp only [F_t, cashoutMech, ternaryMech, f0, b]
        simp only [↓reduceIte]
        field_simp [ne_of_gt (Real.exp_pos ε), ne_of_gt hden]
      have hsub0 : (1 - Real.exp (-(η * ε))) * (s * a * b) ≤
          max 0 (s * M_t.P i0 * F_t.P f0 - Real.exp ((2 - η) * ε) * (s * M_t.Q i0 * F_t.Q f0)) := by
        rw [hP0, hQ0, hPF0, hQF0]
        apply le_max_of_le_right
        have hexp_id : Real.exp ((2 - η) * ε) / (Real.exp ε * Real.exp ε) = Real.exp (-(η * ε)) := by
          rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
        have heq : s * a * b - Real.exp ((2 - η) * ε) * (s * (a / Real.exp ε) * (b / Real.exp ε)) =
            (1 - Real.exp (-(η * ε))) * (s * a * b) := by
          rw [← hexp_id]; field_simp [ne_of_gt (Real.exp_pos ε)]
        linarith
      linarith
    have hab_ge : δ / 4 ≤ a * b := by
      dsimp [a, b]
      have h2tp_pos : 0 < (2 : ℝ) ^ (t + 1) - 1 := by
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (t + 1) := by
          calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ (2 : ℝ) ^ (t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t]
    have hp0 : 0 ≤ p := (spine_p_bounds hε hδ0 hδ16 hm ht_lt).1
    have hp1 : p ≤ 1 := (spine_p_bounds hε hδ0 hδ16 hm ht_lt).2
    have hP2 : M_t.P i2 = 1 - p := by simp [M_t, spineMech, ternaryMech, i2, p, a]
    have hQ2 : M_t.Q i2 = 1 - p := by simp [M_t, spineMech, ternaryMech, i2, p, a]
    have hnext_ge := ih (by omega) (s * (1 - p)) (mul_nonneg hs0 (by linarith)) (by nlinarith)
    have htel : s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r ≤
        s * (1 - p) - ((2 : ℝ) ^ m - (2 : ℝ) ^ (m - k)) * δ * r := by
      rw [ht_eq, hp_eq]
      have hpow : ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r = a * r + ((2 : ℝ) ^ m - (2 : ℝ) ^ (t + 1)) * δ * r := by
        dsimp [a]; rw [pow_succ]; ring
      have hsp : s - a * r ≤ s * (1 - a * r) := by nlinarith [mul_nonneg (show 0 ≤ a by dsimp [a]; positivity) (le_of_lt hr_pos)]
      linarith
    have hs_ge_tail : s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r ≤ s := by
      have hpow : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have hsub_nn : 0 ≤ ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hδ0)) (le_of_lt hr_pos)
      linarith
    have h0_bound : (1 - Real.exp (-(η * ε))) * (δ / 4) * (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r) ≤
        (1 - Real.exp (-(η * ε))) * (s * a * b) := by
      have h1 : (δ / 4) * (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r) ≤ (δ / 4) * s :=
        mul_le_mul_of_nonneg_left hs_ge_tail (by positivity)
      have h2 : (δ / 4) * s ≤ s * a * b := by
        have := mul_le_mul_of_nonneg_left hab_ge hs0; linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) h1_sub_eta
    have h2_bound : (1 - Real.exp (-(η * ε))) * (k : ℝ) * (δ / 4) * (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r) ≤
        evalHS (Real.exp ((2 - η) * ε)) (buildSpine ε δ hε hδ0 hδ16 m hm k (by omega)) (s * (1 - p)) (s * (1 - p)) := by
      have hcoeff_nn : 0 ≤ (1 - Real.exp (-(η * ε))) * (k : ℝ) * (δ / 4) := by positivity
      exact (mul_le_mul_of_nonneg_left htel hcoeff_nn).trans hnext_ge
    rw [hP2, hQ2]
    have hlhs :
        (1 - Real.exp (-(η * ε))) * ((k + 1 : ℕ) : ℝ) * (δ / 4) * (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r) =
        (1 - Real.exp (-(η * ε))) * (δ / 4) * (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r) +
        (1 - Real.exp (-(η * ε))) * (k : ℝ) * (δ / 4) * (s - ((2 : ℝ) ^ m - (2 : ℝ) ^ t) * δ * r) := by
      push_cast; ring
    rw [hlhs]
    linarith

/-- **Theorem B (Sharp Quantitative Lower Bound Below `2ε` — Solving Regehr et al. Open Problem 2):**
For every `ε > 0`, `η ∈ (0, 1]`, `δ ∈ (0, 1/16]`, and every `m : ℕ` with `2^m * δ ≤ √δ`
(in particular `m = min(k, ⌊(1/2) log₂(1/δ)⌋)`), there exists an explicit adaptive protocol `proto`
of depth `≤ m + 1` using only symmetric 3-outcome mechanisms accepted by `Nat_{L_sym, R_{ε,δ}}` such that:
`((1 - exp(-η ε)) / 8) * m * δ ≤ H_{exp((2 - η) ε)}(P_adapt ‖ Q_adapt)`. -/
theorem nat_filter_lower_bound_below_two {ε η δ : ℝ} (hε : 0 < ε) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hδ0 : 0 < δ) (hδ16 : δ ≤ 1 / 16) (m : ℕ) (hm : (2 : ℝ) ^ m * δ ≤ Real.sqrt δ) :
    ∃ proto : Protocol,
      proto.depth ≤ m + 1 ∧
      proto.IsNatLegal ε δ ∧
      ((1 - Real.exp (-(η * ε))) / 8) * (m : ℝ) * δ ≤
        proto.hockeyStick (Real.exp ((2 - η) * ε)) := by
  let proto := buildSpine ε δ hε hδ0 hδ16 m hm m le_rfl
  refine ⟨proto, buildSpine_depth_le ε δ hε hδ0 hδ16 m hm m le_rfl, ?_, ?_⟩
  · apply buildSpine_legal ε δ hε hδ0 hδ16 m hm m le_rfl []
    · simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, Mech.prodList]
      rw [hockeyStick_id 1 le_rfl]
    · simp only [Nat.sub_self, pow_zero, sub_self, zero_mul, sq, mul_zero, Mech.prodList]
      rw [hockeyStick_id (Real.exp ε) (Real.one_le_exp (le_of_lt hε))]
  · rw [protocol_hockeyStick_eq_evalHS]
    have hge := buildSpine_evalHS_ge ε η δ hε hη0 hη1 hδ0 hδ16 m hm m le_rfl 1 zero_le_one le_rfl
    simp only [Nat.sub_self, pow_zero] at hge
    have hsurv : (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ m - 1) * δ * ((Real.exp ε + 1) / Real.exp ε) := by
      have hsqrt_le : Real.sqrt δ ≤ 1 / 4 := by
        calc Real.sqrt δ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hδ16
          _ = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hA_le : ((2 : ℝ) ^ m - 1) * δ ≤ 1 / 4 := by linarith
      have hA_nn : 0 ≤ ((2 : ℝ) ^ m - 1) * δ := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); nlinarith
      have hrat : (Real.exp ε + 1) / Real.exp ε < 2 := by
        rw [div_lt_iff₀ (Real.exp_pos ε)]; linarith [Real.one_lt_exp_iff.mpr hε]
      have hprod : ((2 : ℝ) ^ m - 1) * δ * ((Real.exp ε + 1) / Real.exp ε) ≤ (1 / 4) * 2 :=
        mul_le_mul hA_le (le_of_lt hrat) (by positivity) (by norm_num)
      linarith
    have h1_sub_eta : 0 ≤ 1 - Real.exp (-(η * ε)) := by
      have : Real.exp (-(η * ε)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have hcoeff_nn : 0 ≤ (1 - Real.exp (-(η * ε))) * (m : ℝ) * (δ / 4) := by positivity
    calc ((1 - Real.exp (-(η * ε))) / 8) * (m : ℝ) * δ
        = (1 - Real.exp (-(η * ε))) * (m : ℝ) * (δ / 4) * (1 / 2) := by ring
      _ ≤ (1 - Real.exp (-(η * ε))) * (m : ℝ) * (δ / 4) *
            (1 - ((2 : ℝ) ^ m - 1) * δ * ((Real.exp ε + 1) / Real.exp ε)) :=
          mul_le_mul_of_nonneg_left hsurv hcoeff_nn
      _ ≤ evalHS (Real.exp ((2 - η) * ε)) proto 1 1 := hge

end DPFilters
