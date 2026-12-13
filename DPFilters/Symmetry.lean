module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import DPFilters.Defs

@[expose] public section
noncomputable section

namespace DPFilters

open scoped BigOperators

lemma hockeyStick_nonneg (M : Mech) (γ : ℝ) : 0 ≤ hockeyStick M γ := by
  unfold hockeyStick
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

lemma hockeyStick_le_one (M : Mech) {γ : ℝ} (hγ : 0 ≤ γ) : hockeyStick M γ ≤ 1 := by
  calc hockeyStick M γ
      = ∑ i : Fin M.n, max 0 (M.P i - γ * M.Q i) := rfl
    _ ≤ ∑ i : Fin M.n, M.P i := by
        apply Finset.sum_le_sum
        intro i _
        apply max_le (M.P_nonneg i)
        linarith [mul_nonneg hγ (M.Q_nonneg i)]
    _ = 1 := M.P_sum

lemma hockeyStick_id (γ : ℝ) (hγ : 1 ≤ γ) : hockeyStick Mech.id γ = 0 := by
  unfold hockeyStick Mech.id
  simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
  exact max_eq_left (by linarith)

/-- Second-difference helper on a single outcome `(p, q)` with `p ≥ 0`, `q ≥ 0`. -/
private lemma second_diff_term {p q r h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hh : 0 < h)
    (hsep : q = 0 ∨ p = r * q ∨ h * q < |p - r * q|) :
    max 0 (p - (r + h) * q) - 2 * max 0 (p - r * q) + max 0 (p - (r - h) * q) =
      if 0 < q ∧ p = r * q then h * q else 0 := by
  rcases hsep with rfl | heq | hgt
  · simp [max_eq_right hp]
    ring
  · subst heq
    rcases eq_or_lt_of_le hq with hq0 | hqpos
    · rw [← hq0]; simp
    · have h1 : r * q - (r + h) * q ≤ 0 := by nlinarith
      have h2 : r * q - r * q = 0 := by ring
      have h3 : 0 ≤ r * q - (r - h) * q := by nlinarith
      rw [max_eq_left h1, h2, max_self, max_eq_right h3, if_pos ⟨hqpos, rfl⟩]
      ring
  · have hneq : ¬ (0 < q ∧ p = r * q) := by
      rintro ⟨hqpos, heq⟩
      rw [heq, sub_self, abs_zero] at hgt
      linarith [mul_pos hh hqpos]
    rw [if_neg hneq]
    by_cases hlt : p - r * q < 0
    · rw [abs_of_neg hlt] at hgt
      have h1 : p - (r + h) * q ≤ 0 := by nlinarith
      have h2 : p - r * q ≤ 0 := le_of_lt hlt
      have h3 : p - (r - h) * q ≤ 0 := by linarith
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3]
      ring
    · push_neg at hlt
      rw [abs_of_nonneg hlt] at hgt
      have h1 : 0 ≤ p - (r + h) * q := by linarith
      have h2 : 0 ≤ p - r * q := hlt
      have h3 : 0 ≤ p - (r - h) * q := by nlinarith
      rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
      ring

/-- Existence of a small positive step `h < r` separating all distinct ratios of `M` and `M.swap` from `r`. -/
private lemma exists_small_step (M : Mech) {r : ℝ} (hr : 0 < r) :
    ∃ h : ℝ, 0 < h ∧ h < r ∧
      (∀ i : Fin M.n, M.Q i = 0 ∨ M.P i = r * M.Q i ∨ h * M.Q i < |M.P i - r * M.Q i|) ∧
      (∀ i : Fin M.n, M.P i = 0 ∨ M.Q i = r * M.P i ∨ h * M.P i < |M.Q i - r * M.P i|) := by
  let S₁ : Finset ℝ :=
    (Finset.univ.filter fun i : Fin M.n => 0 < M.Q i ∧ M.P i ≠ r * M.Q i).image
      (fun i => |M.P i - r * M.Q i| / M.Q i)
  let S₂ : Finset ℝ :=
    (Finset.univ.filter fun i : Fin M.n => 0 < M.P i ∧ M.Q i ≠ r * M.P i).image
      (fun i => |M.Q i - r * M.P i| / M.P i)
  let S : Finset ℝ := insert r (S₁ ∪ S₂)
  have hS_ne : S.Nonempty := ⟨r, Finset.mem_insert_self _ _⟩
  let m : ℝ := S.min' hS_ne
  have hm_pos : 0 < m := by
    have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
    simp only [S, S₁, S₂, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
    rcases hm_mem with hmr | ⟨i, ⟨hq, hne⟩, hmeq⟩ | ⟨i, ⟨hp, hne⟩, hmeq⟩
    · rw [hmr]; exact hr
    · rw [← hmeq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hq
    · rw [← hmeq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) hp
  refine ⟨m / 2, half_pos hm_pos, ?_, ?_, ?_⟩
  · have hm_le_r : m ≤ r := Finset.min'_le S r (Finset.mem_insert_self _ _)
    linarith
  · intro i
    by_cases hq0 : M.Q i = 0
    · exact Or.inl hq0
    · by_cases heq : M.P i = r * M.Q i
      · exact Or.inr (Or.inl heq)
      · right; right
        have hqpos : 0 < M.Q i := lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hq0)
        have hmem : |M.P i - r * M.Q i| / M.Q i ∈ S := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_left
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqpos, heq⟩, rfl⟩
        have hm_le : m ≤ |M.P i - r * M.Q i| / M.Q i := Finset.min'_le S _ hmem
        have hlt : m / 2 < |M.P i - r * M.Q i| / M.Q i := by linarith
        exact (lt_div_iff₀ hqpos).mp hlt
  · intro i
    by_cases hp0 : M.P i = 0
    · exact Or.inl hp0
    · by_cases heq : M.Q i = r * M.P i
      · exact Or.inr (Or.inl heq)
      · right; right
        have hppos : 0 < M.P i := lt_of_le_of_ne (M.P_nonneg i) (Ne.symm hp0)
        have hmem : |M.Q i - r * M.P i| / M.P i ∈ S := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hppos, heq⟩, rfl⟩
        have hm_le : m ≤ |M.Q i - r * M.P i| / M.P i := Finset.min'_le S _ hmem
        have hlt : m / 2 < |M.Q i - r * M.P i| / M.P i := by linarith
        exact (lt_div_iff₀ hppos).mp hlt

/-- **Lemma 1 (Exact PLD Symmetry):** Every symmetric mechanism (`H_γ(P‖Q) = H_γ(Q‖P)` for all `γ > 0`)
satisfies `m_P(r) = r * m_P(r⁻¹)` for every `r > 0`. -/
theorem sym_pld_ratio_balance (M : Mech) (hsym : IsSymmetric M) :
    HasRatioBalance M := by
  intro r hr
  obtain ⟨h, hh, hhr, hsep1, hsep2⟩ := exists_small_step M hr
  have h1 : hockeyStick M (r + h) - 2 * hockeyStick M r + hockeyStick M (r - h) =
      h * ∑ i : Fin M.n, if 0 < M.Q i ∧ M.P i = r * M.Q i then M.Q i else 0 := by
    unfold hockeyStick
    have hsum :
        (∑ i : Fin M.n, max 0 (M.P i - (r + h) * M.Q i)) -
          2 * (∑ i : Fin M.n, max 0 (M.P i - r * M.Q i)) +
          (∑ i : Fin M.n, max 0 (M.P i - (r - h) * M.Q i)) =
        ∑ i : Fin M.n,
          (max 0 (M.P i - (r + h) * M.Q i) - 2 * max 0 (M.P i - r * M.Q i) +
            max 0 (M.P i - (r - h) * M.Q i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_diff_term (M.P_nonneg i) (M.Q_nonneg i) hh (hsep1 i)]
    split_ifs <;> ring
  have h2 : hockeyStick M.swap (r + h) - 2 * hockeyStick M.swap r + hockeyStick M.swap (r - h) =
      h * ∑ i : Fin M.n, if 0 < M.P i ∧ M.Q i = r * M.P i then M.P i else 0 := by
    unfold hockeyStick Mech.swap
    have hsum :
        (∑ i : Fin M.n, max 0 (M.Q i - (r + h) * M.P i)) -
          2 * (∑ i : Fin M.n, max 0 (M.Q i - r * M.P i)) +
          (∑ i : Fin M.n, max 0 (M.Q i - (r - h) * M.P i)) =
        ∑ i : Fin M.n,
          (max 0 (M.Q i - (r + h) * M.P i) - 2 * max 0 (M.Q i - r * M.P i) +
            max 0 (M.Q i - (r - h) * M.P i)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hsum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [second_diff_term (M.Q_nonneg i) (M.P_nonneg i) hh (hsep2 i)]
    split_ifs <;> ring
  have heq_hs :
      hockeyStick M (r + h) - 2 * hockeyStick M r + hockeyStick M (r - h) =
      hockeyStick M.swap (r + h) - 2 * hockeyStick M.swap r + hockeyStick M.swap (r - h) := by
    rw [hsym (r + h) (by linarith), hsym r hr, hsym (r - h) (by linarith)]
  rw [h1, h2] at heq_hs
  have hcancel :
      (∑ i : Fin M.n, if 0 < M.Q i ∧ M.P i = r * M.Q i then M.Q i else 0) =
      (∑ i : Fin M.n, if 0 < M.P i ∧ M.Q i = r * M.P i then M.P i else 0) :=
    mul_left_cancel₀ (ne_of_gt hh) heq_hs
  -- Multiply both sides by `r`
  have hlhs : M.pMassEq r = r * ∑ i : Fin M.n, if 0 < M.Q i ∧ M.P i = r * M.Q i then M.Q i else 0 := by
    unfold Mech.pMassEq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hcond
    · exact hcond.2
    · ring
  have hrhs : M.pMassEq r⁻¹ = ∑ i : Fin M.n, if 0 < M.P i ∧ M.Q i = r * M.P i then M.P i else 0 := by
    unfold Mech.pMassEq
    apply Finset.sum_congr rfl
    intro i _
    have hiff : (0 < M.Q i ∧ M.P i = r⁻¹ * M.Q i) ↔ (0 < M.P i ∧ M.Q i = r * M.P i) := by
      constructor
      · rintro ⟨hq, heq⟩
        have hq' : M.Q i = r * M.P i := by
          rw [heq]; field_simp [ne_of_gt hr]
        refine ⟨?_, hq'⟩
        rw [heq]; exact mul_pos (inv_pos.mpr hr) hq
      · rintro ⟨hp, heq⟩
        have hp' : M.P i = r⁻¹ * M.Q i := by
          rw [heq]; field_simp [ne_of_gt hr]
        refine ⟨?_, hp'⟩
        rw [heq]; exact mul_pos hr hp
    by_cases hc : 0 < M.P i ∧ M.Q i = r * M.P i
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  rw [hlhs, hcancel, ← hrhs]

/-- Exact formula for `H_γ(M₁ ⊗ M₂)` obtained by conditioning on the first mechanism `M₁`. -/
lemma hockeyStick_prod_eq (M₁ M₂ : Mech) {γ : ℝ} (hγ : 0 < γ) :
    hockeyStick (M₁.prod M₂) γ =
      ∑ i : Fin M₁.n,
        if M₁.Q i = 0 then M₁.P i
        else if 0 < M₁.P i then M₁.P i * hockeyStick M₂ (γ * M₁.Q i / M₁.P i)
        else 0 := by
  unfold hockeyStick Mech.prod
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin M₁.n × Fin M₂.n => max 0 (M₁.P p.1 * M₂.P p.2 - γ * (M₁.Q p.1 * M₂.Q p.2)))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hq0 : M₁.Q i = 0
  · rw [if_pos hq0]
    simp_rw [hq0, zero_mul, mul_zero, sub_zero]
    have hnn : ∀ j, 0 ≤ M₁.P i * M₂.P j := fun j => mul_nonneg (M₁.P_nonneg i) (M₂.P_nonneg j)
    simp_rw [max_eq_right (hnn _), ← Finset.mul_sum, M₂.P_sum, mul_one]
  · rw [if_neg hq0]
    by_cases hp0 : 0 < M₁.P i
    · rw [if_pos hp0, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_max_of_nonneg _ _ (le_of_lt hp0), mul_zero]
      congr 1
      field_simp [ne_of_gt hp0]
    · rw [if_neg hp0]
      have hpeq : M₁.P i = 0 := le_antisymm (not_lt.mp hp0) (M₁.P_nonneg i)
      apply Finset.sum_eq_zero
      intro j _
      dsimp only
      rw [hpeq, zero_mul]
      apply max_eq_left
      nlinarith [mul_nonneg (M₁.Q_nonneg i) (M₂.Q_nonneg j)]

/-- Symmetry of product in the order of factors for hockey-stick divergence. -/
lemma hockeyStick_prod_comm (M₁ M₂ : Mech) (γ : ℝ) :
    hockeyStick (M₁.prod M₂) γ = hockeyStick (M₂.prod M₁) γ := by
  unfold hockeyStick Mech.prod
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin M₁.n × Fin M₂.n => max 0 (M₁.P p.1 * M₂.P p.2 - γ * (M₁.Q p.1 * M₂.Q p.2)))]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun p : Fin M₂.n × Fin M₁.n => max 0 (M₂.P p.1 * M₁.P p.2 - γ * (M₂.Q p.1 * M₁.Q p.2)))]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring_nf

lemma hockeyStick_prod_swap_right (M₁ M₂ : Mech) (hsym₂ : IsSymmetric M₂) {γ : ℝ} (hγ : 0 < γ) :
    hockeyStick (M₁.prod M₂) γ = hockeyStick (M₁.prod M₂.swap) γ := by
  rw [hockeyStick_prod_eq M₁ M₂ hγ, hockeyStick_prod_eq M₁ M₂.swap hγ]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hq0 hp0
  · rfl
  · have hqpos : 0 < M₁.Q i := lt_of_le_of_ne (M₁.Q_nonneg i) (Ne.symm hq0)
    rw [hsym₂ _ (div_pos (mul_pos hγ hqpos) hp0)]
  · rfl

lemma prod_swap_eq (M₁ M₂ : Mech) : (M₁.prod M₂).swap = M₁.swap.prod M₂.swap := by
  rfl

lemma isSymmetric_id : IsSymmetric Mech.id := by
  intro γ _
  rfl

lemma isSymmetric_swap {M : Mech} (h : IsSymmetric M) : IsSymmetric M.swap := by
  intro γ hγ
  rw [Mech.swap_swap]
  exact (h γ hγ).symm

lemma isSymmetric_prod {M₁ M₂ : Mech} (h₁ : IsSymmetric M₁) (h₂ : IsSymmetric M₂) :
    IsSymmetric (M₁.prod M₂) := by
  intro γ hγ
  calc hockeyStick (M₁.prod M₂) γ
      = hockeyStick (M₁.prod M₂.swap) γ := hockeyStick_prod_swap_right M₁ M₂ h₂ hγ
    _ = hockeyStick (M₂.swap.prod M₁) γ := hockeyStick_prod_comm _ _ _
    _ = hockeyStick (M₂.swap.prod M₁.swap) γ := hockeyStick_prod_swap_right _ _ h₁ hγ
    _ = hockeyStick (M₁.swap.prod M₂.swap) γ := hockeyStick_prod_comm _ _ _
    _ = hockeyStick (M₁.prod M₂).swap γ := rfl

lemma isSymmetric_prodList {Ms : List Mech} (h : ∀ M ∈ Ms, IsSymmetric M) :
    IsSymmetric (Mech.prodList Ms) := by
  induction Ms with
  | nil => exact isSymmetric_id
  | cons M Ms ih =>
    exact isSymmetric_prod (h M List.mem_cons_self) (ih fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))

lemma hockeyStick_prodList_map_swap {Ms : List Mech} (h : ∀ M ∈ Ms, IsSymmetric M) {γ : ℝ} (hγ : 0 < γ) :
    hockeyStick (Mech.prodList (Ms.map Mech.swap)) γ = hockeyStick (Mech.prodList Ms) γ := by
  have hprod : ∀ Ls : List Mech, Mech.prodList (Ls.map Mech.swap) = (Mech.prodList Ls).swap := by
    intro Ls; induction Ls with
    | nil => rfl
    | cons M rest ih =>
      simp only [List.map_cons, Mech.prodList, ih, prod_swap_eq]
  rw [hprod Ms]
  exact (isSymmetric_prodList h γ hγ).symm

/-- **Lemma 2 (Half-Mass Positivity):** Any mechanism with PLD ratio balance satisfies `Pr_P(LR ≥ 1) ≥ 1/2`. -/
lemma hasRatioBalance_pMassGeOne_ge_half {M : Mech} (hbal : HasRatioBalance M) :
    (1 / 2 : ℝ) ≤ M.pMassGeOne := by
  -- Partition `Fin M.n` into `{Q = 0 ∨ Q ≤ P}` and `{0 < Q ∧ P < Q}`
  let A : Finset (Fin M.n) := Finset.univ.filter fun i => M.Q i = 0 ∨ M.Q i ≤ M.P i
  let B : Finset (Fin M.n) := Finset.univ.filter fun i => 0 < M.Q i ∧ M.P i < M.Q i
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiA hiB
    rcases hiA with hq0 | hle
    · linarith
    · linarith
  have hAB_union : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hq0 : M.Q i = 0
    · exact Or.inl (Or.inl hq0)
    · have hqpos : 0 < M.Q i := lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hq0)
      by_cases hle : M.Q i ≤ M.P i
      · exact Or.inl (Or.inr hle)
      · exact Or.inr ⟨hqpos, lt_of_not_ge hle⟩
  have hsum_split : (∑ i ∈ A, M.P i) + (∑ i ∈ B, M.P i) = 1 := by
    rw [← Finset.sum_union hAB_disj, hAB_union, M.P_sum]
  have hA_eq : M.pMassGeOne = ∑ i ∈ A, M.P i := by
    unfold Mech.pMassGeOne
    rw [Finset.sum_filter]
  -- Group `B` (restricted to `0 < M.P i`) by the finite set of distinct ratios `R ⊆ (0, 1)`
  let Bpos : Finset (Fin M.n) := B.filter fun i => 0 < M.P i
  have hB_eq : ∑ i ∈ B, M.P i = ∑ i ∈ Bpos, M.P i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hiB hiNot
    simp only [Bpos, Finset.mem_filter] at hiNot
    have hp0 : ¬ (0 < M.P i) := fun h => hiNot ⟨hiB, h⟩
    exact le_antisymm (not_lt.mp hp0) (M.P_nonneg i)
  let R : Finset ℝ := Bpos.image (fun i => M.P i / M.Q i)
  have hR_bounds : ∀ r ∈ R, 0 < r ∧ r < 1 := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    simp only [Bpos, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨div_pos hi.2 hi.1.1, (div_lt_one hi.1.1).mpr hi.1.2⟩
  have hB_by_R : ∑ i ∈ Bpos, M.P i = ∑ r ∈ R, M.pMassEq r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr0, hr1⟩ := hR_bounds r hr
    unfold Mech.pMassEq
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Bpos, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hq, _⟩, _⟩, hdiv⟩
      exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
    · rintro ⟨hq, heq⟩
      refine ⟨⟨⟨hq, ?_⟩, ?_⟩, ?_⟩
      · rw [heq]; nlinarith
      · rw [heq]; exact mul_pos hr0 hq
      · rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]
  have hR_le_inv : ∑ r ∈ R, M.pMassEq r ≤ ∑ r ∈ R, M.pMassEq r⁻¹ := by
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hr0, hr1⟩ := hR_bounds r hr
    rw [hbal r hr0]
    have hnn : 0 ≤ M.pMassEq r⁻¹ := by
      unfold Mech.pMassEq
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact M.P_nonneg i; exact le_rfl]
    nlinarith
  let Rinv : Finset ℝ := R.image Inv.inv
  have hinv_eq : ∑ r ∈ R, M.pMassEq r⁻¹ = ∑ s ∈ Rinv, M.pMassEq s := by
    symm
    exact Finset.sum_image (fun a _ b _ hab => inv_injective hab)
  -- Each `s ∈ Rinv` has `1 < s`, so its fiber lies inside `A`
  let A_fib : Finset (Fin M.n) := A.filter fun i => 0 < M.Q i ∧ M.P i / M.Q i ∈ Rinv
  have hRinv_le_A : ∑ s ∈ Rinv, M.pMassEq s ≤ ∑ i ∈ A, M.P i := by
    have hfib : ∑ s ∈ Rinv, M.pMassEq s = ∑ i ∈ A_fib, M.P i := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
        (fun i hi => (Finset.mem_filter.mp hi).2.2)]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hr0, hr1⟩ := hR_bounds r hr
      have hs1 : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
      unfold Mech.pMassEq
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [A_fib, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, ⟨hq, _⟩⟩, hdiv⟩
        exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
      · rintro ⟨hq, heq⟩
        have hdiv : M.P i / M.Q i = r⁻¹ := by
          rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]
        refine ⟨⟨Or.inr (by rw [heq]; nlinarith), ⟨hq, ?_⟩⟩, hdiv⟩
        rw [hdiv]
        exact Finset.mem_image_of_mem _ hr
    rw [hfib]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => M.P_nonneg i)
  have hB_le_A : ∑ i ∈ B, M.P i ≤ ∑ i ∈ A, M.P i := by
    calc ∑ i ∈ B, M.P i = ∑ i ∈ Bpos, M.P i := hB_eq
      _ = ∑ r ∈ R, M.pMassEq r := hB_by_R
      _ ≤ ∑ r ∈ R, M.pMassEq r⁻¹ := hR_le_inv
      _ = ∑ s ∈ Rinv, M.pMassEq s := hinv_eq
      _ ≤ ∑ i ∈ A, M.P i := hRinv_le_A
  rw [hA_eq]
  linarith

/-- **Theorem (Symmetry Half-Mass Positivity for Non-Adaptive Products):**
Any non-adaptive product of symmetric mechanisms satisfies `Pr_P(LR ≥ 1) ≥ 1/2`. -/
theorem sym_prod_ge_one_half (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M) :
    (1 / 2 : ℝ) ≤ (Mech.prodList Ms).pMassGeOne :=
  hasRatioBalance_pMassGeOne_ge_half (sym_pld_ratio_balance _ (isSymmetric_prodList h))

/-- Swapping `P ↔ Q` preserves natural `(ε, δ)`-DP PLD filter legality. -/
lemma isNatLegalFrom_swap {ε δ : ℝ} {acc : List Mech} {proto : Protocol}
    (hacc : ∀ M ∈ acc, IsSymmetric M)
    (hleg : proto.IsNatLegalFrom ε δ acc) :
    proto.swap.IsNatLegalFrom ε δ (acc.map Mech.swap) := by
  induction proto generalizing acc with
  | halt =>
    simp only [Protocol.swap, Protocol.IsNatLegalFrom] at hleg ⊢
    rwa [hockeyStick_prodList_map_swap hacc (Real.exp_pos ε)]
  | query M next ih =>
    rcases hleg with ⟨hsymM, hhs, hnext⟩
    have hacc' : ∀ M' ∈ M :: acc, IsSymmetric M' := by
      intro M' hM'
      rcases List.mem_cons.mp hM' with rfl | hmem
      · exact hsymM
      · exact hacc M' hmem
    refine ⟨isSymmetric_swap hsymM, ?_, ?_⟩
    · simp only [← List.map_cons]
      rwa [hockeyStick_prodList_map_swap hacc' (Real.exp_pos ε)]
    · intro i
      exact ih i hacc' (hnext i)

lemma isNatLegal_swap {ε δ : ℝ} {proto : Protocol}
    (hleg : proto.IsNatLegal ε δ) :
    proto.swap.IsNatLegal ε δ :=
  isNatLegalFrom_swap (by simp) hleg

end DPFilters
