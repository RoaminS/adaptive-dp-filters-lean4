module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import DPFilters.Symmetry

@[expose] public section
noncomputable section

namespace DPFilters

open scoped BigOperators Classical

/-! ## Section 1: Big-Jump Indicators, Truncated Mechanisms, and Log-Likelihood Ratios -/

/-- Outcome `i` of mechanism `M` is a big jump beyond `M_thr` if `Q i = 0` or `|log(P i / Q i)| > M_thr`. -/
def isBig (M : Mech) (M_thr : ℝ) (i : Fin M.n) : Prop :=
  M.Q i = 0 ∨ Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i

/-- Total `P`-probability of big jumps in `M` beyond `M_thr`. -/
def bigProb (M : Mech) (M_thr : ℝ) : ℝ :=
  ∑ i : Fin M.n, if isBig M M_thr i then M.P i else 0

/-- `P`-probability that likelihood ratio strictly exceeds `thr` (including `Q = 0`). -/
def probGt (M : Mech) (thr : ℝ) : ℝ :=
  ∑ i : Fin M.n, if M.Q i = 0 ∨ thr * M.Q i < M.P i then M.P i else 0

/-- Truncated log-likelihood ratio `Z̃_i = log(P i / Q i)` if `i` is not a big jump (and `P i > 0`), else `0`. -/
def truncZ (M : Mech) (M_thr : ℝ) (i : Fin M.n) : ℝ :=
  if ¬ isBig M M_thr i ∧ 0 < M.P i then Real.log (M.P i / M.Q i) else 0

lemma bigProb_nonneg (M : Mech) (M_thr : ℝ) : 0 ≤ bigProb M M_thr := by
  unfold bigProb
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact M.P_nonneg i; exact le_rfl]

lemma bigProb_le_one (M : Mech) (M_thr : ℝ) : bigProb M M_thr ≤ 1 := by
  calc bigProb M M_thr
      ≤ ∑ i : Fin M.n, M.P i := by
        apply Finset.sum_le_sum; intro i _
        split_ifs <;> [exact le_rfl; exact M.P_nonneg i]
    _ = 1 := M.P_sum

lemma truncZ_abs_le (M : Mech) {M_thr : ℝ} (hM : 0 ≤ M_thr) (i : Fin M.n) :
    |truncZ M M_thr i| ≤ M_thr := by
  unfold truncZ
  split_ifs with hc
  · rcases hc with ⟨hnb, hp⟩
    unfold isBig at hnb
    push_neg at hnb
    rcases hnb with ⟨hqne, hle1, hle2⟩
    have hq : 0 < M.Q i := lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hqne)
    rw [abs_le]
    constructor
    · rw [← Real.log_exp (-M_thr)]
      apply Real.log_le_log (Real.exp_pos _)
      rw [le_div_iff₀ hq, Real.exp_neg]
      have hexp : 0 < Real.exp M_thr := Real.exp_pos M_thr
      calc (Real.exp M_thr)⁻¹ * M.Q i
          ≤ (Real.exp M_thr)⁻¹ * (Real.exp M_thr * M.P i) :=
            mul_le_mul_of_nonneg_left hle2 (le_of_lt (inv_pos.mpr hexp))
        _ = M.P i := by field_simp [ne_of_gt hexp]
    · rw [← Real.log_exp M_thr]
      apply Real.log_le_log (div_pos hp hq)
      exact (div_le_iff₀ hq).mpr hle1
  · simp [hM]

lemma truncZ_le (M : Mech) {M_thr : ℝ} (hM : 0 ≤ M_thr) (i : Fin M.n) :
    truncZ M M_thr i ≤ M_thr :=
  (le_abs_self _).trans (truncZ_abs_le M hM i)

/-- Every ratio-balanced mechanism preserves `m_P(r) = r * m_P(r⁻¹)` under `Mech.prod`. -/
lemma hasRatioBalance_prod {M₁ M₂ : Mech} (h₁ : HasRatioBalance M₁) (h₂ : HasRatioBalance M₂) :
    HasRatioBalance (M₁.prod M₂) := by
  intro r hr
  -- Express `pMassEq` of `M₁.prod M₂` by grouping on the finite set of active positive ratios of `M₁`
  have hprod_eq : ∀ s : ℝ, 0 < s →
      (M₁.prod M₂).pMassEq s =
        ∑ r₁ ∈ (Finset.univ.filter fun i : Fin M₁.n => 0 < M₁.P i ∧ 0 < M₁.Q i).image
          (fun i => M₁.P i / M₁.Q i), M₁.pMassEq r₁ * M₂.pMassEq (s / r₁) := by
    intro s hs
    let R₁ : Finset ℝ :=
      (Finset.univ.filter fun i : Fin M₁.n => 0 < M₁.P i ∧ 0 < M₁.Q i).image
        (fun i => M₁.P i / M₁.Q i)
    unfold Mech.pMassEq Mech.prod
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin M₁.n × Fin M₂.n =>
      if 0 < M₁.Q p.1 * M₂.Q p.2 ∧ M₁.P p.1 * M₂.P p.2 = s * (M₁.Q p.1 * M₂.Q p.2)
      then M₁.P p.1 * M₂.P p.2 else 0)]
    rw [Fintype.sum_prod_type]
    -- Restrict outer sum to `i` with `0 < M₁.P i ∧ 0 < M₁.Q i`
    let I₁ : Finset (Fin M₁.n) := Finset.univ.filter fun i => 0 < M₁.P i ∧ 0 < M₁.Q i
    have houter :
        (∑ i : Fin M₁.n, ∑ j : Fin M₂.n,
          if 0 < M₁.Q i * M₂.Q j ∧ M₁.P i * M₂.P j = s * (M₁.Q i * M₂.Q j)
          then M₁.P i * M₂.P j else 0) =
        ∑ i ∈ I₁, M₁.P i * M₂.pMassEq (s / (M₁.P i / M₁.Q i)) := by
      rw [← Finset.sum_subset (Finset.subset_univ I₁)]
      · apply Finset.sum_congr rfl
        intro i hi
        simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨hp1, hq1⟩ := hi
        unfold Mech.pMassEq
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hiff :
            (0 < M₁.Q i * M₂.Q j ∧ M₁.P i * M₂.P j = s * (M₁.Q i * M₂.Q j)) ↔
            (0 < M₂.Q j ∧ M₂.P j = s / (M₁.P i / M₁.Q i) * M₂.Q j) := by
          constructor
          · rintro ⟨hq12, heq⟩
            have hq2 : 0 < M₂.Q j := by
              by_contra h
              have hq20 : M₂.Q j = 0 := le_antisymm (not_lt.mp h) (M₂.Q_nonneg j)
              rw [hq20, mul_zero] at hq12; exact lt_irrefl 0 hq12
            refine ⟨hq2, ?_⟩
            field_simp [ne_of_gt hp1, ne_of_gt hq1]
            linarith
          · rintro ⟨hq2, heq⟩
            refine ⟨mul_pos hq1 hq2, ?_⟩
            rw [heq]
            field_simp [ne_of_gt hp1, ne_of_gt hq1]
        by_cases hc : 0 < M₂.Q j ∧ M₂.P j = s / (M₁.P i / M₁.Q i) * M₂.Q j
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc, mul_zero]
      · intro i _ hiNot
        apply Finset.sum_eq_zero
        intro j _
        split_ifs with hc
        · exfalso; apply hiNot
          simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]
          have hq1 : 0 < M₁.Q i := by
            by_contra h
            have h0 : M₁.Q i = 0 := le_antisymm (not_lt.mp h) (M₁.Q_nonneg i)
            rw [h0, zero_mul] at hc; exact lt_irrefl 0 hc.1
          have hp1 : 0 < M₁.P i := by
            by_contra h
            have h0 : M₁.P i = 0 := le_antisymm (not_lt.mp h) (M₁.P_nonneg i)
            rw [h0, zero_mul] at hc
            linarith [mul_pos hs hc.1]
          exact ⟨hp1, hq1⟩
        · rfl
    rw [houter]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M₁.P i / M₁.Q i)
      (fun i hi => Finset.mem_image_of_mem _ hi)]
    apply Finset.sum_congr rfl
    intro r₁ hr₁
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hr₁
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
    have hr1pos : 0 < M₁.P i₀ / M₁.Q i₀ := div_pos hi₀.1 hi₀.2
    have hfib : (∑ i ∈ I₁.filter (fun i => M₁.P i / M₁.Q i = M₁.P i₀ / M₁.Q i₀),
        M₁.P i * M₂.pMassEq (s / (M₁.P i / M₁.Q i))) =
        (∑ i ∈ I₁.filter (fun i => M₁.P i / M₁.Q i = M₁.P i₀ / M₁.Q i₀), M₁.P i) *
          M₂.pMassEq (s / (M₁.P i₀ / M₁.Q i₀)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib]
    congr 1
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hq⟩, hdiv⟩
      exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
    · rintro ⟨hq, heq⟩
      refine ⟨⟨?_, hq⟩, ?_⟩
      · rw [heq]; exact mul_pos hr1pos hq
      · rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]
  -- Now compare `r` and `r⁻¹` using `r₁ ↦ r₁⁻¹` on the symmetrized ratio set `R₁ ∪ R₁⁻¹`
  let R₁ : Finset ℝ :=
    (Finset.univ.filter fun i : Fin M₁.n => 0 < M₁.P i ∧ 0 < M₁.Q i).image
      (fun i => M₁.P i / M₁.Q i)
  let R : Finset ℝ := R₁ ∪ R₁.image Inv.inv
  have hR_pos : ∀ x ∈ R, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact div_pos hi.1 hi.2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact inv_pos.mpr (div_pos hi.1 hi.2)
  have hzero_out : ∀ x ∈ R, x ∉ R₁ → M₁.pMassEq x = 0 := by
    intro x hx hnot
    unfold Mech.pMassEq
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hc
    · by_cases hp0 : M₁.P i = 0
      · exact hp0
      · exfalso; apply hnot
        have hppos : 0 < M₁.P i := lt_of_le_of_ne (M₁.P_nonneg i) (Ne.symm hp0)
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hppos, hc.1⟩, ?_⟩
        rw [hc.2, mul_div_cancel_right₀ _ (ne_of_gt hc.1)]
    · rfl
  have hsum_R : ∀ s : ℝ, 0 < s →
      (M₁.prod M₂).pMassEq s = ∑ r₁ ∈ R, M₁.pMassEq r₁ * M₂.pMassEq (s / r₁) := by
    intro s hs
    rw [hprod_eq s hs]
    apply Finset.sum_subset Finset.subset_union_left
    intro x hx hnot
    rw [hzero_out x hx hnot, zero_mul]
  rw [hsum_R r hr, hsum_R r⁻¹ (inv_pos.mpr hr), Finset.mul_sum]
  have hR_inv_eq : R.image Inv.inv = R := by
    ext x
    simp only [R, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
      · rw [inv_inv]; exact Or.inl hz
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨x⁻¹, Or.inr ⟨x, hx, rfl⟩, inv_inv x⟩
      · exact ⟨y, Or.inl hy, rfl⟩
  conv_lhs => rw [← hR_inv_eq]
  rw [Finset.sum_image (fun a _ b _ hab => inv_injective hab)]
  apply Finset.sum_congr rfl
  intro r₁ hr₁
  have hr1 : 0 < r₁ := hR_pos r₁ hr₁
  have h1' : M₁.pMassEq r₁⁻¹ = r₁⁻¹ * M₁.pMassEq r₁ := by
    have := h₁ r₁⁻¹ (inv_pos.mpr hr1)
    rwa [inv_inv] at this
  have h2' : M₂.pMassEq (r / r₁⁻¹) = (r * r₁) * M₂.pMassEq (r⁻¹ / r₁) := by
    have hrr : r / r₁⁻¹ = r * r₁ := by rw [div_inv_eq_mul]
    have hinv : (r * r₁)⁻¹ = r⁻¹ / r₁ := by field_simp [ne_of_gt hr, ne_of_gt hr1]
    rw [hrr, h₂ (r * r₁) (mul_pos hr hr1), hinv]
  rw [h1', h2']
  field_simp [ne_of_gt hr1]

lemma hasRatioBalance_id : HasRatioBalance Mech.id :=
  sym_pld_ratio_balance _ isSymmetric_id

lemma hasRatioBalance_prodList {Ms : List Mech} (h : ∀ M ∈ Ms, HasRatioBalance M) :
    HasRatioBalance (Mech.prodList Ms) := by
  induction Ms with
  | nil => exact hasRatioBalance_id
  | cons M Ms ih =>
    exact hasRatioBalance_prod (h M List.mem_cons_self)
      (ih fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))

/-! ## Section 2: Lemma 3 (Big-Jump Bound for Independent Symmetric Mechanisms) -/

/-- Conditioning a symmetric mechanism on the non-big-jump event `¬ isBig M M_thr i`
preserves both total probability (after dividing by `1 - bigProb`) and `HasRatioBalance`. -/
private lemma cond_nonbig_Q_sum {M : Mech} (hbal : HasRatioBalance M) (M_thr : ℝ) :
    (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.Q i else 0) = 1 - bigProb M M_thr := by
  -- Show `∑_{¬isBig} Q i = ∑_{¬isBig} P i = 1 - bigProb`
  have hP_nonbig : (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.P i else 0) = 1 - bigProb M M_thr := by
    unfold bigProb
    have hadd : (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.P i else 0) +
        (∑ i : Fin M.n, if isBig M M_thr i then M.P i else 0) = ∑ i : Fin M.n, M.P i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; by_cases h : isBig M M_thr i <;> simp [h]
    linarith [M.P_sum]
  rw [← hP_nonbig]
  -- On `¬ isBig M M_thr i`, we have `0 < Q i`, `0 < P i` (since `e^M * P >= Q > 0`), and `P/Q ∈ [e^{-M}, e^M]`.
  let G : Finset (Fin M.n) := Finset.univ.filter fun i => ¬ isBig M M_thr i
  have hG_pos : ∀ i ∈ G, 0 < M.P i ∧ 0 < M.Q i := by
    intro i hi
    have hi' : ¬ isBig M M_thr i := (Finset.mem_filter.mp hi).2
    unfold isBig at hi'
    push_neg at hi'
    have hq : 0 < M.Q i := lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hi'.1)
    have hp : 0 < M.P i := by
      by_contra h
      have hp0 : M.P i = 0 := le_antisymm (not_lt.mp h) (M.P_nonneg i)
      rw [hp0, mul_zero] at hi'; linarith
    exact ⟨hp, hq⟩
  let R : Finset ℝ := G.image (fun i => M.P i / M.Q i)
  let Rsym : Finset ℝ := R ∪ R.image Inv.inv
  have hRsym_bounds : ∀ r ∈ Rsym, 0 < r ∧ Real.exp (-M_thr) ≤ r ∧ r ≤ Real.exp M_thr := by
    intro r hr
    have hInR : ∀ x ∈ R, 0 < x ∧ Real.exp (-M_thr) ≤ x ∧ x ≤ Real.exp M_thr := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hp, hq⟩ := hG_pos i hi
      have hi' : ¬ isBig M M_thr i := (Finset.mem_filter.mp hi).2
      unfold isBig at hi'
      push_neg at hi'
      refine ⟨div_pos hp hq, ?_, (div_le_iff₀ hq).mpr hi'.2.1⟩
      rw [le_div_iff₀ hq, Real.exp_neg]
      have hexp : 0 < Real.exp M_thr := Real.exp_pos M_thr
      calc (Real.exp M_thr)⁻¹ * M.Q i ≤ (Real.exp M_thr)⁻¹ * (Real.exp M_thr * M.P i) :=
              mul_le_mul_of_nonneg_left hi'.2.2 (le_of_lt (inv_pos.mpr hexp))
        _ = M.P i := by field_simp [ne_of_gt hexp]
    rcases Finset.mem_union.mp hr with h | h
    · exact hInR r h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hx0, hxlo, hxhi⟩ := hInR x hx
      refine ⟨inv_pos.mpr hx0, ?_, ?_⟩
      · rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos M_thr) hx0).mpr hxhi
      · rw [← inv_inv (Real.exp M_thr), ← Real.exp_neg]
        exact (inv_le_inv₀ hx0 (Real.exp_pos _)).mpr hxlo
  have hQ_eq : (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.Q i else 0) =
      ∑ r ∈ Rsym, r⁻¹ * M.pMassEq r := by
    rw [← Finset.sum_filter]
    change ∑ i ∈ G, M.Q i = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
      (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr0, hrlo, hrhi⟩ := hRsym_bounds r hr
    unfold Mech.pMassEq
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hset : G.filter (fun i => M.P i / M.Q i = r) =
        Finset.univ.filter (fun i => 0 < M.Q i ∧ M.P i = r * M.Q i) := by
      ext i
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hnb, hdiv⟩
        obtain ⟨_, hq⟩ := hG_pos i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩)
        exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
      · rintro ⟨hq, heq⟩
        refine ⟨?_, by rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]⟩
        unfold isBig; push_neg
        refine ⟨ne_of_gt hq, ?_, ?_⟩
        · rw [heq]; exact mul_le_mul_of_nonneg_right hrhi (le_of_lt hq)
        · rw [heq]
          have h1 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) ≤ Real.exp M_thr * (r * M.Q i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrlo (le_of_lt hq)) (le_of_lt (Real.exp_pos _))
          have h2 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) = M.Q i := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          linarith
    rw [hset]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [hi.2]; field_simp [ne_of_gt hr0]
  have hP_eq : (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.P i else 0) =
      ∑ r ∈ Rsym, M.pMassEq r := by
    rw [← Finset.sum_filter]
    change ∑ i ∈ G, M.P i = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
      (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr0, hrlo, hrhi⟩ := hRsym_bounds r hr
    unfold Mech.pMassEq
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hnb, hdiv⟩
      obtain ⟨_, hq⟩ := hG_pos i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩)
      exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
    · rintro ⟨hq, heq⟩
      refine ⟨?_, by rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]⟩
      unfold isBig; push_neg
      refine ⟨ne_of_gt hq, ?_, ?_⟩
      · rw [heq]; exact mul_le_mul_of_nonneg_right hrhi (le_of_lt hq)
      · rw [heq]
        have h1 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) ≤ Real.exp M_thr * (r * M.Q i) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrlo (le_of_lt hq)) (le_of_lt (Real.exp_pos _))
        have h2 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) = M.Q i := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
  rw [hQ_eq, hP_eq]
  have hRsym_inv : Rsym.image Inv.inv = Rsym := by
    ext x; simp only [Rsym, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
      · rw [inv_inv]; exact Or.inl hz
    · rintro (hx | ⟨y, hy, rfl⟩)
      · exact ⟨x⁻¹, Or.inr ⟨x, hx, rfl⟩, inv_inv x⟩
      · exact ⟨y, Or.inl hy, rfl⟩
  conv_rhs => rw [← hRsym_inv]
  rw [Finset.sum_image (fun a _ b _ hab => inv_injective hab)]
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr0, _, _⟩ := hRsym_bounds r hr
  have := hbal r hr0
  field_simp [ne_of_gt hr0] at this ⊢
  linarith

/-- Normalized mechanism `M` conditioned on `¬ isBig M M_thr`, when `bigProb M M_thr < 1`. -/
def condNonBig (M : Mech) (M_thr : ℝ) (hbal : HasRatioBalance M)
    (hlt : bigProb M M_thr < 1) : Mech where
  n := M.n
  P := fun i => (if ¬ isBig M M_thr i then M.P i else 0) / (1 - bigProb M M_thr)
  Q := fun i => (if ¬ isBig M M_thr i then M.Q i else 0) / (1 - bigProb M M_thr)
  P_nonneg := fun i => div_nonneg (by by_cases h : ¬ isBig M M_thr i <;> simp [h, M.P_nonneg i]) (by linarith)
  Q_nonneg := fun i => div_nonneg (by by_cases h : ¬ isBig M M_thr i <;> simp [h, M.Q_nonneg i]) (by linarith)
  P_sum := by
    rw [← Finset.sum_div]
    have hnum : (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.P i else 0) = 1 - bigProb M M_thr := by
      unfold bigProb
      have hadd : (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.P i else 0) +
          (∑ i : Fin M.n, if isBig M M_thr i then M.P i else 0) = ∑ i : Fin M.n, M.P i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; by_cases h : isBig M M_thr i <;> simp [h]
      linarith [M.P_sum]
    rw [hnum, div_self (by linarith)]
  Q_sum := by
    rw [← Finset.sum_div, cond_nonbig_Q_sum hbal M_thr, div_self (by linarith)]

lemma hasRatioBalance_condNonBig (M : Mech) (M_thr : ℝ) (hbal : HasRatioBalance M)
    (hlt : bigProb M M_thr < 1) :
    HasRatioBalance (condNonBig M M_thr hbal hlt) := by
  intro r hr
  have hden : 0 < 1 - bigProb M M_thr := by linarith
  by_cases hrange : Real.exp (-M_thr) ≤ r ∧ r ≤ Real.exp M_thr
  · have heq_s : ∀ s : ℝ, 0 < s → Real.exp (-M_thr) ≤ s → s ≤ Real.exp M_thr →
        (condNonBig M M_thr hbal hlt).pMassEq s = M.pMassEq s / (1 - bigProb M M_thr) := by
      intro s hs hslo hshi
      unfold Mech.pMassEq condNonBig
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hnb : ¬ isBig M M_thr i
      · simp only [if_pos hnb]
        have hiff : (0 < M.Q i / (1 - bigProb M M_thr) ∧
            M.P i / (1 - bigProb M M_thr) = s * (M.Q i / (1 - bigProb M M_thr))) ↔
            (0 < M.Q i ∧ M.P i = s * M.Q i) := by
          constructor
          · rintro ⟨hqd, heqd⟩
            refine ⟨(div_pos_iff_of_pos_right hden).mp hqd, ?_⟩
            rw [← mul_div_assoc] at heqd
            exact (div_left_inj' (ne_of_gt hden)).mp heqd
          · rintro ⟨hq, heq⟩
            refine ⟨div_pos hq hden, ?_⟩
            rw [← mul_div_assoc, heq]
        by_cases hc : 0 < M.Q i ∧ M.P i = s * M.Q i
        · rw [if_pos (hiff.mpr hc), if_pos hc]
        · rw [if_neg (mt hiff.mp hc), if_neg hc, zero_div]
      · simp only [if_neg hnb, zero_div, lt_self_iff_false, false_and, ↓reduceIte]
        symm
        split_ifs with hc
        · exfalso; apply hnb
          unfold isBig; push_neg
          refine ⟨ne_of_gt hc.1, ?_, ?_⟩
          · rw [hc.2]; exact mul_le_mul_of_nonneg_right hshi (le_of_lt hc.1)
          · rw [hc.2]
            have h1 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) ≤ Real.exp M_thr * (s * M.Q i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hslo (le_of_lt hc.1)) (le_of_lt (Real.exp_pos _))
            have h2 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) = M.Q i := by
              rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
            linarith
        · exact zero_div _
    have hinv_lo : Real.exp (-M_thr) ≤ r⁻¹ := by
      rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos M_thr) hr).mpr hrange.2
    have hinv_hi : r⁻¹ ≤ Real.exp M_thr := by
      rw [← inv_inv (Real.exp M_thr), ← Real.exp_neg]
      exact (inv_le_inv₀ hr (Real.exp_pos _)).mpr hrange.1
    rw [heq_s r hr hrange.1 hrange.2, heq_s r⁻¹ (inv_pos.mpr hr) hinv_lo hinv_hi, hbal r hr]
    ring
  · -- Outside `[e^{-M}, e^M]`, both `pMassEq r` and `pMassEq r⁻¹` are `0`
    have hzero_s : ∀ s : ℝ, 0 < s → ¬ (Real.exp (-M_thr) ≤ s ∧ s ≤ Real.exp M_thr) →
        (condNonBig M M_thr hbal hlt).pMassEq s = 0 := by
      intro s hs hout
      unfold Mech.pMassEq condNonBig
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hc
      · by_cases hnb : ¬ isBig M M_thr i
        · simp only [if_pos hnb] at hc
          have hq : 0 < M.Q i := (div_pos_iff_of_pos_right hden).mp hc.1
          have heq : M.P i = s * M.Q i := by
            rw [← mul_div_assoc] at hc; exact (div_left_inj' (ne_of_gt hden)).mp hc.2
          exfalso; apply hout
          unfold isBig at hnb; push_neg at hnb
          constructor
          · rw [Real.exp_neg]
            have h1 : M.Q i ≤ Real.exp M_thr * (s * M.Q i) := by rw [← heq]; exact hnb.2.2
            have h2 : 1 ≤ Real.exp M_thr * s := by nlinarith
            have := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.mpr (Real.exp_pos M_thr)))
            rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos M_thr)), one_mul] at this
          · have h1 : s * M.Q i ≤ Real.exp M_thr * M.Q i := by rw [← heq]; exact hnb.2.1
            nlinarith
        · simp only [if_neg hnb, zero_div]
      · rfl
    have hout_inv : ¬ (Real.exp (-M_thr) ≤ r⁻¹ ∧ r⁻¹ ≤ Real.exp M_thr) := by
      intro ⟨h1, h2⟩; apply hrange; constructor
      · rw [Real.exp_neg, ← inv_inv r]
        exact (inv_le_inv₀ (Real.exp_pos M_thr) (inv_pos.mpr hr)).mpr h2
      · rw [← inv_inv r, ← inv_inv (Real.exp M_thr), ← Real.exp_neg]
        exact (inv_le_inv₀ (inv_pos.mpr hr) (Real.exp_pos (-M_thr))).mpr h1
    rw [hzero_s r hr hrange, hzero_s r⁻¹ (inv_pos.mpr hr) hout_inv, mul_zero]

/-- On a single ratio-balanced mechanism `M` with `M_thr ≥ 0`, at least half the big-jump mass
lies on the positive side `LR > e^{M_thr}`. -/
private lemma big_pos_ge_half_bigProb {M : Mech} (hbal : HasRatioBalance M)
    {M_thr : ℝ} (hM : 0 ≤ M_thr) :
    (1 / 2 : ℝ) * bigProb M M_thr ≤ probGt M (Real.exp M_thr) := by
  -- Partition `isBig` into positive big jumps `Q = 0 ∨ e^M Q < P` and negative big jumps `0 < Q ∧ e^M P < Q`
  let Bpos : Finset (Fin M.n) := Finset.univ.filter fun i => M.Q i = 0 ∨ Real.exp M_thr * M.Q i < M.P i
  let Bneg : Finset (Fin M.n) := Finset.univ.filter fun i => 0 < M.Q i ∧ Real.exp M_thr * M.P i < M.Q i
  have hdisj : Disjoint Bpos Bneg := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Bpos, Bneg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with hq0 | hgt
    · linarith
    · have he1 : 1 ≤ Real.exp M_thr := Real.one_le_exp hM
      have : Real.exp M_thr * M.P i < Real.exp M_thr * (Real.exp M_thr * M.Q i) := by
        nlinarith [M.P_nonneg i, h2.1]
      nlinarith [M.P_nonneg i, h2.1, mul_le_mul_of_nonneg_right he1 (le_of_lt h2.1)]
  have hunion : Bpos ∪ Bneg = Finset.univ.filter (isBig M M_thr) := by
    ext i
    simp only [Bpos, Bneg, isBig, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((hq0 | hgt) | ⟨_, hlt⟩)
      · exact Or.inl hq0
      · exact Or.inr (Or.inl hgt)
      · exact Or.inr (Or.inr hlt)
    · rintro (hq0 | hgt | hlt)
      · exact Or.inl (Or.inl hq0)
      · exact Or.inl (Or.inr hgt)
      · by_cases hq0' : M.Q i = 0
        · exact Or.inl (Or.inl hq0')
        · exact Or.inr ⟨lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hq0'), hlt⟩
  have hsplit : probGt M (Real.exp M_thr) + (∑ i ∈ Bneg, M.P i) = bigProb M M_thr := by
    unfold probGt bigProb
    rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_union hdisj, hunion]
  -- Bound `∑_{Bneg} P i ≤ ∑_{Bpos} P i` via ratio balance, just like `hasRatioBalance_pMassGeOne_ge_half`
  let BnegP : Finset (Fin M.n) := Bneg.filter fun i => 0 < M.P i
  have hBneg_eq : ∑ i ∈ Bneg, M.P i = ∑ i ∈ BnegP, M.P i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hnot
    simp only [BnegP, Finset.mem_filter] at hnot
    exact le_antisymm (not_lt.mp fun hp => hnot ⟨hi, hp⟩) (M.P_nonneg i)
  let R : Finset ℝ := BnegP.image (fun i => M.P i / M.Q i)
  have hR_b : ∀ r ∈ R, 0 < r ∧ r < Real.exp (-M_thr) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    simp only [BnegP, Bneg, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨div_pos hi.2 hi.1.1, ?_⟩
    rw [div_lt_iff₀ hi.1.1, Real.exp_neg]
    have hexp : 0 < Real.exp M_thr := Real.exp_pos M_thr
    calc M.P i = (Real.exp M_thr)⁻¹ * (Real.exp M_thr * M.P i) := by field_simp [ne_of_gt hexp]
      _ < (Real.exp M_thr)⁻¹ * M.Q i := mul_lt_mul_of_pos_left hi.1.2 (inv_pos.mpr hexp)
  have hneg_le_pos : ∑ i ∈ Bneg, M.P i ≤ probGt M (Real.exp M_thr) := by
    rw [hBneg_eq]
    have hfib1 : ∑ i ∈ BnegP, M.P i = ∑ r ∈ R, M.pMassEq r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
        (fun i hi => Finset.mem_image_of_mem _ hi)]
      apply Finset.sum_congr rfl
      intro r hr
      obtain ⟨hr0, hrh⟩ := hR_b r hr
      unfold Mech.pMassEq
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i; simp only [BnegP, Bneg, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨hq, _⟩, _⟩, hdiv⟩; exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
      · rintro ⟨hq, heq⟩
        refine ⟨⟨⟨hq, ?_⟩, by rw [heq]; exact mul_pos hr0 hq⟩, by rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]⟩
        rw [heq]
        have h1 : Real.exp M_thr * (r * M.Q i) < Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hrh hq) (Real.exp_pos _)
        have h2 : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) = M.Q i := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
    have hle1 : ∑ r ∈ R, M.pMassEq r ≤ ∑ r ∈ R, M.pMassEq r⁻¹ := by
      apply Finset.sum_le_sum; intro r hr
      obtain ⟨hr0, hrh⟩ := hR_b r hr
      have hr1 : r ≤ 1 := le_of_lt (hrh.trans_le (Real.exp_le_one_iff.mpr (by linarith)))
      rw [hbal r hr0]
      have hnn : 0 ≤ M.pMassEq r⁻¹ := by
        unfold Mech.pMassEq; exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact M.P_nonneg i; exact le_rfl]
      nlinarith
    let Rinv : Finset ℝ := R.image Inv.inv
    have hinv_eq : ∑ r ∈ R, M.pMassEq r⁻¹ = ∑ s ∈ Rinv, M.pMassEq s := by
      symm; exact Finset.sum_image (fun a _ b _ hab => inv_injective hab)
    let Bpos_fib : Finset (Fin M.n) := Bpos.filter fun i => 0 < M.Q i ∧ M.P i / M.Q i ∈ Rinv
    have hfib2 : ∑ s ∈ Rinv, M.pMassEq s = ∑ i ∈ Bpos_fib, M.P i := by
      symm
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
        (fun i hi => (Finset.mem_filter.mp hi).2.2)]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hr0, hrh⟩ := hR_b r hr
      have hgtM : Real.exp M_thr < r⁻¹ := by
        rw [← inv_inv (Real.exp M_thr), ← Real.exp_neg]
        exact (inv_lt_inv₀ (Real.exp_pos _) hr0).mpr hrh
      unfold Mech.pMassEq; rw [← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i; simp only [Bpos_fib, Bpos, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, ⟨hq, _⟩⟩, hdiv⟩; exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
      · rintro ⟨hq, heq⟩
        have hdiv : M.P i / M.Q i = r⁻¹ := by rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]
        refine ⟨⟨Or.inr (by rw [heq]; exact mul_lt_mul_of_pos_right hgtM hq), ⟨hq, ?_⟩⟩, hdiv⟩
        rw [hdiv]; exact Finset.mem_image_of_mem _ hr
    calc ∑ i ∈ BnegP, M.P i = ∑ r ∈ R, M.pMassEq r := hfib1
      _ ≤ ∑ r ∈ R, M.pMassEq r⁻¹ := hle1
      _ = ∑ s ∈ Rinv, M.pMassEq s := hinv_eq
      _ = ∑ i ∈ Bpos_fib, M.P i := hfib2
      _ ≤ ∑ i ∈ Bpos, M.P i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun i _ _ => M.P_nonneg i)
      _ = probGt M (Real.exp M_thr) := by unfold probGt; rw [Finset.sum_filter]
  linarith

/-- Clean product-index sum reduction avoiding `Fin.fintype (A.prod B).n` instance mismatch. -/
private lemma sum_prod_mech (A B : Mech) (f : Fin A.n → Fin B.n → ℝ) :
    (∑ k : Fin (A.prod B).n, f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) =
      ∑ i : Fin A.n, ∑ j : Fin B.n, f i j := by
  change (∑ k : Fin (A.n * B.n), f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) = _
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin A.n × Fin B.n => f p.1 p.2), Fintype.sum_prod_type]

private lemma sum_prod_mech_pq (A B : Mech) (g : ℝ → ℝ → ℝ) :
    (∑ k : Fin (A.prod B).n, g ((A.prod B).P k) ((A.prod B).Q k)) =
      ∑ i : Fin A.n, ∑ j : Fin B.n, g (A.P i * B.P j) (A.Q i * B.Q j) :=
  sum_prod_mech A B (fun i j => g (A.P i * B.P j) (A.Q i * B.Q j))

/-- Helper: `probGt` of a product `A ⊗ B` is symmetric in `A` and `B`, and associative. -/
private lemma probGt_prod_comm (A B : Mech) (thr : ℝ) :
    probGt (A.prod B) thr = probGt (B.prod A) thr := by
  unfold probGt
  rw [sum_prod_mech_pq A B (fun p q => if q = 0 ∨ thr * q < p then p else 0),
      sum_prod_mech_pq B A (fun p q => if q = 0 ∨ thr * q < p then p else 0), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  simp only [mul_comm]

private lemma probGt_prod_assoc (A B C : Mech) (thr : ℝ) :
    probGt (A.prod (B.prod C)) thr = probGt ((A.prod B).prod C) thr := by
  unfold probGt
  have hL :
      (∑ k : Fin (A.prod (B.prod C)).n,
        if (A.prod (B.prod C)).Q k = 0 ∨ thr * (A.prod (B.prod C)).Q k < (A.prod (B.prod C)).P k
        then (A.prod (B.prod C)).P k else 0) =
      ∑ i : Fin A.n, ∑ j : Fin B.n, ∑ k : Fin C.n,
        if A.Q i * (B.Q j * C.Q k) = 0 ∨ thr * (A.Q i * (B.Q j * C.Q k)) < A.P i * (B.P j * C.P k)
        then A.P i * (B.P j * C.P k) else 0 := by
    rw [sum_prod_mech_pq A (B.prod C) (fun p q => if q = 0 ∨ thr * q < p then p else 0)]
    apply Finset.sum_congr rfl; intro i _
    exact sum_prod_mech_pq B C (fun p q => if A.Q i * q = 0 ∨ thr * (A.Q i * q) < A.P i * p then A.P i * p else 0)
  have hR :
      (∑ k : Fin ((A.prod B).prod C).n,
        if ((A.prod B).prod C).Q k = 0 ∨ thr * ((A.prod B).prod C).Q k < ((A.prod B).prod C).P k
        then ((A.prod B).prod C).P k else 0) =
      ∑ i : Fin A.n, ∑ j : Fin B.n, ∑ k : Fin C.n,
        if (A.Q i * B.Q j) * C.Q k = 0 ∨ thr * ((A.Q i * B.Q j) * C.Q k) < (A.P i * B.P j) * C.P k
        then (A.P i * B.P j) * C.P k else 0 := by
    rw [sum_prod_mech_pq (A.prod B) C (fun p q => if q = 0 ∨ thr * q < p then p else 0)]
    exact sum_prod_mech_pq A B (fun p q => ∑ k : Fin C.n,
      if q * C.Q k = 0 ∨ thr * (q * C.Q k) < p * C.P k then p * C.P k else 0)
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  simp only [mul_assoc]

private lemma probGt_prod_swap_left (A B C : Mech) (thr : ℝ) :
    probGt ((A.prod B).prod C) thr = probGt ((B.prod A).prod C) thr := by
  rw [← probGt_prod_assoc, ← probGt_prod_assoc]
  have expand : ∀ X Y : Mech,
      probGt (X.prod (Y.prod C)) thr =
      ∑ i : Fin X.n, ∑ j : Fin Y.n, ∑ k : Fin C.n,
        if X.Q i * (Y.Q j * C.Q k) = 0 ∨ thr * (X.Q i * (Y.Q j * C.Q k)) < X.P i * (Y.P j * C.P k)
        then X.P i * (Y.P j * C.P k) else 0 := by
    intro X Y; unfold probGt
    rw [sum_prod_mech_pq X (Y.prod C) (fun p q => if q = 0 ∨ thr * q < p then p else 0)]
    apply Finset.sum_congr rfl; intro i _
    exact sum_prod_mech_pq Y C (fun p q => if X.Q i * q = 0 ∨ thr * (X.Q i * q) < X.P i * p then X.P i * p else 0)
  rw [expand A B, expand B A, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro k _
  have h1 : A.Q i * (B.Q j * C.Q k) = B.Q j * (A.Q i * C.Q k) := by ring
  have h2 : A.P i * (B.P j * C.P k) = B.P j * (A.P i * C.P k) := by ring
  rw [h1, h2]

/-- Structural induction proving Lemma 3 (`1 - ∏(1 - bigProb) ≤ 4 * probGt`). -/
private lemma big_jump_aux {M_thr : ℝ} (hM : 0 ≤ M_thr) :
    ∀ (Ms : List Mech) (pre : Mech),
      HasRatioBalance pre →
      (∀ M ∈ Ms, IsSymmetric M) →
      1 - (Ms.map fun M => 1 - bigProb M M_thr).prod ≤
        4 * probGt (pre.prod (Mech.prodList Ms)) (Real.exp M_thr)
  | [], pre, _, _ => by
      simp only [List.map_nil, List.prod_nil, sub_self, Mech.prodList]
      have hnn : 0 ≤ probGt (pre.prod Mech.id) (Real.exp M_thr) := by
        unfold probGt; exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (pre.prod Mech.id).P_nonneg i; exact le_rfl]
      linarith
  | M :: rest, pre, hpre, hMs => by
      have hsymM : IsSymmetric M := hMs M List.mem_cons_self
      have hbalM : HasRatioBalance M := sym_pld_ratio_balance M hsymM
      have hrest : ∀ N ∈ rest, IsSymmetric N := fun N hN => hMs N (List.mem_cons_of_mem _ hN)
      have hbalRest : HasRatioBalance (Mech.prodList rest) :=
        hasRatioBalance_prodList fun N hN => sym_pld_ratio_balance N (hrest N hN)
      -- Move `M` to the front: `pre ⊗ (M ⊗ prodList rest)` has same `probGt` as `M ⊗ (pre ⊗ prodList rest)`
      let tail : Mech := pre.prod (Mech.prodList rest)
      have hbalTail : HasRatioBalance tail := hasRatioBalance_prod hpre hbalRest
      have hreord : probGt (pre.prod (Mech.prodList (M :: rest))) (Real.exp M_thr) =
          probGt (M.prod tail) (Real.exp M_thr) := by
        simp only [Mech.prodList, tail]
        rw [probGt_prod_assoc, probGt_prod_swap_left pre M, ← probGt_prod_assoc]
      rw [hreord]
      -- Split `probGt (M.prod tail)` into `i ∈ isBig` and `i ∉ isBig`
      have hsplit : probGt (M.prod tail) (Real.exp M_thr) =
          (∑ i : Fin M.n, if isBig M M_thr i then
            ∑ j : Fin tail.n,
              if M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
              then M.P i * tail.P j else 0 else 0) +
          (∑ i : Fin M.n, if ¬ isBig M M_thr i then
            ∑ j : Fin tail.n,
              if M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
              then M.P i * tail.P j else 0 else 0) := by
        unfold probGt
        rw [sum_prod_mech_pq M tail (fun p q => if q = 0 ∨ Real.exp M_thr * q < p then p else 0),
            ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; by_cases h : isBig M M_thr i <;> simp [h]
      -- Lower bound part 1 (`isBig`): `≥ (1/4) * bigProb M M_thr`
      have hpart1 : (1 / 4 : ℝ) * bigProb M M_thr ≤
          ∑ i : Fin M.n, if isBig M M_thr i then
            ∑ j : Fin tail.n,
              if M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
              then M.P i * tail.P j else 0 else 0 := by
        have h1 : probGt M (Real.exp M_thr) * tail.pMassGeOne ≤
            ∑ i : Fin M.n, if isBig M M_thr i then
              ∑ j : Fin tail.n,
                if M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
                then M.P i * tail.P j else 0 else 0 := by
          unfold probGt Mech.pMassGeOne
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum; intro i _
          split_ifs with hgt hbig
          · rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro j _
            split_ifs with hge hprod
            · exact le_rfl
            · by_cases htp0 : tail.P j = 0
              · simp [htp0]
              · exfalso; apply hprod
                have htp : 0 < tail.P j := lt_of_le_of_ne (tail.P_nonneg j) (Ne.symm htp0)
                rcases hgt with hmq0 | hmgt
                · exact Or.inl (by rw [hmq0, zero_mul])
                · rcases hge with htq0 | htle
                  · exact Or.inl (by rw [htq0, mul_zero])
                  · right
                    by_cases htq0' : tail.Q j = 0
                    · exfalso; exact hprod (Or.inl (by rw [htq0', mul_zero]))
                    · have htq : 0 < tail.Q j := lt_of_le_of_ne (tail.Q_nonneg j) (Ne.symm htq0')
                      calc Real.exp M_thr * (M.Q i * tail.Q j)
                          = (Real.exp M_thr * M.Q i) * tail.Q j := by ring
                        _ < M.P i * tail.Q j := mul_lt_mul_of_pos_right hmgt htq
                        _ ≤ M.P i * tail.P j := mul_le_mul_of_nonneg_left htle (M.P_nonneg i)
            · rw [mul_zero]; exact mul_nonneg (M.P_nonneg i) (tail.P_nonneg j)
            · rw [mul_zero]
          · exfalso; apply hbig
            rcases hgt with hq0 | hgt'
            · exact Or.inl hq0
            · exact Or.inr (Or.inl hgt')
          · rw [zero_mul]
            exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact mul_nonneg (M.P_nonneg i) (tail.P_nonneg j); exact le_rfl]
          · rw [zero_mul]
        have htail_half : (1 / 2 : ℝ) ≤ tail.pMassGeOne := hasRatioBalance_pMassGeOne_ge_half hbalTail
        have hM_half : (1 / 2 : ℝ) * bigProb M M_thr ≤ probGt M (Real.exp M_thr) :=
          big_pos_ge_half_bigProb hbalM hM
        have hbp_nn : 0 ≤ bigProb M M_thr := bigProb_nonneg M M_thr
        have hgt_nn : 0 ≤ probGt M (Real.exp M_thr) := by
          unfold probGt; exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact M.P_nonneg i; exact le_rfl]
        nlinarith
      -- Lower bound part 2 (`¬ isBig`)
      by_cases hlt : bigProb M M_thr < 1
      · let M' : Mech := condNonBig M M_thr hbalM hlt
        have hbalM' : HasRatioBalance M' := hasRatioBalance_condNonBig M M_thr hbalM hlt
        have hden : 0 < 1 - bigProb M M_thr := by linarith
        have hpart2_eq :
            (∑ i : Fin M.n, if ¬ isBig M M_thr i then
              ∑ j : Fin tail.n,
                if M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
                then M.P i * tail.P j else 0 else 0) =
            (1 - bigProb M M_thr) * probGt (M'.prod tail) (Real.exp M_thr) := by
          unfold probGt
          rw [sum_prod_mech_pq M' tail (fun p q => if q = 0 ∨ Real.exp M_thr * q < p then p else 0),
              Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          by_cases hnb : ¬ isBig M M_thr i
          · rw [if_pos hnb, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            simp only [M', condNonBig, if_pos hnb]
            have hiff :
                (M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j) ↔
                (M.Q i / (1 - bigProb M M_thr) * tail.Q j = 0 ∨
                  Real.exp M_thr * (M.Q i / (1 - bigProb M M_thr) * tail.Q j) <
                    M.P i / (1 - bigProb M M_thr) * tail.P j) := by
              have hne : 1 - bigProb M M_thr ≠ 0 := ne_of_gt hden
              constructor
              · rintro (h0 | hlt')
                · left; rw [div_mul_eq_mul_div, h0, zero_div]
                · right
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc]
                  exact div_lt_div_of_pos_right hlt' hden
              · rintro (h0 | hlt')
                · left; rw [div_mul_eq_mul_div, div_eq_zero_iff] at h0; exact h0.resolve_right hne
                · right
                  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc] at hlt'
                  exact (div_lt_div_iff_of_pos_right hden).mp hlt'
            by_cases hc : M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
            · rw [if_pos hc, if_pos (hiff.mp hc)]
              field_simp [ne_of_gt hden]
            · rw [if_neg hc, if_neg (mt hiff.mpr hc), mul_zero]
          · rw [if_neg hnb, Finset.mul_sum]
            symm; apply Finset.sum_eq_zero; intro j _
            simp only [M', condNonBig, if_neg hnb, zero_div, zero_mul, mul_zero, ite_self]
        have hreord2 : probGt (M'.prod tail) (Real.exp M_thr) =
            probGt ((pre.prod M').prod (Mech.prodList rest)) (Real.exp M_thr) := by
          simp only [tail]
          rw [probGt_prod_assoc, probGt_prod_swap_left M' pre]
        have hih := big_jump_aux hM rest (pre.prod M') (hasRatioBalance_prod hpre hbalM') hrest
        rw [hsplit, hpart2_eq, hreord2]
        simp only [List.map_cons, List.prod_cons]
        nlinarith
      · have hbeq : bigProb M M_thr = 1 := le_antisymm (bigProb_le_one M M_thr) (not_lt.mp hlt)
        have hpart2_nn : 0 ≤ ∑ i : Fin M.n, if ¬ isBig M M_thr i then
            ∑ j : Fin tail.n,
              if M.Q i * tail.Q j = 0 ∨ Real.exp M_thr * (M.Q i * tail.Q j) < M.P i * tail.P j
              then M.P i * tail.P j else 0 else 0 :=
          Finset.sum_nonneg fun i _ => by
            by_cases hnb : ¬ isBig M M_thr i
            · rw [if_pos hnb]
              exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact mul_nonneg (M.P_nonneg i) (tail.P_nonneg j); exact le_rfl]
            · rw [if_neg hnb]
        simp only [List.map_cons, List.prod_cons, hbeq, sub_self, zero_mul, sub_zero]
        rw [hbeq] at hpart1
        linarith

private lemma one_sub_exp_neg_sum_le_one_sub_prod :
    ∀ (bs : List ℝ), (∀ b ∈ bs, 0 ≤ b ∧ b ≤ 1) →
      1 - Real.exp (-bs.sum) ≤ 1 - (bs.map fun b => 1 - b).prod
  | [], _ => by simp
  | b :: bs, h => by
      have hb : 0 ≤ b ∧ b ≤ 1 := h b List.mem_cons_self
      have hbs : ∀ x ∈ bs, 0 ≤ x ∧ x ≤ 1 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      have ih := one_sub_exp_neg_sum_le_one_sub_prod bs hbs
      have h1 : 1 - b ≤ Real.exp (-b) := by
        have := Real.add_one_le_exp (-b); linarith
      have hprod_nn : 0 ≤ (bs.map fun x => 1 - x).prod :=
        List.prod_nonneg fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          linarith [(hbs x hx).2]
      have hle_exp : (bs.map fun x => 1 - x).prod ≤ Real.exp (-bs.sum) := by linarith
      simp only [List.sum_cons, List.map_cons, List.prod_cons, neg_add, Real.exp_add]
      have hstep : (1 - b) * (bs.map fun x => 1 - x).prod ≤ Real.exp (-b) * Real.exp (-bs.sum) :=
        mul_le_mul h1 hle_exp hprod_nn (le_of_lt (Real.exp_pos _))
      linarith

private lemma probGt_le_hockeyStick_div (N : Mech) {ε M_thr : ℝ} (hlt : ε < M_thr) :
    (1 - Real.exp (ε - M_thr)) * probGt N (Real.exp M_thr) ≤ hockeyStick N (Real.exp ε) := by
  unfold probGt hockeyStick
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hc_pos : 0 < 1 - Real.exp (ε - M_thr) := by
    have : Real.exp (ε - M_thr) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  split_ifs with hgt
  · rcases hgt with hq0 | hgt'
    · rw [hq0, mul_zero, sub_zero, max_eq_right (N.P_nonneg i)]
      have : Real.exp (ε - M_thr) > 0 := Real.exp_pos _
      nlinarith [N.P_nonneg i]
    · apply le_max_of_le_right
      have hstep : Real.exp ε * N.Q i ≤ Real.exp (ε - M_thr) * N.P i := by
        calc Real.exp ε * N.Q i
            = Real.exp (ε - M_thr) * (Real.exp M_thr * N.Q i) := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (ε - M_thr) * N.P i :=
                mul_le_mul_of_nonneg_left (le_of_lt hgt') (le_of_lt (Real.exp_pos _))
      linarith
  · rw [mul_zero]; exact le_max_left _ _

/-- **Lemma 3 (Big-Jump Sum Bound):** Along any legal symmetric list `Ms` with `4q ≤ 1/2`,
`∑_{M ∈ Ms} bigProb M M_thr ≤ 8q`. -/
lemma big_jump_sum_le {ε M_thr δ : ℝ} (hε : 0 < ε) (hlt : ε < M_thr)
    (Ms : List Mech) (hMs : ∀ M ∈ Ms, IsSymmetric M)
    (hleg : hockeyStick (Mech.prodList Ms) (Real.exp ε) ≤ δ)
    (hq_small : 4 * (δ / (1 - Real.exp (ε - M_thr))) ≤ 1 / 2) :
    (Ms.map fun M => bigProb M M_thr).sum ≤ 8 * (δ / (1 - Real.exp (ε - M_thr))) := by
  set q := δ / (1 - Real.exp (ε - M_thr))
  have hc_pos : 0 < 1 - Real.exp (ε - M_thr) := by
    have : Real.exp (ε - M_thr) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hM : 0 ≤ M_thr := by linarith
  have hbj := big_jump_aux hM Ms Mech.id hasRatioBalance_id hMs
  -- `Mech.id.prod N` has the same `probGt` as `N`
  have hid_eq : probGt (Mech.id.prod (Mech.prodList Ms)) (Real.exp M_thr) =
      probGt (Mech.prodList Ms) (Real.exp M_thr) := by
    unfold probGt
    rw [sum_prod_mech_pq Mech.id (Mech.prodList Ms) (fun p q => if q = 0 ∨ Real.exp M_thr * q < p then p else 0)]
    change (∑ _ : Fin 1, ∑ j : Fin (Mech.prodList Ms).n,
      if 1 * (Mech.prodList Ms).Q j = 0 ∨ Real.exp M_thr * (1 * (Mech.prodList Ms).Q j) < 1 * (Mech.prodList Ms).P j
      then 1 * (Mech.prodList Ms).P j else 0) = _
    simp
  rw [hid_eq] at hbj
  have hpgt : probGt (Mech.prodList Ms) (Real.exp M_thr) ≤ q := by
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact (probGt_le_hockeyStick_div _ hlt).trans hleg
  have h1 : 1 - Real.exp (-(Ms.map fun M => bigProb M M_thr).sum) ≤ 4 * q := by
    have hmap := one_sub_exp_neg_sum_le_one_sub_prod (Ms.map fun M => bigProb M M_thr) (by
      intro b hb
      obtain ⟨M, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨bigProb_nonneg M M_thr, bigProb_le_one M M_thr⟩)
    rw [List.map_map] at hmap
    exact hmap.trans (hbj.trans (by linarith))
  have hexp_ge : 1 - 4 * q ≤ Real.exp (-(Ms.map fun M => bigProb M M_thr).sum) := by linarith
  -- Show `Real.exp (-8 * q) ≤ 1 - 4 * q` using `1 + 8q ≤ exp(8q)` and `(1 - 4q)(1 + 8q) ≥ 1` on `4q ∈ [0, 1/2]`
  have hq_nn : 0 ≤ q := by
    have hδ_nn : 0 ≤ δ := (hockeyStick_nonneg _ _).trans hleg
    exact div_nonneg hδ_nn (le_of_lt hc_pos)
  have hlow : Real.exp (-(8 * q)) ≤ 1 - 4 * q := by
    rw [Real.exp_neg]
    have hexp8 : 1 + 8 * q ≤ Real.exp (8 * q) := by linarith [Real.add_one_le_exp (8 * q)]
    have hprod1 : 1 ≤ (1 - 4 * q) * (1 + 8 * q) := by nlinarith
    have hprod2 : 1 ≤ (1 - 4 * q) * Real.exp (8 * q) :=
      hprod1.trans (mul_le_mul_of_nonneg_left hexp8 (by linarith))
    have hpos : 0 < Real.exp (8 * q) := Real.exp_pos _
    calc (Real.exp (8 * q))⁻¹ = 1 * (Real.exp (8 * q))⁻¹ := (one_mul _).symm
      _ ≤ ((1 - 4 * q) * Real.exp (8 * q)) * (Real.exp (8 * q))⁻¹ :=
            mul_le_mul_of_nonneg_right hprod2 (le_of_lt (inv_pos.mpr hpos))
      _ = 1 - 4 * q := by field_simp [ne_of_gt hpos]
  have hfin : Real.exp (-(8 * q)) ≤ Real.exp (-(Ms.map fun M => bigProb M M_thr).sum) :=
    hlow.trans hexp_ge
  have hneg := Real.exp_le_exp.mp hfin
  linarith

/-! ## Section 3: Truncated Mechanisms and Lemma 4 (Truncation Monotonicity) -/

/-- The truncated mechanism `M.trunc M_thr` replaces every big-jump outcome `i ∈ B_M` with ratio `1`
(`Q'(i) = P(i)`), keeping `P` unchanged and preserving exact ratio balance. -/
def truncMech (M : Mech) (M_thr : ℝ) (hbal : HasRatioBalance M) : Mech where
  n := M.n
  P := M.P
  Q := fun i => if isBig M M_thr i then M.P i else M.Q i
  P_nonneg := M.P_nonneg
  Q_nonneg := fun i => by split_ifs <;> [exact M.P_nonneg i; exact M.Q_nonneg i]
  P_sum := M.P_sum
  Q_sum := by
    have hsplit :
        (∑ i : Fin M.n, if isBig M M_thr i then M.P i else M.Q i) =
        (∑ i : Fin M.n, if isBig M M_thr i then M.P i else 0) +
        (∑ i : Fin M.n, if ¬ isBig M M_thr i then M.Q i else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; by_cases h : isBig M M_thr i <;> simp [h]
    rw [hsplit, cond_nonbig_Q_sum hbal M_thr]
    unfold bigProb; ring

lemma hasRatioBalance_truncMech (M : Mech) {M_thr : ℝ} (hM : 0 ≤ M_thr) (hbal : HasRatioBalance M) :
    HasRatioBalance (truncMech M M_thr hbal) := by
  intro r hr
  by_cases hr1 : r = 1
  · subst hr1; simp
  · by_cases hrange : Real.exp (-M_thr) ≤ r ∧ r ≤ Real.exp M_thr
    · have heq_s : ∀ s : ℝ, 0 < s → s ≠ 1 → Real.exp (-M_thr) ≤ s → s ≤ Real.exp M_thr →
          (truncMech M M_thr hbal).pMassEq s = M.pMassEq s := by
        intro s hs hs1 hslo hshi
        unfold Mech.pMassEq truncMech
        apply Finset.sum_congr rfl; intro i _
        by_cases hbig : isBig M M_thr i
        · simp only [if_pos hbig]
          have h1 : ¬ (0 < M.P i ∧ M.P i = s * M.P i) := by
            rintro ⟨hp, heq⟩; exact hs1 (by nlinarith)
          have h2 : ¬ (0 < M.Q i ∧ M.P i = s * M.Q i) := by
            rintro ⟨hq, heq⟩
            have hnb : ¬ isBig M M_thr i := by
              unfold isBig; push_neg
              refine ⟨ne_of_gt hq, ?_, ?_⟩
              · rw [heq]; exact mul_le_mul_of_nonneg_right hshi (le_of_lt hq)
              · rw [heq]
                have hA : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) ≤ Real.exp M_thr * (s * M.Q i) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hslo (le_of_lt hq)) (le_of_lt (Real.exp_pos _))
                have hB : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) = M.Q i := by
                  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
                linarith
            exact hnb hbig
          rw [if_neg h1, if_neg h2]
        · simp only [if_neg hbig]
      have hinv1 : r⁻¹ ≠ 1 := fun h => hr1 (by rw [← inv_inv r, h, inv_one])
      have hinv_lo : Real.exp (-M_thr) ≤ r⁻¹ := by
        rw [Real.exp_neg]; exact (inv_le_inv₀ (Real.exp_pos M_thr) hr).mpr hrange.2
      have hinv_hi : r⁻¹ ≤ Real.exp M_thr := by
        rw [← inv_inv (Real.exp M_thr), ← Real.exp_neg]
        exact (inv_le_inv₀ hr (Real.exp_pos _)).mpr hrange.1
      rw [heq_s r hr hr1 hrange.1 hrange.2, heq_s r⁻¹ (inv_pos.mpr hr) hinv1 hinv_lo hinv_hi, hbal r hr]
    · have hzero_s : ∀ s : ℝ, 0 < s → s ≠ 1 → ¬ (Real.exp (-M_thr) ≤ s ∧ s ≤ Real.exp M_thr) →
          (truncMech M M_thr hbal).pMassEq s = 0 := by
        intro s hs hs1 hout
        unfold Mech.pMassEq truncMech
        apply Finset.sum_eq_zero; intro i _
        by_cases hbig : isBig M M_thr i
        · simp only [if_pos hbig]
          rw [if_neg (by rintro ⟨hp, heq⟩; exact hs1 (by nlinarith))]
        · simp only [if_neg hbig]
          rw [if_neg]
          rintro ⟨hq, heq⟩; apply hout
          unfold isBig at hbig; push_neg at hbig
          constructor
          · rw [Real.exp_neg]
            have h1 : M.Q i ≤ Real.exp M_thr * (s * M.Q i) := by rw [← heq]; exact hbig.2.2
            have h2 : 1 ≤ Real.exp M_thr * s := by nlinarith
            have := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.mpr (Real.exp_pos M_thr)))
            rwa [mul_one, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.exp_pos M_thr)), one_mul] at this
          · have h1 : s * M.Q i ≤ Real.exp M_thr * M.Q i := by rw [← heq]; exact hbig.2.1
            nlinarith
      have hinv1 : r⁻¹ ≠ 1 := fun h => hr1 (by rw [← inv_inv r, h, inv_one])
      have hout_inv : ¬ (Real.exp (-M_thr) ≤ r⁻¹ ∧ r⁻¹ ≤ Real.exp M_thr) := by
        intro ⟨h1, h2⟩; apply hrange; constructor
        · rw [Real.exp_neg, ← inv_inv r]
          exact (inv_le_inv₀ (Real.exp_pos M_thr) (inv_pos.mpr hr)).mpr h2
        · rw [← inv_inv r, ← inv_inv (Real.exp M_thr), ← Real.exp_neg]
          exact (inv_le_inv₀ (inv_pos.mpr hr) (Real.exp_pos (-M_thr))).mpr h1
      rw [hzero_s r hr hr1 hrange, hzero_s r⁻¹ (inv_pos.mpr hr) hinv1 hout_inv, mul_zero]

/-- Single-mechanism truncation decreases `hockeyStick _ γ` for ALL `γ > 0`. -/
lemma hockeyStick_truncMech_le (M : Mech) {M_thr : ℝ} (hM : 0 ≤ M_thr) (hbal : HasRatioBalance M)
    {γ : ℝ} (hγ : 0 < γ) :
    hockeyStick (truncMech M M_thr hbal) γ ≤ hockeyStick M γ := by
  by_cases hγ1 : 1 ≤ γ
  · simp only [hockeyStick, truncMech]
    apply Finset.sum_le_sum; intro i _
    by_cases hbig : isBig M M_thr i
    · rw [if_pos hbig]
      have hle0 : M.P i - γ * M.P i ≤ 0 := by nlinarith [M.P_nonneg i]
      rw [max_eq_left hle0]
      exact le_max_left _ _
    · rw [if_neg hbig]
  · push_neg at hγ1
    -- Split both sums into `¬ isBig`, `Q = 0`, and finite `isBig` (`0 < Q ∧ (P > e^M Q ∨ Q > e^M P)`)
    have hsplit : ∀ f : Fin M.n → ℝ,
        (∑ i : Fin M.n, f i) =
        (∑ i : Fin M.n, if ¬ isBig M M_thr i then f i else 0) +
        (∑ i : Fin M.n, if M.Q i = 0 then f i else 0) +
        (∑ i : Fin M.n, if 0 < M.Q i ∧ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i) then f i else 0) := by
      intro f
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      by_cases hq0 : M.Q i = 0
      · have hb : isBig M M_thr i := Or.inl hq0
        simp [hb, hq0]
      · have hqpos : 0 < M.Q i := lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hq0)
        by_cases hbig : isBig M M_thr i
        · have hdisj : Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i := by
            rcases hbig with h | h | h
            · exact absurd h hq0
            · exact Or.inl h
            · exact Or.inr h
          simp [hbig, hq0, hqpos, hdisj]
        · have hnd : ¬ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i) := by
            intro h; apply hbig; exact Or.inr h
          simp [hbig, hq0, hnd]
    change (∑ i : Fin M.n, max 0 ((truncMech M M_thr hbal).P i - γ * (truncMech M M_thr hbal).Q i)) ≤
        ∑ i : Fin M.n, max 0 (M.P i - γ * M.Q i)
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    -- Part 1 (`¬ isBig`): identical
    have hp1 : (∑ i : Fin M.n, if ¬ isBig M M_thr i then max 0 ((truncMech M M_thr hbal).P i - γ * (truncMech M M_thr hbal).Q i) else 0) =
        (∑ i : Fin M.n, if ¬ isBig M M_thr i then max 0 (M.P i - γ * M.Q i) else 0) := by
      apply Finset.sum_congr rfl; intro i _
      by_cases h : ¬ isBig M M_thr i
      · simp [truncMech, h]
      · simp [h]
    -- Part 2 (`Q = 0`): `(1 - γ) P i ≤ P i`
    have hp2 : (∑ i : Fin M.n, if M.Q i = 0 then max 0 ((truncMech M M_thr hbal).P i - γ * (truncMech M M_thr hbal).Q i) else 0) ≤
        (∑ i : Fin M.n, if M.Q i = 0 then max 0 (M.P i - γ * M.Q i) else 0) := by
      apply Finset.sum_le_sum; intro i _
      split_ifs with hq0
      · have hb : isBig M M_thr i := Or.inl hq0
        simp only [truncMech, if_pos hb, hq0, mul_zero, sub_zero, max_eq_right (M.P_nonneg i)]
        apply max_le (M.P_nonneg i)
        nlinarith [M.P_nonneg i]
      · exact le_rfl
    -- Part 3 (finite `isBig`): pair every ratio `r > e^M` with `r⁻¹ < e^{-M}`
    have hp3 :
        (∑ i : Fin M.n, if 0 < M.Q i ∧ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i)
          then max 0 ((truncMech M M_thr hbal).P i - γ * (truncMech M M_thr hbal).Q i) else 0) ≤
        (∑ i : Fin M.n, if 0 < M.Q i ∧ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i)
          then max 0 (M.P i - γ * M.Q i) else 0) := by
      -- On the LHS, every term is `(1 - γ) * M.P i` (for `0 < M.P i`); on the RHS, `max 0 (M.P i - γ * M.Q i) ≥ M.P i - γ * M.Q i`!
      -- WAIT A SECOND!! Look at how simple that is:
      -- `∑_{finite isBig} (P i - γ * Q i) = (∑_{finite isBig} P i) - γ * (∑_{finite isBig} Q i)`
      -- AND by `cond_nonbig_Q_sum`, `∑_{isBig} Q i = ∑_{isBig} P i`!
      -- Wait: on `Q = 0`, `Q i = 0`, while on `P = 0, Q > 0`, `P i = 0` and `Q i > 0`!
      -- Careful: if `M.P i = 0` and `M.Q i > 0`, `max 0 (0 - γ Q i) = 0 > -γ Q i`!
      -- So restrict to `0 < M.P i`! On `{0 < P ∧ 0 < Q ∧ (e^M Q < P ∨ e^M P < Q)}`,
      -- `∑ P i = ∑ Q i` by ratio balance (`r ↔ r⁻¹`)!
      -- THEN `∑ (1 - γ) P i = ∑ P i - γ ∑ Q i = ∑ (P i - γ Q i) ≤ ∑ max 0 (P i - γ Q i)`!!
      -- OH!! MY!! GOD!! THAT'S 5 LINES WITHOUT EVEN PAIRING `max`!!
      let F : Finset (Fin M.n) := Finset.univ.filter fun i =>
        0 < M.P i ∧ 0 < M.Q i ∧ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i)
      have hLHS :
          (∑ i : Fin M.n, if 0 < M.Q i ∧ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i)
            then max 0 ((truncMech M M_thr hbal).P i - γ * (truncMech M M_thr hbal).Q i) else 0) =
          ∑ i ∈ F, (1 - γ) * M.P i := by
        rw [← Finset.sum_filter]
        symm
        apply Finset.sum_subset_zero_on_sdiff
        · intro i hi; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
        · intro i hi
          simp only [Finset.mem_sdiff, F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hp0 : M.P i = 0 := le_antisymm (not_lt.mp fun hp => hi.2 ⟨hp, hi.1⟩) (M.P_nonneg i)
          have hb : isBig M M_thr i := Or.inr hi.1.2
          simp [truncMech, hb, hp0]
        · intro i hi
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hb : isBig M M_thr i := Or.inr hi.2.2
          simp only [truncMech, if_pos hb]
          rw [show M.P i - γ * M.P i = (1 - γ) * M.P i by ring, max_eq_right (mul_nonneg (by linarith) (M.P_nonneg i))]
      have hPQ_F : ∑ i ∈ F, M.Q i = ∑ i ∈ F, M.P i := by
        let R : Finset ℝ := F.image (fun i => M.P i / M.Q i)
        let Rsym : Finset ℝ := R ∪ R.image Inv.inv
        have hRsym_b : ∀ r ∈ Rsym, 0 < r ∧ (Real.exp M_thr < r ∨ r < Real.exp (-M_thr)) := by
          have hInR : ∀ x ∈ R, 0 < x ∧ (Real.exp M_thr < x ∨ x < Real.exp (-M_thr)) := by
            intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨div_pos hi.1 hi.2.1, ?_⟩
            rcases hi.2.2 with h1 | h2
            · exact Or.inl ((lt_div_iff₀ hi.2.1).mpr h1)
            · right; rw [div_lt_iff₀ hi.2.1, Real.exp_neg]
              have hexp := Real.exp_pos M_thr
              calc M.P i = (Real.exp M_thr)⁻¹ * (Real.exp M_thr * M.P i) := by field_simp [ne_of_gt hexp]
                _ < (Real.exp M_thr)⁻¹ * M.Q i := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hexp)
          intro r hr; rcases Finset.mem_union.mp hr with h | h
          · exact hInR r h
          · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
            obtain ⟨hx0, hxout⟩ := hInR x hx
            refine ⟨inv_pos.mpr hx0, ?_⟩
            rcases hxout with h1 | h2
            · right; rw [Real.exp_neg]; exact (inv_lt_inv₀ hx0 (Real.exp_pos _)).mpr h1
            · left; rw [← inv_inv (Real.exp M_thr), ← Real.exp_neg]
              exact (inv_lt_inv₀ (Real.exp_pos _) hx0).mpr h2
        have hfib_eq : ∀ r ∈ Rsym, F.filter (fun i => M.P i / M.Q i = r) =
            Finset.univ.filter (fun i => 0 < M.Q i ∧ M.P i = r * M.Q i) := by
          intro r hr; obtain ⟨hr0, hrout⟩ := hRsym_b r hr
          ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨_, hq, _⟩, hdiv⟩; exact ⟨hq, (div_eq_iff (ne_of_gt hq)).mp hdiv⟩
          · rintro ⟨hq, heq⟩
            refine ⟨⟨by rw [heq]; exact mul_pos hr0 hq, hq, ?_⟩, by rw [heq, mul_div_cancel_right₀ _ (ne_of_gt hq)]⟩
            rcases hrout with h1 | h2
            · left; rw [heq]; exact mul_lt_mul_of_pos_right h1 hq
            · right; rw [heq]
              have hA : Real.exp M_thr * (r * M.Q i) < Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h2 hq) (Real.exp_pos _)
              have hB : Real.exp M_thr * (Real.exp (-M_thr) * M.Q i) = M.Q i := by
                rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
              linarith
        have hQ_F : ∑ i ∈ F, M.Q i = ∑ r ∈ Rsym, r⁻¹ * M.pMassEq r := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
            (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]
          apply Finset.sum_congr rfl; intro r hr
          obtain ⟨hr0, _⟩ := hRsym_b r hr
          unfold Mech.pMassEq; rw [← Finset.sum_filter, Finset.mul_sum, hfib_eq r hr]
          apply Finset.sum_congr rfl; intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [hi.2]; field_simp [ne_of_gt hr0]
        have hP_F : ∑ i ∈ F, M.P i = ∑ r ∈ Rsym, M.pMassEq r := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.P i / M.Q i)
            (fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))]
          apply Finset.sum_congr rfl; intro r hr
          unfold Mech.pMassEq; rw [← Finset.sum_filter, hfib_eq r hr]
        rw [hQ_F, hP_F]
        have hRsym_inv : Rsym.image Inv.inv = Rsym := by
          ext x; simp only [Rsym, Finset.mem_image, Finset.mem_union]
          constructor
          · rintro ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩
            · exact Or.inr ⟨y, hy, rfl⟩
            · rw [inv_inv]; exact Or.inl hz
          · rintro (hx | ⟨y, hy, rfl⟩)
            · exact ⟨x⁻¹, Or.inr ⟨x, hx, rfl⟩, inv_inv x⟩
            · exact ⟨y, Or.inl hy, rfl⟩
        conv_rhs => rw [← hRsym_inv]
        rw [Finset.sum_image (fun a _ b _ hab => inv_injective hab)]
        apply Finset.sum_congr rfl; intro r hr
        obtain ⟨hr0, _⟩ := hRsym_b r hr
        have := hbal r hr0; field_simp [ne_of_gt hr0] at this ⊢; linarith
      rw [hLHS]
      calc ∑ i ∈ F, (1 - γ) * M.P i
          = (∑ i ∈ F, M.P i) - γ * (∑ i ∈ F, M.Q i) := by
              rw [hPQ_F, ← Finset.mul_sum]; ring
        _ = ∑ i ∈ F, (M.P i - γ * M.Q i) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ ≤ ∑ i ∈ F, max 0 (M.P i - γ * M.Q i) :=
              Finset.sum_le_sum fun i _ => le_max_right _ _
        _ ≤ ∑ i : Fin M.n, if 0 < M.Q i ∧ (Real.exp M_thr * M.Q i < M.P i ∨ Real.exp M_thr * M.P i < M.Q i)
              then max 0 (M.P i - γ * M.Q i) else 0 := by
              rw [← Finset.sum_filter]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro i hi; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
              · intro i _ _; exact le_max_left _ _
    linarith

/-- Product monotonicity of hockey-stick divergence when one factor has pointwise smaller `H_γ`. -/
lemma hockeyStick_prod_mono {M₁ M₁' M₂ M₂' : Mech}
    (h₁ : ∀ γ > 0, hockeyStick M₁' γ ≤ hockeyStick M₁ γ)
    (h₂ : ∀ γ > 0, hockeyStick M₂' γ ≤ hockeyStick M₂ γ)
    {γ : ℝ} (hγ : 0 < γ) :
    hockeyStick (M₁'.prod M₂') γ ≤ hockeyStick (M₁.prod M₂) γ := by
  have hstep1 : hockeyStick (M₁'.prod M₂') γ ≤ hockeyStick (M₁'.prod M₂) γ := by
    rw [hockeyStick_prod_eq M₁' M₂' hγ, hockeyStick_prod_eq M₁' M₂ hγ]
    apply Finset.sum_le_sum; intro i _
    split_ifs with hq0 hp0
    · exact le_rfl
    · have hq : 0 < M₁'.Q i := lt_of_le_of_ne (M₁'.Q_nonneg i) (Ne.symm hq0)
      exact mul_le_mul_of_nonneg_left (h₂ _ (div_pos (mul_pos hγ hq) hp0)) (le_of_lt hp0)
    · exact le_rfl
  have hstep2 : hockeyStick (M₁'.prod M₂) γ ≤ hockeyStick (M₁.prod M₂) γ := by
    rw [hockeyStick_prod_comm M₁' M₂, hockeyStick_prod_comm M₁ M₂]
    rw [hockeyStick_prod_eq M₂ M₁' hγ, hockeyStick_prod_eq M₂ M₁ hγ]
    apply Finset.sum_le_sum; intro i _
    split_ifs with hq0 hp0
    · exact le_rfl
    · have hq : 0 < M₂.Q i := lt_of_le_of_ne (M₂.Q_nonneg i) (Ne.symm hq0)
      exact mul_le_mul_of_nonneg_left (h₁ _ (div_pos (mul_pos hγ hq) hp0)) (le_of_lt hp0)
    · exact le_rfl
  exact hstep1.trans hstep2

/-- Build the truncated list from a list of symmetric mechanisms. -/
def truncList (M_thr : ℝ) : (Ms : List Mech) → (∀ M ∈ Ms, IsSymmetric M) → List Mech
  | [], _ => []
  | M :: rest, h =>
      truncMech M M_thr (sym_pld_ratio_balance M (h M List.mem_cons_self)) ::
        truncList M_thr rest (fun N hN => h N (List.mem_cons_of_mem _ hN))

/-- **Lemma 4 (Truncation Monotonicity):** Truncating every symmetric mechanism in `Ms` at `M_thr ≥ 0`
cannot increase `hockeyStick` at any `γ > 0`. -/
lemma hockeyStick_truncList_le {M_thr : ℝ} (hM : 0 ≤ M_thr) :
    ∀ (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M) (γ : ℝ), 0 < γ →
      hockeyStick (Mech.prodList (truncList M_thr Ms h)) γ ≤ hockeyStick (Mech.prodList Ms) γ
  | [], _, _, _ => le_rfl
  | M :: rest, h, γ, hγ => by
      simp only [truncList, Mech.prodList]
      exact hockeyStick_prod_mono
        (fun x hx => hockeyStick_truncMech_le M hM (sym_pld_ratio_balance M (h M List.mem_cons_self)) hx)
        (fun x hx => hockeyStick_truncList_le hM rest (fun N hN => h N (List.mem_cons_of_mem _ hN)) x hx)
        hγ

/-! ## Section 4: Lemma 5 (Lévy, Hoffmann-Jørgensen, and Exponential Moment Bound) -/

/-- Exact probability that `u + ∑_{M ∈ Ms} truncZ M M_thr ≥ x` under the product distribution. -/
def truncProbGe (M_thr : ℝ) : List Mech → ℝ → ℝ → ℝ
  | [], u, x => if x ≤ u then 1 else 0
  | M :: rest, u, x => ∑ i : Fin M.n, M.P i * truncProbGe M_thr rest (u + truncZ M M_thr i) x

/-- Exact probability that some prefix sum `u + ∑_{j ≤ r} truncZ ≥ s` under the product distribution. -/
def truncMaxHit (M_thr : ℝ) : List Mech → ℝ → ℝ → ℝ
  | [], u, s => if s ≤ u then 1 else 0
  | M :: rest, u, s =>
      if s ≤ u then 1 else ∑ i : Fin M.n, M.P i * truncMaxHit M_thr rest (u + truncZ M M_thr i) s

/-- Exact `E_P[exp(lam * (u + ∑ truncZ))]` computed recursively on `List Mech`. -/
def truncExpSum (M_thr lam : ℝ) : List Mech → ℝ → ℝ
  | [], u => Real.exp (lam * u)
  | M :: rest, u => ∑ i : Fin M.n, M.P i * truncExpSum M_thr lam rest (u + truncZ M M_thr i)

/-- Single-mechanism truncated MGF `E_P[exp(lam * truncZ M M_thr)]`. -/
def mechTruncMgf (M : Mech) (M_thr lam : ℝ) : ℝ :=
  ∑ i : Fin M.n, M.P i * Real.exp (lam * truncZ M M_thr i)

lemma mechTruncMgf_pos (M : Mech) (M_thr lam : ℝ) : 0 < mechTruncMgf M M_thr lam := by
  unfold mechTruncMgf
  have hex : ∃ i : Fin M.n, 0 < M.P i := by
    by_contra h; push_neg at h
    have h0 : ∑ i : Fin M.n, M.P i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (M.P_nonneg i)
    linarith [M.P_sum]
  obtain ⟨i₀, hi₀⟩ := hex
  calc 0 < M.P i₀ * Real.exp (lam * truncZ M M_thr i₀) := mul_pos hi₀ (Real.exp_pos _)
    _ ≤ ∑ i : Fin M.n, M.P i * Real.exp (lam * truncZ M M_thr i) :=
          Finset.single_le_sum (f := fun i : Fin M.n => M.P i * Real.exp (lam * truncZ M M_thr i))
            (fun i _ => mul_nonneg (M.P_nonneg i) (le_of_lt (Real.exp_pos _)))
            (Finset.mem_univ i₀)

lemma truncExpSum_eq_prod (M_thr lam : ℝ) :
    ∀ (Ms : List Mech) (u : ℝ),
      truncExpSum M_thr lam Ms u = Real.exp (lam * u) * (Ms.map fun M => mechTruncMgf M M_thr lam).prod
  | [], u => by simp [truncExpSum]
  | M :: rest, u => by
      simp only [truncExpSum, List.map_cons, List.prod_cons, mechTruncMgf]
      simp_rw [truncExpSum_eq_prod M_thr lam rest]
      have hrewrite :
          (∑ i : Fin M.n, M.P i * (Real.exp (lam * (u + truncZ M M_thr i)) *
            (rest.map fun N => mechTruncMgf N M_thr lam).prod)) =
          Real.exp (lam * u) * ((∑ i : Fin M.n, M.P i * Real.exp (lam * truncZ M M_thr i)) *
            (rest.map fun N => mechTruncMgf N M_thr lam).prod) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [mul_add, Real.exp_add]; ring
      exact hrewrite

lemma truncProbGe_nonneg (M_thr : ℝ) : ∀ (Ms : List Mech) (u x : ℝ), 0 ≤ truncProbGe M_thr Ms u x
  | [], u, x => by unfold truncProbGe; split_ifs <;> linarith
  | M :: rest, u, x => Finset.sum_nonneg fun i _ => mul_nonneg (M.P_nonneg i) (truncProbGe_nonneg M_thr rest _ _)

lemma truncProbGe_le_one (M_thr : ℝ) : ∀ (Ms : List Mech) (u x : ℝ), truncProbGe M_thr Ms u x ≤ 1
  | [], u, x => by unfold truncProbGe; split_ifs <;> linarith
  | M :: rest, u, x => by
      calc truncProbGe M_thr (M :: rest) u x
          ≤ ∑ i : Fin M.n, M.P i * 1 := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (truncProbGe_le_one M_thr rest _ _) (M.P_nonneg i)
        _ = 1 := by simp [M.P_sum]

lemma truncProbGe_shift (M_thr : ℝ) :
    ∀ (Ms : List Mech) (u c x : ℝ), truncProbGe M_thr Ms (u + c) (x + c) = truncProbGe M_thr Ms u x
  | [], u, c, x => by unfold truncProbGe; congr 1; exact propext ⟨by intro h; linarith, by intro h; linarith⟩
  | M :: rest, u, c, x => by
      unfold truncProbGe
      apply Finset.sum_congr rfl; intro i _
      have : u + c + truncZ M M_thr i = (u + truncZ M M_thr i) + c := by ring
      rw [this, truncProbGe_shift M_thr rest]

lemma truncProbGe_mono_x (M_thr : ℝ) :
    ∀ (Ms : List Mech) (u x₁ x₂ : ℝ), x₁ ≤ x₂ → truncProbGe M_thr Ms u x₂ ≤ truncProbGe M_thr Ms u x₁
  | [], u, x₁, x₂, h => by
      unfold truncProbGe; split_ifs <;> linarith
  | M :: rest, u, x₁, x₂, h =>
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (truncProbGe_mono_x M_thr rest _ _ _ h) (M.P_nonneg i)

lemma truncProbGe_mono_u (M_thr : ℝ) :
    ∀ (Ms : List Mech) (u₁ u₂ x : ℝ), u₁ ≤ u₂ → truncProbGe M_thr Ms u₁ x ≤ truncProbGe M_thr Ms u₂ x
  | [], u₁, u₂, x, h => by
      unfold truncProbGe; split_ifs <;> linarith
  | M :: rest, u₁, u₂, x, h =>
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (truncProbGe_mono_u M_thr rest _ _ _ (by linarith)) (M.P_nonneg i)

/-- Exact connection between `truncProbGe` and `Mech.prodList (truncList ...)`:
`truncProbGe M_thr Ms u x` equals the `P`-mass of outcomes of `N := Mech.prodList (truncList ...)` with `exp(x - u) * N.Q k ≤ N.P k`. -/
private lemma truncProbGe_eq_prod_ge {M_thr : ℝ} (hM : 0 ≤ M_thr) :
    ∀ (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M) (u x : ℝ),
      truncProbGe M_thr Ms u x =
        ∑ k : Fin (Mech.prodList (truncList M_thr Ms h)).n,
          if Real.exp (x - u) * (Mech.prodList (truncList M_thr Ms h)).Q k ≤
              (Mech.prodList (truncList M_thr Ms h)).P k ∧
              0 < (Mech.prodList (truncList M_thr Ms h)).P k
          then (Mech.prodList (truncList M_thr Ms h)).P k else 0
  | [], _, u, x => by
      simp only [truncProbGe, truncList, Mech.prodList, Mech.id, mul_one, zero_lt_one, and_true]
      have hiff : x ≤ u ↔ Real.exp (x - u) ≤ 1 := by
        rw [Real.exp_le_one_iff]; constructor <;> intro h <;> linarith
      by_cases hxu : x ≤ u
      · rw [if_pos hxu, if_pos (hiff.mp hxu)]
        change (1 : ℝ) = ∑ _ : Fin 1, (1 : ℝ)
        simp
      · rw [if_neg hxu, if_neg (mt hiff.mpr hxu)]; simp
  | M :: rest, h, u, x => by
      let hbalM := sym_pld_ratio_balance M (h M List.mem_cons_self)
      let T := truncMech M M_thr hbalM
      let N := Mech.prodList (truncList M_thr rest (fun N hN => h N (List.mem_cons_of_mem _ hN)))
      simp only [truncProbGe, truncList, Mech.prodList]
      change (∑ i : Fin M.n, M.P i * truncProbGe M_thr rest (u + truncZ M M_thr i) x) =
        ∑ k : Fin (T.prod N).n, if Real.exp (x - u) * (T.prod N).Q k ≤ (T.prod N).P k ∧ 0 < (T.prod N).P k
        then (T.prod N).P k else 0
      rw [sum_prod_mech_pq T N (fun p q => if Real.exp (x - u) * q ≤ p ∧ 0 < p then p else 0)]
      apply Finset.sum_congr rfl; intro i _
      rw [truncProbGe_eq_prod_ge hM rest (fun N hN => h N (List.mem_cons_of_mem _ hN)) (u + truncZ M M_thr i) x]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      by_cases hpi : 0 < M.P i
      · -- Compute `T.P i / T.Q i = Real.exp (truncZ M M_thr i)` and `0 < T.Q i`
        have hTQ_pos : 0 < T.Q i := by
          simp only [T, truncMech]
          by_cases hb : isBig M M_thr i
          · rw [if_pos hb]; exact hpi
          · rw [if_neg hb]; unfold isBig at hb; push_neg at hb
            exact lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hb.1)
        have hratio : T.P i = Real.exp (truncZ M M_thr i) * T.Q i := by
          simp only [T, truncMech, truncZ]
          by_cases hb : isBig M M_thr i
          · simp [hb]
          · simp only [if_neg hb]
            have hcond : ¬ isBig M M_thr i ∧ 0 < M.P i := ⟨hb, hpi⟩
            rw [if_pos hcond]
            have hq : 0 < M.Q i := by unfold isBig at hb; push_neg at hb; exact lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hb.1)
            rw [Real.exp_log (div_pos hpi hq), div_mul_cancel₀ _ (ne_of_gt hq)]
        have hTP : T.P i = M.P i := rfl
        have hiff :
            (Real.exp (x - (u + truncZ M M_thr i)) * N.Q j ≤ N.P j ∧ 0 < N.P j) ↔
            (Real.exp (x - u) * (T.Q i * N.Q j) ≤ T.P i * N.P j ∧ 0 < T.P i * N.P j) := by
          have hexp_eq : Real.exp (x - u) = Real.exp (x - (u + truncZ M M_thr i)) * Real.exp (truncZ M M_thr i) := by
            rw [← Real.exp_add]; congr 1; ring
          constructor
          · rintro ⟨hle, hnp⟩
            refine ⟨?_, mul_pos (hTP.symm ▸ hpi) hnp⟩
            calc Real.exp (x - u) * (T.Q i * N.Q j)
                = (Real.exp (truncZ M M_thr i) * T.Q i) * (Real.exp (x - (u + truncZ M M_thr i)) * N.Q j) := by
                    rw [hexp_eq]; ring
              _ = T.P i * (Real.exp (x - (u + truncZ M M_thr i)) * N.Q j) := by rw [← hratio]
              _ ≤ T.P i * N.P j := mul_le_mul_of_nonneg_left hle (T.P_nonneg i)
          · rintro ⟨hle, htnp⟩
            have hnp : 0 < N.P j := by
              by_contra h; have h0 : N.P j = 0 := le_antisymm (not_lt.mp h) (N.P_nonneg j)
              rw [h0, mul_zero] at htnp; exact lt_irrefl 0 htnp
            refine ⟨?_, hnp⟩
            have hTP_pos : 0 < T.P i := hTP.symm ▸ hpi
            have hmul : T.P i * (Real.exp (x - (u + truncZ M M_thr i)) * N.Q j) ≤ T.P i * N.P j := by
              calc T.P i * (Real.exp (x - (u + truncZ M M_thr i)) * N.Q j)
                  = (Real.exp (truncZ M M_thr i) * T.Q i) * (Real.exp (x - (u + truncZ M M_thr i)) * N.Q j) := by
                      rw [hratio]
                _ = Real.exp (x - u) * (T.Q i * N.Q j) := by rw [hexp_eq]; ring
                _ ≤ T.P i * N.P j := hle
            exact le_of_mul_le_mul_left hmul hTP_pos
        by_cases hc : Real.exp (x - (u + truncZ M M_thr i)) * N.Q j ≤ N.P j ∧ 0 < N.P j
        · rw [if_pos hc, if_pos (hiff.mp hc)]; rfl
        · rw [if_neg hc, if_neg (mt hiff.mpr hc), mul_zero]
      · have hp0 : M.P i = 0 := le_antisymm (not_lt.mp hpi) (M.P_nonneg i)
        change M.P i * _ = if _ then M.P i * N.P j else 0
        simp [hp0]

/-- Therefore `1 / 2 ≤ truncProbGe M_thr Ms 0 0` for every list of symmetric mechanisms! -/
lemma truncProbGe_zero_ge_half {M_thr : ℝ} (hM : 0 ≤ M_thr)
    (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M) :
    (1 / 2 : ℝ) ≤ truncProbGe M_thr Ms 0 0 := by
  rw [truncProbGe_eq_prod_ge hM Ms h 0 0]
  let N := Mech.prodList (truncList M_thr Ms h)
  have hbalN : HasRatioBalance N := by
    apply hasRatioBalance_prodList
    have haux : ∀ (Ls : List Mech) (hL : ∀ M ∈ Ls, IsSymmetric M),
        ∀ T ∈ truncList M_thr Ls hL, HasRatioBalance T := by
      intro Ls; induction Ls with
      | nil => intro _ T hT; simp [truncList] at hT
      | cons M rest ih =>
        intro hL T hT
        simp only [truncList, List.mem_cons] at hT
        rcases hT with rfl | hmem
        · exact hasRatioBalance_truncMech M hM (sym_pld_ratio_balance M (hL M List.mem_cons_self))
        · exact ih (fun M' hM' => hL M' (List.mem_cons_of_mem _ hM')) T hmem
    exact haux Ms h
  have hhalf := hasRatioBalance_pMassGeOne_ge_half hbalN
  refine hhalf.trans ?_
  unfold Mech.pMassGeOne
  apply Finset.sum_le_sum; intro k _
  simp only [sub_self, Real.exp_zero, one_mul]
  -- Note every coordinate of `truncMech` has `Q = 0 → P = 0`!
  have hQ0_P0 : ∀ (Ls : List Mech) (hL : ∀ M ∈ Ls, IsSymmetric M)
      (k : Fin (Mech.prodList (truncList M_thr Ls hL)).n),
      (Mech.prodList (truncList M_thr Ls hL)).Q k = 0 →
      (Mech.prodList (truncList M_thr Ls hL)).P k = 0 := by
    intro Ls; induction Ls with
    | nil => intro _ k hk; simp [truncList, Mech.prodList, Mech.id] at hk
    | cons M rest ih =>
      intro hL k hk
      simp only [truncList, Mech.prodList, Mech.prod] at hk ⊢
      rcases mul_eq_zero.mp hk with h1 | h2
      · -- `truncMech.Q i = 0 → M.P i = 0`
        have hp0 : M.P (finProdFinEquiv.symm k).1 = 0 := by
          simp only [truncMech] at h1
          split_ifs at h1 with hb
          · exact h1
          · exfalso; apply hb; exact Or.inl h1
        change M.P (finProdFinEquiv.symm k).1 * _ = 0
        rw [hp0, zero_mul]
      · rw [ih (fun M' hM' => hL M' (List.mem_cons_of_mem _ hM')) _ h2, mul_zero]
  split_ifs with h1 h2
  · exact le_rfl
  · by_cases hpk : N.P k = 0
    · exact le_of_eq hpk
    · exfalso; apply h2
      have hpos : 0 < N.P k := lt_of_le_of_ne (N.P_nonneg k) (Ne.symm hpk)
      rcases h1 with hq0 | hle
      · exact absurd (hQ0_P0 Ms h k hq0) hpk
      · exact ⟨hle, hpos⟩
  · exact N.P_nonneg k
  · exact le_rfl

/-- Relating `truncProbGe M_thr Ms 0 s` directly to `hockeyStick (Mech.prodList Ms) (Real.exp ε)`. -/
lemma truncProbGe_le_q {ε s M_thr δ : ℝ} (hεs : ε < s) (hM : 0 ≤ M_thr)
    (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M)
    (hleg : hockeyStick (Mech.prodList Ms) (Real.exp ε) ≤ δ) :
    truncProbGe M_thr Ms 0 s ≤ δ / (1 - Real.exp (ε - s)) := by
  have hc_pos : 0 < 1 - Real.exp (ε - s) := by
    have : Real.exp (ε - s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [le_div_iff₀ hc_pos, mul_comm, truncProbGe_eq_prod_ge hM Ms h 0 s]
  let N := Mech.prodList (truncList M_thr Ms h)
  have h1 : (1 - Real.exp (ε - s)) *
      (∑ k : Fin N.n, if Real.exp (s - 0) * N.Q k ≤ N.P k ∧ 0 < N.P k then N.P k else 0) ≤
      hockeyStick N (Real.exp ε) := by
    unfold hockeyStick
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    split_ifs with hc
    · apply le_max_of_le_right
      rw [sub_zero] at hc
      have hstep : Real.exp ε * N.Q k ≤ Real.exp (ε - s) * N.P k := by
        calc Real.exp ε * N.Q k
            = Real.exp (ε - s) * (Real.exp s * N.Q k) := by
                rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (ε - s) * N.P k :=
                mul_le_mul_of_nonneg_left hc.1 (le_of_lt (Real.exp_pos _))
      linarith
    · rw [mul_zero]; exact le_max_left _ _
  exact h1.trans ((hockeyStick_truncList_le hM Ms h (Real.exp ε) (Real.exp_pos ε)).trans hleg)

/-- **Lévy's Maximal Inequality (4-line structural induction on `List Mech`):** -/
lemma truncMaxHit_le_two_probGe {M_thr : ℝ} (hM : 0 ≤ M_thr) :
    ∀ (Ms : List Mech) (_ : ∀ M ∈ Ms, IsSymmetric M) (u s : ℝ),
      truncMaxHit M_thr Ms u s ≤ 2 * truncProbGe M_thr Ms u s
  | [], _, u, s => by unfold truncMaxHit truncProbGe; split_ifs <;> linarith
  | M :: rest, h, u, s => by
      unfold truncMaxHit
      split_ifs with hsu
      · have hhalf : (1 / 2 : ℝ) ≤ truncProbGe M_thr (M :: rest) 0 0 := truncProbGe_zero_ge_half hM (M :: rest) h
        have hshift : truncProbGe M_thr (M :: rest) 0 0 = truncProbGe M_thr (M :: rest) u u := by
          have := truncProbGe_shift M_thr (M :: rest) 0 u 0
          simpa using this.symm
        have hmono : truncProbGe M_thr (M :: rest) u u ≤ truncProbGe M_thr (M :: rest) u s :=
          truncProbGe_mono_x M_thr (M :: rest) u s u hsu
        linarith
      · unfold truncProbGe
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have hih := truncMaxHit_le_two_probGe hM rest (fun N hN => h N (List.mem_cons_of_mem _ hN))
          (u + truncZ M M_thr i) s
        have hmul := mul_le_mul_of_nonneg_left hih (M.P_nonneg i)
        linarith

/-- Suffix tail bound: for any split `Ms = pref ++ suff`, `truncProbGe suff 0 t ≤ 2 * truncProbGe Ms 0 t`. -/
private lemma truncProbGe_suffix_le_two {M_thr : ℝ} (hM : 0 ≤ M_thr) :
    ∀ (pref suff : List Mech) (_ : ∀ M ∈ pref, IsSymmetric M) (_ : ∀ M ∈ suff, IsSymmetric M) (t : ℝ),
      truncProbGe M_thr suff 0 t ≤ 2 * truncProbGe M_thr (pref ++ suff) 0 t := by
  intro pref suff hpref hsuff t
  -- Prove stronger: `truncProbGe pref u 0 * truncProbGe suff 0 t ≤ truncProbGe (pref ++ suff) u t` for ALL `u`!
  have haux : ∀ (ps : List Mech) (u : ℝ),
      truncProbGe M_thr ps u 0 * truncProbGe M_thr suff 0 t ≤ truncProbGe M_thr (ps ++ suff) u t := by
    intro ps; induction ps with
    | nil =>
      intro u; simp only [List.nil_append, truncProbGe]
      split_ifs with hu
      · rw [one_mul]; exact truncProbGe_mono_u M_thr suff 0 u t hu
      · rw [zero_mul]; exact truncProbGe_nonneg M_thr suff u t
    | cons M rest ih =>
      intro u; simp only [List.cons_append, truncProbGe, Finset.sum_mul]
      apply Finset.sum_le_sum; intro i _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (u + truncZ M M_thr i)) (M.P_nonneg i)
  have hhalf := truncProbGe_zero_ge_half hM pref hpref
  have h0 := haux pref 0
  have hnn := truncProbGe_nonneg M_thr suff 0 t
  nlinarith

/-- Auxiliary structural induction for Hoffmann-Jørgensen! -/
private lemma hj_aux {M_thr s t C : ℝ} (hM : 0 ≤ M_thr) (ht : 0 ≤ t) :
    ∀ (rest : List Mech),
      (∀ (p r : List Mech), rest = p ++ r → truncProbGe M_thr r 0 t ≤ C) →
      ∀ u : ℝ, u < s + M_thr →
        truncProbGe M_thr rest u (t + s + M_thr) ≤ truncMaxHit M_thr rest u s * C
  | [], _, u, hu => by
      simp only [truncProbGe, truncMaxHit]
      rw [if_neg (by linarith)]
      have hC_nn : 0 ≤ C := (truncProbGe_nonneg M_thr [] 0 t).trans (by
        have := ‹∀ p r, [] = p ++ r → truncProbGe M_thr r 0 t ≤ C› [] [] rfl; exact this)
      split_ifs <;> linarith
  | M :: rest, hC, u, hu => by
      unfold truncMaxHit
      split_ifs with hsu
      · rw [one_mul]
        have hstep1 : truncProbGe M_thr (M :: rest) u (t + s + M_thr) ≤
            truncProbGe M_thr (M :: rest) (s + M_thr) (t + s + M_thr) :=
          truncProbGe_mono_u M_thr (M :: rest) u (s + M_thr) (t + s + M_thr) (le_of_lt hu)
        have hstep2 : truncProbGe M_thr (M :: rest) (s + M_thr) (t + s + M_thr) =
            truncProbGe M_thr (M :: rest) 0 t := by
          have := truncProbGe_shift M_thr (M :: rest) 0 (s + M_thr) t
          simpa [zero_add, add_assoc] using this
        have hstep3 : truncProbGe M_thr (M :: rest) 0 t ≤ C := hC [] (M :: rest) rfl
        linarith
      · unfold truncProbGe
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum; intro i _
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (M.P_nonneg i)
        have hC_rest : ∀ p r, rest = p ++ r → truncProbGe M_thr r 0 t ≤ C :=
          fun p r heq => hC (M :: p) r (by simp [heq])
        have hu_next : u + truncZ M M_thr i < s + M_thr := by
          have hle := truncZ_le M hM i
          linarith
        exact hj_aux hM ht rest hC_rest (u + truncZ M M_thr i) hu_next

/-- **Lemma 5a (Hoffmann-Jørgensen Tail Decay):**
For any symmetric list `Ms`, `s > 0`, `M_thr ≥ 0`, and `t ≥ 0`:
`P(S̃ ≥ t + s + M_thr) ≤ 4 * P(S̃ ≥ s) * P(S̃ ≥ t)`. -/
lemma hoffmann_jorgensen_step {M_thr s t : ℝ} (hM : 0 ≤ M_thr) (hs : 0 < s) (ht : 0 ≤ t)
    (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M) :
    truncProbGe M_thr Ms 0 (t + s + M_thr) ≤
      4 * truncProbGe M_thr Ms 0 s * truncProbGe M_thr Ms 0 t := by
  let C := 2 * truncProbGe M_thr Ms 0 t
  have hC : ∀ p r, Ms = p ++ r → truncProbGe M_thr r 0 t ≤ C := by
    intro p r heq
    have hp : ∀ M ∈ p, IsSymmetric M := fun M hM' => h M (by rw [heq]; exact List.mem_append_left _ hM')
    have hr : ∀ M ∈ r, IsSymmetric M := fun M hM' => h M (by rw [heq]; exact List.mem_append_right _ hM')
    have := truncProbGe_suffix_le_two hM p r hp hr t
    rwa [← heq] at this
  have h1 := hj_aux (s := s) hM ht Ms hC 0 (by linarith)
  have h2 := truncMaxHit_le_two_probGe hM Ms h 0 s
  have hC_nn : 0 ≤ C := by
    have := truncProbGe_nonneg M_thr Ms 0 t; dsimp [C]; linarith
  calc truncProbGe M_thr Ms 0 (t + s + M_thr)
      ≤ truncMaxHit M_thr Ms 0 s * C := h1
    _ ≤ (2 * truncProbGe M_thr Ms 0 s) * C := mul_le_mul_of_nonneg_right h2 hC_nn
    _ = 4 * truncProbGe M_thr Ms 0 s * truncProbGe M_thr Ms 0 t := by dsimp [C]; ring

/-- Iterated Hoffmann-Jørgensen: `P(S̃ ≥ s + m(s + M_thr)) ≤ q * (4q)^m`. -/
lemma hoffmann_jorgensen_iter {M_thr s q : ℝ} (hM : 0 ≤ M_thr) (hs : 0 < s)
    (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M)
    (hq : truncProbGe M_thr Ms 0 s ≤ q) :
    ∀ m : ℕ, truncProbGe M_thr Ms 0 (s + (m : ℝ) * (s + M_thr)) ≤ q * (4 * q) ^ m
  | 0 => by simpa using hq
  | m + 1 => by
      have ih := hoffmann_jorgensen_iter hM hs Ms h hq m
      have ht : 0 ≤ s + (m : ℝ) * (s + M_thr) := by positivity
      have hstep := hoffmann_jorgensen_step hM hs ht Ms h
      have heq : s + ((m + 1 : ℕ) : ℝ) * (s + M_thr) = (s + (m : ℝ) * (s + M_thr)) + s + M_thr := by
        push_cast; ring
      rw [heq]
      have hq_nn : 0 ≤ q := (truncProbGe_nonneg M_thr Ms 0 s).trans hq
      have hps_nn : 0 ≤ truncProbGe M_thr Ms 0 s := truncProbGe_nonneg M_thr Ms 0 s
      have hpt_nn : 0 ≤ truncProbGe M_thr Ms 0 (s + (m : ℝ) * (s + M_thr)) := truncProbGe_nonneg M_thr Ms 0 _
      calc truncProbGe M_thr Ms 0 ((s + (m : ℝ) * (s + M_thr)) + s + M_thr)
          ≤ 4 * truncProbGe M_thr Ms 0 s * truncProbGe M_thr Ms 0 (s + (m : ℝ) * (s + M_thr)) := hstep
        _ ≤ 4 * q * (q * (4 * q) ^ m) :=
              mul_le_mul (by linarith) ih hpt_nn (by linarith)
        _ = q * (4 * q) ^ (m + 1) := by ring

/-- Upper bound on `truncExpSum` via finite shell decomposition over `Finset.range N`. -/
private lemma truncExpSum_shell_bound {M_thr lam s Δ : ℝ} (hM : 0 ≤ M_thr) (hlam : 0 ≤ lam) (hΔ : 0 < Δ) :
    ∀ (Ms : List Mech) (N : ℕ) (u : ℝ),
      u + (Ms.length : ℝ) * M_thr < s + (N : ℝ) * Δ →
      truncExpSum M_thr lam Ms u ≤
        Real.exp (lam * s) +
          ∑ m ∈ Finset.range N,
            Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) * truncProbGe M_thr Ms u (s + (m : ℝ) * Δ)
  | [], N, u, hlt => by
      simp only [truncExpSum, truncProbGe, List.length_nil, Nat.cast_zero, zero_mul, add_zero] at hlt ⊢
      by_cases hus : u < s
      · have h1 : Real.exp (lam * u) ≤ Real.exp (lam * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hus) hlam)
        have h2 : 0 ≤ ∑ m ∈ Finset.range N,
            Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) * (if s + (m : ℝ) * Δ ≤ u then 1 else 0) :=
          Finset.sum_nonneg fun m _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (by split_ifs <;> linarith)
        linarith
      · push_neg at hus
        -- Find the unique shell `m₀ = Nat.floor ((u - s) / Δ) < N` containing `u`!
        let m₀ : ℕ := Nat.floor ((u - s) / Δ)
        have hm0_lt : m₀ < N := by
          have hdiv : (u - s) / Δ < (N : ℝ) := (div_lt_iff₀ hΔ).mpr (by linarith)
          exact (Nat.floor_lt (div_nonneg (by linarith) (le_of_lt hΔ))).mpr hdiv
        have hm0_lo : s + (m₀ : ℝ) * Δ ≤ u := by
          have hfl : (m₀ : ℝ) ≤ (u - s) / Δ := Nat.floor_le (div_nonneg (by linarith) (le_of_lt hΔ))
          have := (le_div_iff₀ hΔ).mp hfl
          linarith
        have hm0_hi : u < s + ((m₀ + 1 : ℕ) : ℝ) * Δ := by
          have hfl : (u - s) / Δ < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hΔ).mp hfl
          push_cast; linarith
        have hsingle :
            Real.exp (lam * (s + ((m₀ + 1 : ℕ) : ℝ) * Δ)) * (if s + (m₀ : ℝ) * Δ ≤ u then 1 else 0) ≤
            ∑ m ∈ Finset.range N,
              Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) * (if s + (m : ℝ) * Δ ≤ u then 1 else 0) :=
          Finset.single_le_sum
            (f := fun m => Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) * (if s + (m : ℝ) * Δ ≤ u then 1 else 0))
            (fun m _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (by split_ifs <;> linarith))
            (Finset.mem_range.mpr hm0_lt)
        rw [if_pos hm0_lo, mul_one] at hsingle
        have hstep : Real.exp (lam * u) ≤ Real.exp (lam * (s + ((m₀ + 1 : ℕ) : ℝ) * Δ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hm0_hi) hlam)
        have hexp_nn : 0 ≤ Real.exp (lam * s) := le_of_lt (Real.exp_pos _)
        linarith
  | M :: rest, N, u, hlt => by
      simp only [truncExpSum, truncProbGe]
      have hstep :
          (∑ i : Fin M.n, M.P i * truncExpSum M_thr lam rest (u + truncZ M M_thr i)) ≤
          ∑ i : Fin M.n, M.P i *
            (Real.exp (lam * s) +
              ∑ m ∈ Finset.range N,
                Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) *
                  truncProbGe M_thr rest (u + truncZ M M_thr i) (s + (m : ℝ) * Δ)) := by
        apply Finset.sum_le_sum; intro i _
        apply mul_le_mul_of_nonneg_left _ (M.P_nonneg i)
        apply truncExpSum_shell_bound hM hlam hΔ rest N (u + truncZ M M_thr i)
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlt
        have hz := truncZ_le M hM i
        linarith
      refine hstep.trans (le_of_eq ?_)
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum, one_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro i _
      ring

/-- **Lemma 5b (Non-Adaptive Exponential Moment Bound):**
When `6q ≤ 1` and `lam = log(1/(6q)) / (s + M_thr)`, the product of single-step truncated MGFs is
at most `(3/2) * exp(lam * s)`. -/
lemma hoffmann_jorgensen_mgf_bound {M_thr s q : ℝ} (hM : 0 ≤ M_thr) (hs : 0 < s)
    (hq_pos : 0 < q) (hq6 : 6 * q ≤ 1)
    (Ms : List Mech) (h : ∀ M ∈ Ms, IsSymmetric M)
    (hprob : truncProbGe M_thr Ms 0 s ≤ q) :
    (Ms.map fun M => mechTruncMgf M M_thr (Real.log (1 / (6 * q)) / (s + M_thr))).prod ≤
      (3 / 2 : ℝ) * Real.exp ((Real.log (1 / (6 * q)) / (s + M_thr)) * s) := by
  set Δ := s + M_thr
  have hΔ : 0 < Δ := by linarith
  set lam := Real.log (1 / (6 * q)) / Δ
  have h16q : 1 ≤ 1 / (6 * q) := (one_le_div (by linarith)).mpr hq6
  have hlam_nn : 0 ≤ lam := div_nonneg (Real.log_nonneg h16q) (le_of_lt hΔ)
  have hexp_Δ : Real.exp (lam * Δ) = 1 / (6 * q) := by
    dsimp [lam]
    rw [div_mul_cancel₀ _ (ne_of_gt hΔ), Real.exp_log (by positivity)]
  -- Choose `N` large enough that `Ms.length * M_thr < s + N * Δ`
  let N : ℕ := Nat.floor ((Ms.length : ℝ) * M_thr / Δ) + 1
  have hN_gt : 0 + (Ms.length : ℝ) * M_thr < s + (N : ℝ) * Δ := by
    have hfl : (Ms.length : ℝ) * M_thr / Δ < (N : ℝ) := by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one _
    have := (div_lt_iff₀ hΔ).mp hfl
    linarith
  have hshell := truncExpSum_shell_bound hM hlam_nn hΔ Ms N 0 hN_gt
  rw [truncExpSum_eq_prod M_thr lam Ms 0, mul_zero, Real.exp_zero, one_mul] at hshell
  refine hshell.trans ?_
  -- Bound each shell term by `exp(lam * s) * (1/6) * (2/3)^m`
  have hsum_le :
      (∑ m ∈ Finset.range N,
        Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) * truncProbGe M_thr Ms 0 (s + (m : ℝ) * Δ)) ≤
      Real.exp (lam * s) * ((1 / 6 : ℝ) * ∑ m ∈ Finset.range N, (2 / 3 : ℝ) ^ m) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro m _
    have hiter := hoffmann_jorgensen_iter hM hs Ms h hprob m
    have hexp_m : Real.exp (lam * (s + ((m + 1 : ℕ) : ℝ) * Δ)) =
        Real.exp (lam * s) * (1 / (6 * q)) ^ (m + 1) := by
      rw [mul_add, Real.exp_add, ← hexp_Δ, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hexp_m]
    calc Real.exp (lam * s) * (1 / (6 * q)) ^ (m + 1) * truncProbGe M_thr Ms 0 (s + (m : ℝ) * Δ)
        ≤ Real.exp (lam * s) * (1 / (6 * q)) ^ (m + 1) * (q * (4 * q) ^ m) :=
            mul_le_mul_of_nonneg_left hiter (by positivity)
      _ = Real.exp (lam * s) * ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ m) := by
            have hpow : (1 / (6 * q)) ^ (m + 1) * (q * (4 * q) ^ m) = (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ m := by
              rw [pow_succ, ← mul_assoc]
              have hpair : (1 / (6 * q)) ^ m * (4 * q) ^ m = (2 / 3 : ℝ) ^ m := by
                rw [← mul_pow]; congr 1; field_simp [ne_of_gt hq_pos]; ring
              calc (1 / (6 * q)) ^ m * (1 / (6 * q)) * q * (4 * q) ^ m
                  = ((1 / (6 * q)) ^ m * (4 * q) ^ m) * ((1 / (6 * q)) * q) := by ring
                _ = (2 / 3 : ℝ) ^ m * (1 / 6 : ℝ) := by rw [hpair]; field_simp [ne_of_gt hq_pos]
                _ = (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ m := mul_comm _ _
            rw [mul_assoc, hpow]
  -- Finite geometric sum `∑_{m < N} (2/3)^m ≤ 3`
  have hgeom : ∑ m ∈ Finset.range N, (2 / 3 : ℝ) ^ m ≤ 3 := by
    rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
    have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ N := by positivity
    have hdiv : ((2 / 3 : ℝ) ^ N - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ N) := by ring
    rw [hdiv]
    linarith
  have hexp_nn : 0 ≤ Real.exp (lam * s) := le_of_lt (Real.exp_pos _)
  nlinarith

/-! ## Section 5: Step 6 — Adaptive Protocol Induction and Theorems A1, A2, A3 -/

/-- Exact adaptive expectation of the indicator that at least one big jump occurred, bounded by expected count. -/
private def protoBigCount (M_thr : ℝ) : Protocol → ℝ → ℝ
  | .halt, cnt => cnt
  | .query M next, cnt => ∑ i : Fin M.n, M.P i * protoBigCount M_thr (next i) (cnt + if isBig M M_thr i then 1 else 0)

/-- Exact adaptive expectation of `sum_{j} bigProb(M_j)` along the protocol tree. -/
private def protoExpectedBigSum (M_thr : ℝ) : Protocol → ℝ → ℝ
  | .halt, acc => acc
  | .query M next, acc => ∑ i : Fin M.n, M.P i * protoExpectedBigSum M_thr (next i) (acc + bigProb M M_thr)

private lemma protoBigCount_add (M_thr : ℝ) :
    ∀ (proto : Protocol) (a b : ℝ), protoBigCount M_thr proto (a + b) = a + protoBigCount M_thr proto b
  | .halt, a, b => rfl
  | .query M next, a, b => by
      simp only [protoBigCount]
      have h : ∀ i : Fin M.n,
          protoBigCount M_thr (next i) (a + b + if isBig M M_thr i then 1 else 0) =
          a + protoBigCount M_thr (next i) (b + if isBig M M_thr i then 1 else 0) := by
        intro i; rw [add_assoc]; exact protoBigCount_add M_thr (next i) a _
      simp_rw [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum, one_mul]

private lemma protoExpectedBigSum_add (M_thr : ℝ) :
    ∀ (proto : Protocol) (a b : ℝ), protoExpectedBigSum M_thr proto (a + b) = a + protoExpectedBigSum M_thr proto b
  | .halt, a, b => rfl
  | .query M next, a, b => by
      simp only [protoExpectedBigSum]
      have h : ∀ i : Fin M.n,
          protoExpectedBigSum M_thr (next i) (a + b + bigProb M M_thr) =
          a + protoExpectedBigSum M_thr (next i) (b + bigProb M M_thr) := by
        intro i; rw [add_assoc]; exact protoExpectedBigSum_add M_thr (next i) a _
      simp_rw [h, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, M.P_sum, one_mul]

/-- Exact optional-stopping / martingale identity: `E[∑ 1_{big_j}] = E[∑ bigProb(M_j)]`! -/
private lemma protoBigCount_eq_expectedBigSum (M_thr : ℝ) :
    ∀ (proto : Protocol), protoBigCount M_thr proto 0 = protoExpectedBigSum M_thr proto 0
  | .halt => rfl
  | .query M next => by
      simp only [protoBigCount, protoExpectedBigSum, zero_add]
      have h1 : ∀ i : Fin M.n,
          protoBigCount M_thr (next i) (if isBig M M_thr i then 1 else 0) =
          (if isBig M M_thr i then 1 else 0) + protoBigCount M_thr (next i) 0 := by
        intro i; have := protoBigCount_add M_thr (next i) (if isBig M M_thr i then 1 else 0) 0; simpa using this
      have h2 : ∀ i : Fin M.n,
          protoExpectedBigSum M_thr (next i) (bigProb M M_thr) =
          bigProb M M_thr + protoExpectedBigSum M_thr (next i) 0 := by
        intro i; have := protoExpectedBigSum_add M_thr (next i) (bigProb M M_thr) 0; simpa using this
      simp_rw [h1, h2, mul_add, Finset.sum_add_distrib]
      congr 1
      · unfold bigProb
        rw [← Finset.sum_mul, M.P_sum, one_mul]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro i _
        rw [protoBigCount_eq_expectedBigSum M_thr (next i)]

/-- Exact adaptive martingale `E[W_k] = 1`! -/
private def protoMartingale (M_thr lam : ℝ) : Protocol → ℝ → ℝ → ℝ
  | .halt, zAcc, mAcc => Real.exp (lam * zAcc) / mAcc
  | .query M next, zAcc, mAcc =>
      ∑ i : Fin M.n, M.P i * protoMartingale M_thr lam (next i) (zAcc + truncZ M M_thr i) (mAcc * mechTruncMgf M M_thr lam)

private lemma protoMartingale_scale (M_thr lam : ℝ) :
    ∀ (proto : Protocol) (zAcc mAcc : ℝ), 0 < mAcc →
      protoMartingale M_thr lam proto zAcc mAcc =
        (Real.exp (lam * zAcc) / mAcc) * protoMartingale M_thr lam proto 0 1
  | .halt, zAcc, mAcc, _ => by simp [protoMartingale]
  | .query M next, zAcc, mAcc, hm => by
      simp only [protoMartingale, zero_add, one_mul]
      have hmgf : 0 < mechTruncMgf M M_thr lam := mechTruncMgf_pos M M_thr lam
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [protoMartingale_scale M_thr lam (next i) (zAcc + truncZ M M_thr i) (mAcc * mechTruncMgf M M_thr lam)
            (mul_pos hm hmgf)]
      rw [protoMartingale_scale M_thr lam (next i) (truncZ M M_thr i) (mechTruncMgf M M_thr lam) hmgf]
      rw [mul_add, Real.exp_add]
      field_simp [ne_of_gt hm, ne_of_gt hmgf]

private lemma protoMartingale_eq_one (M_thr lam : ℝ) :
    ∀ (proto : Protocol), protoMartingale M_thr lam proto 0 1 = 1
  | .halt => by simp [protoMartingale]
  | .query M next => by
      simp only [protoMartingale, zero_add, one_mul]
      have hmgf : 0 < mechTruncMgf M M_thr lam := mechTruncMgf_pos M M_thr lam
      have hterm : ∀ i : Fin M.n,
          M.P i * protoMartingale M_thr lam (next i) (truncZ M M_thr i) (mechTruncMgf M M_thr lam) =
          (M.P i * Real.exp (lam * truncZ M M_thr i)) / mechTruncMgf M M_thr lam := by
        intro i
        rw [protoMartingale_scale M_thr lam (next i) _ _ hmgf, protoMartingale_eq_one M_thr lam (next i), mul_one]
        ring
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hmgf)

/-- Recursive evaluation of `Protocol.hockeyStick` carrying `(p, q)`. -/
def evalHS (γ : ℝ) : Protocol → ℝ → ℝ → ℝ
  | .halt, p, q => max 0 (p - γ * q)
  | .query M next, p, q => ∑ i : Fin M.n, evalHS γ (next i) (p * M.P i) (q * M.Q i)

private lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.sum_append, ih]

lemma evalHS_scale (γ : ℝ) :
    ∀ (proto : Protocol) (a b p q : ℝ), 0 ≤ a → 0 ≤ b →
      (proto.transcripts.map fun pq => max 0 (a * pq.1 - γ * (b * pq.2))).sum = evalHS γ proto a b
  | .halt, a, b, _, _, _, _ => by simp [Protocol.transcripts, evalHS]
  | .query M next, a, b, _, _, ha, hb => by
      simp only [Protocol.transcripts, evalHS, List.map_flatMap, list_sum_flatMap, List.map_map]
      rw [← Fin.sum_univ_def]
      apply Finset.sum_congr rfl; intro i _
      have heq : (fun pq : ℝ × ℝ => max 0 (a * (M.P i * pq.1) - γ * (b * (M.Q i * pq.2)))) =
          (fun pq : ℝ × ℝ => max 0 ((a * M.P i) * pq.1 - γ * ((b * M.Q i) * pq.2))) := by
        funext pq; ring_nf
      change ((next i).transcripts.map (fun pq => max 0 (a * (M.P i * pq.1) - γ * (b * (M.Q i * pq.2))))).sum = _
      rw [heq]
      exact evalHS_scale γ (next i) (a * M.P i) (b * M.Q i) 1 1
        (mul_nonneg ha (M.P_nonneg i)) (mul_nonneg hb (M.Q_nonneg i))

lemma protocol_hockeyStick_eq_evalHS (proto : Protocol) (γ : ℝ) :
    proto.hockeyStick γ = evalHS γ proto 1 1 := by
  have := evalHS_scale γ proto 1 1 1 1 zero_le_one zero_le_one
  simpa [Protocol.hockeyStick] using this

lemma protocol_hockeyStick_le_one (proto : Protocol) {γ : ℝ} (hγ : 0 ≤ γ) :
    proto.hockeyStick γ ≤ 1 := by
  rw [protocol_hockeyStick_eq_evalHS]
  have haux : ∀ (pr : Protocol) (p q : ℝ), 0 ≤ p → 0 ≤ q → evalHS γ pr p q ≤ p := by
    intro pr; induction pr with
    | halt =>
      intro p q hp hq; simp only [evalHS]
      exact max_le hp (by nlinarith)
    | query M next ih =>
      intro p q hp hq; simp only [evalHS]
      calc ∑ i : Fin M.n, evalHS γ (next i) (p * M.P i) (q * M.Q i)
          ≤ ∑ i : Fin M.n, p * M.P i :=
            Finset.sum_le_sum fun i _ => ih i (p * M.P i) (q * M.Q i)
              (mul_nonneg hp (M.P_nonneg i)) (mul_nonneg hq (M.Q_nonneg i))
        _ = p := by rw [← Finset.mul_sum, M.P_sum, mul_one]
  exact haux proto 1 1 zero_le_one zero_le_one

/-- Core simultaneous tree induction bounding `evalHS (exp (3*(ε+c)))` by `protoBigCount + 9q * protoMartingale`! -/
private lemma main_tree_bound {ε c δ : ℝ} (hε : 0 < ε) (hc : 0 < c) (hδ : 0 < δ)
    (hq4 : 4 * (δ / (1 - Real.exp (-c))) ≤ 1 / 2) :
    let s := ε + c
    let M_thr := ε + c
    let q := δ / (1 - Real.exp (-c))
    let lam := Real.log (1 / (6 * q)) / (s + M_thr)
    ∀ (proto : Protocol) (acc : List Mech) (p qProb zAcc mAcc cnt : ℝ),
      0 ≤ p → 0 ≤ qProb → (cnt = 0 ∨ 1 ≤ cnt) →
      (∀ M ∈ acc, IsSymmetric M) →
      mAcc = (acc.map fun M => mechTruncMgf M M_thr lam).prod →
      (cnt = 0 → p = Real.exp zAcc * qProb) →
      proto.IsNatLegalFrom ε δ acc →
      evalHS (Real.exp (3 * (ε + c))) proto p qProb ≤
        p * (protoBigCount M_thr proto cnt + 9 * q * protoMartingale M_thr lam proto zAcc mAcc) := by
  intro s M_thr q lam proto
  have hc_pos : 0 < 1 - Real.exp (-c) := by
    have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hq_pos : 0 < q := div_pos hδ hc_pos
  have hq6 : 6 * q ≤ 1 := by linarith
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hM_nn : 0 ≤ M_thr := by dsimp [M_thr]; linarith
  have hΔ_pos : 0 < s + M_thr := by dsimp [s, M_thr]; linarith
  have h16q : 1 ≤ 1 / (6 * q) := (one_le_div (by linarith)).mpr hq6
  have hlam_nn : 0 ≤ lam := div_nonneg (Real.log_nonneg h16q) (le_of_lt hΔ_pos)
  have hexp_Δ : Real.exp (lam * (s + M_thr)) = 1 / (6 * q) := by
    dsimp [lam]; rw [div_mul_cancel₀ _ (ne_of_gt hΔ_pos), Real.exp_log (by positivity)]
  induction proto with
  | halt =>
    intro acc p qProb zAcc mAcc cnt hp hqProb hcnt hacc hmAcc hrel hleg
    simp only [evalHS, protoBigCount, protoMartingale]
    have hm_pos : 0 < mAcc := by
      rw [hmAcc]
      exact List.prod_pos fun x hx => by
        obtain ⟨M, _, rfl⟩ := List.mem_map.mp hx
        exact mechTruncMgf_pos M M_thr lam
    have hmart_nn : 0 ≤ Real.exp (lam * zAcc) / mAcc :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hm_pos)
    have hmax_le_p : max 0 (p - Real.exp (3 * (ε + c)) * qProb) ≤ p :=
      max_le hp (by nlinarith [Real.exp_pos (3 * (ε + c))])
    rcases hcnt with rfl | hcnt1
    · have hpq := hrel rfl
      by_cases hz : zAcc < 3 * (ε + c)
      · have hle0 : p - Real.exp (3 * (ε + c)) * qProb ≤ 0 := by
          rw [hpq]
          have hexp_lt : Real.exp zAcc ≤ Real.exp (3 * (ε + c)) := Real.exp_le_exp.mpr (le_of_lt hz)
          nlinarith
        rw [max_eq_left hle0]
        exact mul_nonneg hp (by positivity)
      · push_neg at hz
        have hprob_q : truncProbGe M_thr acc 0 s ≤ q := by
          have h1 := truncProbGe_le_q (ε := ε) (s := s) (M_thr := M_thr) (δ := δ)
            (by dsimp [s]; linarith) hM_nn acc hacc hleg
          have heq : ε - s = -c := by dsimp [s]; ring
          rwa [heq] at h1
        have hmgf_le : mAcc ≤ (3 / 2 : ℝ) * Real.exp (lam * s) := by
          rw [hmAcc]
          exact hoffmann_jorgensen_mgf_bound hM_nn hs_pos hq_pos hq6 acc hacc hprob_q
        have hmart_ge_one : 1 ≤ 9 * q * (Real.exp (lam * zAcc) / mAcc) := by
          have hexp_z : Real.exp (lam * s) * (1 / (6 * q)) ≤ Real.exp (lam * zAcc) := by
            rw [← hexp_Δ, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have h3 : s + (s + M_thr) = 3 * (ε + c) := by dsimp [s, M_thr]; ring
            have : lam * s + lam * (s + M_thr) = lam * (3 * (ε + c)) := by rw [← mul_add, h3]
            rw [this]
            exact mul_le_mul_of_nonneg_left hz hlam_nn
          have hstep : 1 / (9 * q) ≤ Real.exp (lam * zAcc) / mAcc := by
            rw [div_le_div_iff₀ (by positivity) hm_pos]
            calc 1 * mAcc = mAcc := one_mul _
              _ ≤ (3 / 2 : ℝ) * Real.exp (lam * s) := hmgf_le
              _ = (9 * q) * (Real.exp (lam * s) * (1 / (6 * q))) := by field_simp [ne_of_gt hq_pos]; ring
              _ ≤ (9 * q) * Real.exp (lam * zAcc) := mul_le_mul_of_nonneg_left hexp_z (by positivity)
              _ = Real.exp (lam * zAcc) * (9 * q) := mul_comm _ _
          have := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 9 * q)
          rwa [mul_one_div_cancel (by positivity)] at this
        nlinarith
    · -- `1 ≤ cnt`: at least one big jump already occurred, so `p * cnt ≥ p ≥ max 0 (p - ...)`!
      have hge1 : 1 ≤ cnt + 9 * q * (Real.exp (lam * zAcc) / mAcc) := by
        have h9 : 0 ≤ 9 * q * (Real.exp (lam * zAcc) / mAcc) := by positivity
        linarith
      calc max 0 (p - Real.exp (3 * (ε + c)) * qProb)
          ≤ p := hmax_le_p
        _ = p * 1 := (mul_one p).symm
        _ ≤ p * (cnt + 9 * q * (Real.exp (lam * zAcc) / mAcc)) := mul_le_mul_of_nonneg_left hge1 hp
  | query M next ih =>
    intro acc p qProb zAcc mAcc cnt hp hqProb hcnt hacc hmAcc hrel hleg
    rcases hleg with ⟨hsymM, _, hnext⟩
    simp only [evalHS, protoBigCount, protoMartingale]
    have hacc' : ∀ N ∈ M :: acc, IsSymmetric N := by
      intro N hN; rcases List.mem_cons.mp hN with rfl | hmem
      · exact hsymM
      · exact hacc N hmem
    have hmAcc' : mAcc * mechTruncMgf M M_thr lam = ((M :: acc).map fun N => mechTruncMgf N M_thr lam).prod := by
      simp only [List.map_cons, List.prod_cons, hmAcc, mul_comm]
    calc ∑ i : Fin M.n, evalHS (Real.exp (3 * (ε + c))) (next i) (p * M.P i) (qProb * M.Q i)
        ≤ ∑ i : Fin M.n, (p * M.P i) *
            (protoBigCount M_thr (next i) (cnt + if isBig M M_thr i then 1 else 0) +
              9 * q * protoMartingale M_thr lam (next i) (zAcc + truncZ M M_thr i)
                (mAcc * mechTruncMgf M M_thr lam)) := by
          apply Finset.sum_le_sum; intro i _
          have hcnt' : (cnt + if isBig M M_thr i then 1 else 0) = 0 ∨
              1 ≤ cnt + if isBig M M_thr i then 1 else 0 := by
            rcases hcnt with rfl | h1
            · by_cases hb : isBig M M_thr i <;> simp [hb]
            · right; by_cases hb : isBig M M_thr i <;> simp [hb] <;> linarith
          have hrel' : cnt + (if isBig M M_thr i then 1 else 0) = 0 →
              p * M.P i = Real.exp (zAcc + truncZ M M_thr i) * (qProb * M.Q i) := by
            intro h0
            have hcnt0 : cnt = 0 := by
              rcases hcnt with rfl | h1
              · rfl
              · exfalso; by_cases hb : isBig M M_thr i <;> simp [hb] at h0 <;> linarith
            have hnb : ¬ isBig M M_thr i := by
              intro hb; rw [hcnt0, if_pos hb] at h0; linarith
            have hpq := hrel hcnt0
            by_cases hpi : 0 < M.P i
            · have hqi : 0 < M.Q i := by
                unfold isBig at hnb; push_neg at hnb
                exact lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hnb.1)
              have hz : truncZ M M_thr i = Real.log (M.P i / M.Q i) := by
                unfold truncZ; rw [if_pos ⟨hnb, hpi⟩]
              rw [hz, Real.exp_add, Real.exp_log (div_pos hpi hqi), hpq]
              field_simp [ne_of_gt hqi]
            · have hp0 : M.P i = 0 := le_antisymm (not_lt.mp hpi) (M.P_nonneg i)
              -- Since `¬ isBig M M_thr i`, `M.Q i ≤ exp M_thr * M.P i = 0`, so `M.Q i = 0`!
              exfalso; apply hnb
              by_cases hq0 : M.Q i = 0
              · exact Or.inl hq0
              · right; right; rw [hp0, mul_zero]
                exact lt_of_le_of_ne (M.Q_nonneg i) (Ne.symm hq0)
          exact ih i (M :: acc) (p * M.P i) (qProb * M.Q i) (zAcc + truncZ M M_thr i)
            (mAcc * mechTruncMgf M M_thr lam) (cnt + if isBig M M_thr i then 1 else 0)
            (mul_nonneg hp (M.P_nonneg i)) (mul_nonneg hqProb (M.Q_nonneg i)) hcnt' hacc' hmAcc' hrel' (hnext i)
      _ = p * ((∑ i : Fin M.n, M.P i * protoBigCount M_thr (next i) (cnt + if isBig M M_thr i then 1 else 0)) +
            9 * q * ∑ i : Fin M.n, M.P i * protoMartingale M_thr lam (next i) (zAcc + truncZ M M_thr i)
              (mAcc * mechTruncMgf M M_thr lam)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)

/-- Bounding `protoExpectedBigSum` along every legal branch by `8q` using Lemma 3! -/
private lemma protoExpectedBigSum_le {ε c δ : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hq4 : 4 * (δ / (1 - Real.exp (-c))) ≤ 1 / 2) :
    ∀ (proto : Protocol) (acc : List Mech),
      (∀ M ∈ acc, IsSymmetric M) →
      proto.IsNatLegalFrom ε δ acc →
      protoExpectedBigSum (ε + c) proto (acc.map fun M => bigProb M (ε + c)).sum ≤
        8 * (δ / (1 - Real.exp (-c)))
  | .halt, acc, hacc, hleg => by
      simp only [protoExpectedBigSum]
      have h := big_jump_sum_le hε (by linarith : ε < ε + c) acc hacc hleg (by
        have heq : ε - (ε + c) = -c := by ring
        rwa [heq])
      have heq : ε - (ε + c) = -c := by ring
      rwa [heq] at h
  | .query M next, acc, hacc, hleg => by
      rcases hleg with ⟨hsymM, _, hnext⟩
      simp only [protoExpectedBigSum]
      have hacc' : ∀ N ∈ M :: acc, IsSymmetric N := by
        intro N hN; rcases List.mem_cons.mp hN with rfl | hmem
        · exact hsymM
        · exact hacc N hmem
      calc ∑ i : Fin M.n, M.P i * protoExpectedBigSum (ε + c) (next i)
              ((acc.map fun N => bigProb N (ε + c)).sum + bigProb M (ε + c))
          ≤ ∑ i : Fin M.n, M.P i * (8 * (δ / (1 - Real.exp (-c)))) := by
            apply Finset.sum_le_sum; intro i _
            apply mul_le_mul_of_nonneg_left _ (M.P_nonneg i)
            have hsum_eq : (acc.map fun N => bigProb N (ε + c)).sum + bigProb M (ε + c) =
                ((M :: acc).map fun N => bigProb N (ε + c)).sum := by
              simp only [List.map_cons, List.sum_cons, add_comm]
            rw [hsum_eq]
            exact protoExpectedBigSum_le hε hc hq4 (next i) (M :: acc) hacc' (hnext i)
        _ = 8 * (δ / (1 - Real.exp (-c))) := by rw [← Finset.sum_mul, M.P_sum, one_mul]

/-- One-sided helper for Theorem A1. -/
private lemma nat_filter_constant_blowup_one_sided {ε c δ : ℝ} (hε : 0 < ε) (hc : 0 < c) (hδ : 0 < δ)
    (proto : Protocol) (hleg : proto.IsNatLegal ε δ) :
    proto.hockeyStick (Real.exp (3 * (ε + c))) ≤ (17 / (1 - Real.exp (-c))) * δ := by
  set q := δ / (1 - Real.exp (-c))
  have hc_pos : 0 < 1 - Real.exp (-c) := by
    have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h17q : (17 / (1 - Real.exp (-c))) * δ = 17 * q := by dsimp [q]; ring
  rw [h17q]
  by_cases hq4 : 4 * q ≤ 1 / 2
  · rw [protocol_hockeyStick_eq_evalHS]
    have htree := main_tree_bound hε hc hδ hq4 proto [] 1 1 0 1 0
      zero_le_one zero_le_one (Or.inl rfl) (by simp) (by simp) (by simp) hleg
    rw [one_mul, protoBigCount_eq_expectedBigSum, protoMartingale_eq_one, mul_one] at htree
    have hbig := protoExpectedBigSum_le hε hc hq4 proto [] (by simp) hleg
    simp only [List.map_nil, List.sum_nil] at hbig
    linarith
  · push_neg at hq4
    have hle1 : proto.hockeyStick (Real.exp (3 * (ε + c))) ≤ 1 :=
      protocol_hockeyStick_le_one proto (le_of_lt (Real.exp_pos _))
    linarith

/-- **Theorem A1 (Parametric Horizon-Free Constant-Factor Guarantee):**
For every `ε > 0`, slack `c > 0`, `δ > 0`, and any finite-horizon adaptive protocol `proto`
(of arbitrary depth `k`) accepted by `Nat_{L_sym, R_{ε,δ}}`, both directions satisfy
`H_{exp(3(ε + c))} ≤ (17 / (1 - exp(-c))) * δ` — completely independent of the horizon `k`
and with constant (non-logarithmic) `δ`-blowup! -/
theorem nat_filter_constant_blowup_param {ε c δ : ℝ} (hε : 0 < ε) (hc : 0 < c) (hδ : 0 < δ)
    (proto : Protocol) (hleg : proto.IsNatLegal ε δ) :
    proto.hockeyStick (Real.exp (3 * (ε + c))) ≤ (17 / (1 - Real.exp (-c))) * δ ∧
    proto.swap.hockeyStick (Real.exp (3 * (ε + c))) ≤ (17 / (1 - Real.exp (-c))) * δ :=
  ⟨nat_filter_constant_blowup_one_sided hε hc hδ proto hleg,
   nat_filter_constant_blowup_one_sided hε hc hδ proto.swap (isNatLegal_swap hleg)⟩

/-- **Theorem A2 (Universal Constant-Factor Guarantee — Direct Improvement of Regehr et al. Theorem 17):**
For every `ε > 0`, `δ > 0`, and any finite-horizon adaptive protocol `proto` accepted by
`Nat_{L_sym, R_{ε,δ}}`, `proto` satisfies `(3(ε + 1), 27δ)`-DP — reducing `χ` from
`O((log k + log(1 + 1/ε)) log(1/δ))` down to an explicit universal constant! -/
theorem nat_filter_universal_constant {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (proto : Protocol) (hleg : proto.IsNatLegal ε δ) :
    proto.hockeyStick (Real.exp (3 * (ε + 1))) ≤ 27 * δ ∧
    proto.swap.hockeyStick (Real.exp (3 * (ε + 1))) ≤ 27 * δ := by
  have h1 := nat_filter_constant_blowup_param hε zero_lt_one hδ proto hleg
  have hc_ge : (17 / 27 : ℝ) ≤ 1 - Real.exp (-1) := by
    have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : Real.exp (-1) < 10 / 27 := by
      rw [Real.exp_neg]
      calc (Real.exp 1)⁻¹ < (27 / 10 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
        _ = 10 / 27 := by norm_num
    linarith
  have hdiv : 17 / (1 - Real.exp (-1)) ≤ 27 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right hdiv (le_of_lt hδ)),
         h1.2.trans (mul_le_mul_of_nonneg_right hdiv (le_of_lt hδ))⟩

/-- **Theorem A3 (Horizon-Free Safe Natural Filter `SafeNat` for Medical AI & Federated Learning):**
For any target `(ε_tgt, δ_tgt)` (`ε_tgt > 0`, `δ_tgt > 0`) and any slack `η > 0`, running the
natural PLD filter at rescaled parameters `ε₀ = ε_tgt / (3(1 + η))` and
`δ₀ = ((1 - exp(-η ε₀)) / 17) * δ_tgt` certifies exact `(ε_tgt, δ_tgt)`-DP across arbitrarily many
adaptive symmetric queries (horizon `k` unknown in advance). -/
theorem safe_nat_filter_valid {ε_tgt δ_tgt η : ℝ} (hε : 0 < ε_tgt) (hδ : 0 < δ_tgt) (hη : 0 < η)
    (proto : Protocol)
    (hleg : proto.IsNatLegal (ε_tgt / (3 * (1 + η)))
      (((1 - Real.exp (-(η * (ε_tgt / (3 * (1 + η)))))) / 17) * δ_tgt)) :
    proto.hockeyStick (Real.exp ε_tgt) ≤ δ_tgt ∧
    proto.swap.hockeyStick (Real.exp ε_tgt) ≤ δ_tgt := by
  set ε₀ := ε_tgt / (3 * (1 + η))
  set c := η * ε₀
  have hε₀ : 0 < ε₀ := div_pos hε (by linarith)
  have hc : 0 < c := mul_pos hη hε₀
  have hc_pos : 0 < 1 - Real.exp (-c) := by
    have : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hδ₀ : 0 < ((1 - Real.exp (-c)) / 17) * δ_tgt := mul_pos (div_pos hc_pos (by norm_num)) hδ
  have hres := nat_filter_constant_blowup_param hε₀ hc hδ₀ proto hleg
  have h3 : 3 * (ε₀ + c) = ε_tgt := by
    dsimp [c, ε₀]; field_simp [ne_of_gt (by linarith : 0 < 3 * (1 + η))]
  have hd : (17 / (1 - Real.exp (-c))) * (((1 - Real.exp (-c)) / 17) * δ_tgt) = δ_tgt := by
    field_simp [ne_of_gt hc_pos]
  rw [h3, hd] at hres
  exact hres

end DPFilters
