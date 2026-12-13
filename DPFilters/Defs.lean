module
/- Copyright 2026 Romain Kocupyr.
Released under Apache 2.0 license as described at https://www.apache.org/licenses/LICENSE-2.0
-/
public import Mathlib

@[expose] public section
noncomputable section

namespace DPFilters

/-- A finite-support binary-hypothesis differential privacy mechanism (dominating pair `(P, Q)`). -/
structure Mech where
  n : ℕ
  P : Fin n → ℝ
  Q : Fin n → ℝ
  P_nonneg : ∀ i, 0 ≤ P i
  Q_nonneg : ∀ i, 0 ≤ Q i
  P_sum : ∑ i, P i = 1
  Q_sum : ∑ i, Q i = 1

namespace Mech

/-- The trivial (identity) mechanism revealing no information. -/
def id : Mech where
  n := 1
  P := fun _ => 1
  Q := fun _ => 1
  P_nonneg := fun _ => zero_le_one
  Q_nonneg := fun _ => zero_le_one
  P_sum := Fin.sum_univ_one (fun _ : Fin 1 => (1 : ℝ))
  Q_sum := Fin.sum_univ_one (fun _ : Fin 1 => (1 : ℝ))

/-- Swap the two hypotheses `P` and `Q`. -/
def swap (M : Mech) : Mech where
  n := M.n
  P := M.Q
  Q := M.P
  P_nonneg := M.Q_nonneg
  Q_nonneg := M.P_nonneg
  P_sum := M.Q_sum
  Q_sum := M.P_sum

@[simp]
lemma swap_swap (M : Mech) : M.swap.swap = M := by
  cases M; rfl

/-- Non-adaptive product composition `M₁ ⊗ M₂`. -/
def prod (M₁ M₂ : Mech) : Mech where
  n := M₁.n * M₂.n
  P := fun k => M₁.P (finProdFinEquiv.symm k).1 * M₂.P (finProdFinEquiv.symm k).2
  Q := fun k => M₁.Q (finProdFinEquiv.symm k).1 * M₂.Q (finProdFinEquiv.symm k).2
  P_nonneg := fun k => mul_nonneg (M₁.P_nonneg _) (M₂.P_nonneg _)
  Q_nonneg := fun k => mul_nonneg (M₁.Q_nonneg _) (M₂.Q_nonneg _)
  P_sum :=
    (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin M₁.n × Fin M₂.n => M₁.P p.1 * M₂.P p.2)).trans <|
      (Fintype.sum_prod_type (fun p : Fin M₁.n × Fin M₂.n => M₁.P p.1 * M₂.P p.2)).trans <|
        (Finset.sum_congr rfl fun i _ =>
          (Finset.mul_sum Finset.univ (fun j => M₂.P j) (M₁.P i)).symm.trans <|
            (congrArg (M₁.P i * ·) M₂.P_sum).trans (mul_one (M₁.P i))).trans M₁.P_sum
  Q_sum :=
    (Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin M₁.n × Fin M₂.n => M₁.Q p.1 * M₂.Q p.2)).trans <|
      (Fintype.sum_prod_type (fun p : Fin M₁.n × Fin M₂.n => M₁.Q p.1 * M₂.Q p.2)).trans <|
        (Finset.sum_congr rfl fun i _ =>
          (Finset.mul_sum Finset.univ (fun j => M₂.Q j) (M₁.Q i)).symm.trans <|
            (congrArg (M₁.Q i * ·) M₂.Q_sum).trans (mul_one (M₁.Q i))).trans M₁.Q_sum

/-- Non-adaptive product of a list of mechanisms. -/
def prodList : List Mech → Mech
  | [] => Mech.id
  | M :: Ms => M.prod (prodList Ms)

/-- Total `P`-probability mass on outcomes with exact likelihood ratio `P i / Q i = r` (with `Q i > 0`). -/
def pMassEq (M : Mech) (r : ℝ) : ℝ :=
  ∑ i : Fin M.n, if 0 < M.Q i ∧ M.P i = r * M.Q i then M.P i else 0

/-- Total `P`-probability mass on outcomes with `LR ≥ 1` (either `Q i = 0` or `P i ≥ Q i`). -/
def pMassGeOne (M : Mech) : ℝ :=
  ∑ i : Fin M.n, if M.Q i = 0 ∨ M.Q i ≤ M.P i then M.P i else 0

/-- Moment generating function `E_P[(P/Q)^λ]` (for mechanisms with `P ≪ Q`). -/
def mgf (M : Mech) (lam : ℝ) : ℝ :=
  ∑ i : Fin M.n, if 0 < M.P i then M.P i * (M.P i / M.Q i) ^ lam else 0

/-- Absolute continuity `P ≪ Q` on finite support. -/
def AbsCont (M : Mech) : Prop :=
  ∀ i : Fin M.n, 0 < M.P i → 0 < M.Q i

end Mech

/-- Hockey-stick divergence `H_γ(P ‖ Q) = ∑ max(0, P(i) - γ Q(i))`. -/
def hockeyStick (M : Mech) (γ : ℝ) : ℝ :=
  ∑ i : Fin M.n, max 0 (M.P i - γ * M.Q i)

/-- A mechanism has a symmetric PLD (`M ∈ L_sym`) iff `H_γ(P ‖ Q) = H_γ(Q ‖ P)` for all `γ > 0`. -/
def IsSymmetric (M : Mech) : Prop :=
  ∀ γ : ℝ, 0 < γ → hockeyStick M γ = hockeyStick M.swap γ

/-- A mechanism satisfies exact PLD ratio balance: `m_P(r) = r * m_P(r⁻¹)` for all `r > 0`. -/
def HasRatioBalance (M : Mech) : Prop :=
  ∀ r : ℝ, 0 < r → M.pMassEq r = r * M.pMassEq r⁻¹

/-- A finite-horizon adaptive interaction protocol tree with a privacy filter. -/
inductive Protocol : Type where
  | halt : Protocol
  | query (M : Mech) (next : Fin M.n → Protocol) : Protocol

namespace Protocol

/-- Maximum depth (number of adaptive rounds) of a protocol. -/
def depth : Protocol → ℕ
  | .halt => 0
  | .query M next => 1 + Finset.univ.sup (fun i : Fin M.n => (next i).depth)

/-- Swap the underlying secret hypothesis `P ↔ Q` in every query of the protocol. -/
def swap : Protocol → Protocol
  | .halt => .halt
  | .query M next => .query M.swap (fun i => (next i).swap)

/-- Exact list of `(P(π), Q(π))` probability pairs over all root-to-leaf transcripts `π`. -/
def transcripts : Protocol → List (ℝ × ℝ)
  | .halt => [(1, 1)]
  | .query M next =>
    (List.finRange M.n).flatMap fun i =>
      (next i).transcripts.map fun pq => (M.P i * pq.1, M.Q i * pq.2)

/-- Exact hockey-stick divergence `H_γ(P_adapt ‖ Q_adapt)` of the adaptive protocol transcript. -/
def hockeyStick (proto : Protocol) (γ : ℝ) : ℝ :=
  (proto.transcripts.map fun pq => max 0 (pq.1 - γ * pq.2)).sum

/-- Natural `(ε, δ)`-DP PLD filter acceptance invariant along every adaptive branch, starting from
accumulated prior mechanisms `acc`. -/
def IsNatLegalFrom (ε δ : ℝ) : List Mech → Protocol → Prop
  | acc, .halt => DPFilters.hockeyStick (Mech.prodList acc) (Real.exp ε) ≤ δ
  | acc, .query M next =>
    IsSymmetric M ∧
    DPFilters.hockeyStick (Mech.prodList (M :: acc)) (Real.exp ε) ≤ δ ∧
    ∀ i : Fin M.n, IsNatLegalFrom ε δ (M :: acc) (next i)

/-- A protocol is accepted by the natural `(ε, δ)`-DP PLD filter on symmetric queries (`Nat_{L_sym, R_{ε,δ}}`). -/
def IsNatLegal (ε δ : ℝ) (proto : Protocol) : Prop :=
  proto.IsNatLegalFrom ε δ []

/-- Adaptive MGF/Rényi filter legality: every query satisfies `P ≪ Q` and the cumulative product of
`E_P[(P/Q)^λ]` along every root-to-leaf path is bounded by `exp B`. -/
def IsMgfLegalFrom (lam B : ℝ) : ℝ → Protocol → Prop
  | prodAcc, .halt => prodAcc ≤ Real.exp B
  | prodAcc, .query M next =>
    M.AbsCont ∧
    prodAcc * M.mgf lam ≤ Real.exp B ∧
    ∀ i : Fin M.n, IsMgfLegalFrom lam B (prodAcc * M.mgf lam) (next i)

/-- A protocol is accepted by the adaptive MGF/Rényi privacy filter with order `lam` and budget `B`. -/
def IsMgfLegal (lam B : ℝ) (proto : Protocol) : Prop :=
  proto.IsMgfLegalFrom lam B 1

end Protocol

end DPFilters
