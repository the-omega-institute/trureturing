/- GID: D5/S3/Quantum/Measurement/Discrimination/WalshDiscrimination
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/WalshDiscrimination
   mirror-E: none(waiver:exact-marked-state-and-effect-proof)
   anchors: []
   utility: none
   digest: The weighted Walsh parity/deletion rank cap bounds attainable discrimination between actual finite flagged quantum states. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity

open scoped ComplexOrder BigOperators
open Matrix

namespace D5.S3.Quantum.Measurement.Discrimination.WalshDiscrimination

abbrev Op (ι : Type*) := Matrix ι ι ℂ

def Effect {ι : Type*} [DecidableEq ι] (E : Op ι) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

noncomputable def realDiag {ι : Type*} [DecidableEq ι] (d : ι → ℝ) : Op ι :=
  Matrix.diagonal fun i => (d i : ℂ)

private theorem realDiag_sub {ι : Type*} [DecidableEq ι] (d e : ι → ℝ) :
    realDiag d - realDiag e = realDiag (fun i => d i - e i) := by
  simp [realDiag, Matrix.diagonal_sub]

private theorem realDiag_one {ι : Type*} [DecidableEq ι] :
    realDiag (fun _ : ι => 1) = 1 := by simp [realDiag, Matrix.diagonal_one]

private theorem realDiag_psd {ι : Type*} [DecidableEq ι] (d : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) : (realDiag d).PosSemidef := by
  exact Matrix.posSemidef_diagonal_iff.mpr fun i =>
    Complex.nonneg_iff.mpr ⟨by simpa using hd i, by simp⟩

private theorem realDiag_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (realDiag d).trace = ((∑ i, d i) : ℝ) := by
  rw [realDiag, Matrix.trace_diagonal]
  exact (map_sum Complex.ofRealHom _ _).symm

private theorem score_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (E : Op ι) :
    ((realDiag d * E).trace).re = ∑ i, d i * (E i i).re := by
  simp only [Matrix.trace, Matrix.diag_apply, realDiag, Matrix.diagonal_mul]
  change Complex.reAddGroupHom (∑ i, (d i : ℂ) * E i i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]

private theorem effect_diag {ι : Type*} [DecidableEq ι] (E : Op ι) (hE : Effect E) (i : ι) :
    0 ≤ (E i i).re ∧ (E i i).re ≤ 1 := by
  have h₁ := (Complex.nonneg_iff.mp (hE.1.diag_nonneg (i := i))).1
  have h₂ := (Complex.nonneg_iff.mp (hE.2.diag_nonneg (i := i))).1
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at h₂
  exact ⟨h₁, sub_nonneg.mp h₂⟩

/-- The full quantum effect cone has the same attainable maximum for a real diagonal
    witness as the diagonal projector onto its positive entries. -/
theorem optimal_diagonal_witness {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (∀ E : Op ι, Effect E → ((realDiag d * E).trace).re ≤ ∑ i, max (d i) 0) ∧
    (∃ E : Op ι, Effect E ∧ ((realDiag d * E).trace).re = ∑ i, max (d i) 0) := by
  classical
  refine ⟨?_, ?_⟩
  · intro E hE
    rw [score_diag]
    apply Finset.sum_le_sum
    intro i _
    rcases effect_diag E hE i with ⟨lo,hi⟩
    by_cases hd : 0 ≤ d i
    · rw [max_eq_left hd]
      simpa using mul_le_mul_of_nonneg_left hi hd
    · rw [max_eq_right (le_of_not_ge hd)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) lo
  · let pick (i : ι) : ℝ := if 0 ≤ d i then 1 else 0
    refine ⟨realDiag pick, ⟨realDiag_psd _ (fun i => by unfold pick; split <;> norm_num), ?_⟩, ?_⟩
    · rw [← realDiag_one, realDiag_sub]
      exact realDiag_psd _ (fun i => by unfold pick; split <;> norm_num)
    · rw [score_diag]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hd : 0 ≤ d i
      · simp [realDiag, pick, hd]
      · simp [realDiag, pick, hd, max_eq_right (le_of_not_ge hd)]

def spin (j : Fin 2) : ℝ := if j = 0 then 1 else -1

/-- Two label-conditioned diagonal states with a physical two-level readout. -/
noncomputable def flagState {ι : Type*} [DecidableEq ι] (μ f : ι → ℝ) (label : Fin 2) :
    Op (ι × Fin 2) :=
  realDiag fun (i,j) => (μ i + spin label * spin j * f i) / 2

theorem flagState_density {ι : Type*} [Fintype ι] [DecidableEq ι] (μ f : ι → ℝ)
    (hf : ∀ i, |f i| ≤ μ i) (hμ : (∑ i, μ i) = 1) (label : Fin 2) :
    (flagState μ f label).PosSemidef ∧ (flagState μ f label).trace = 1 := by
  constructor
  · apply realDiag_psd
    rintro ⟨i,j⟩
    have lo := (abs_le.mp (hf i)).1
    have hi := (abs_le.mp (hf i)).2
    dsimp
    unfold spin
    split <;> split <;> linarith
  · unfold flagState
    rw [realDiag_trace, Fintype.sum_prod_type]
    have h : (∑ i : ι, ∑ j : Fin 2, (μ i + spin label * spin j * f i) / 2) = 1 := by
      rw [← hμ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp [spin]
      ring
    rw [h]
    norm_num

noncomputable def biasScore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ f : ι → ℝ) (E : Op (ι × Fin 2)) : ℝ :=
  (((flagState μ f 0 - flagState μ f 1) * E).trace).re

/-- Optimal equal-prior success is half of one plus the displayed bias. -/
theorem optimal_flag_bias {ι : Type*} [Fintype ι] [DecidableEq ι] (μ f : ι → ℝ) :
    (∀ E, Effect E → biasScore μ f E ≤ ∑ i, |f i|) ∧
    (∃ E, Effect E ∧ biasScore μ f E = ∑ i, |f i|) := by
  have hstate : flagState μ f 0 - flagState μ f 1 =
      realDiag (fun p : ι × Fin 2 => spin p.2 * f p.1) := by
    unfold flagState
    rw [realDiag_sub]
    congr 1
    funext p
    by_cases h : p.2 = 0 <;> simp [spin, h, show (1 : Fin 2) ≠ 0 by decide] <;> ring

  have hsum : (∑ p : ι × Fin 2, max (spin p.2 * f p.1) 0) = ∑ i, |f i| := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_two]
    have s0 : spin 0 = 1 := by simp [spin]
    have s1 : spin 1 = -1 := by simp [spin, show (1 : Fin 2) ≠ 0 by decide]
    rw [s0, s1, one_mul, neg_one_mul]
    rcases le_total 0 (f i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -f i ≤ 0), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -f i), abs_of_nonpos h, zero_add]
  simpa only [biasScore, hstate, hsum] using
    optimal_diagonal_witness (fun p : ι × Fin 2 => spin p.2 * f p.1)


open D5.S3.Combinatorics.SubspaceCodes.WeightedCircuitParity

/-- Condition on the second record agreeing or disagreeing with the first. -/
def selected (same : Bool) (a b x : ℝ) (j : Fin 2) : ℝ :=
  x + spin j * (a + if same then b else -b)

def erased (a x : ℝ) (j : Fin 2) : ℝ := x + spin j * a

private theorem avg_selected_minus_erased (same : Bool) (a b x : ℝ)
    (hb : 0 ≤ b) (hab : b ≤ a) :
    (∑ j, |selected same a b x j|) / 2 - (∑ j, |erased a x j|) / 2 =
      (if same then pairParity a b x else -pairParity a b x) + discardTent a b x := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have s0 : spin 0 = 1 := by simp [spin]
  have s1 : spin 1 = -1 := by simp [spin, show (1 : Fin 2) ≠ 0 by decide]
  have h := discardTent_actual a b x hb hab
  cases same <;>
    simp only [selected, erased, s0, s1, one_mul, neg_one_mul, Bool.false_eq_true, ↓reduceIte] <;>
    unfold pairParity <;>
    simp only [← sub_eq_add_neg, ← sub_eq_add_neg, neg_add_eq_sub] <;>
    rw [show x + a + b = x + (a+b) by ring,
      show x + a - b = x + (a-b) by ring,
      show x - a + b = x - (a-b) by ring,
      show x - a - b = x - (a+b) by ring] at h <;>
    linarith

/-- Erasing the second sign from an independently flagged state gives the
    same matrix as summing its two diagonal blocks, including off-diagonal entries. -/
theorem forget_flag_state {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    (μ f : ι × κ → ℝ) (label : Fin 2) :
    (fun (p q : ι × Fin 2) =>
       ∑ k : κ, flagState μ f label ((p.1,k),p.2) ((q.1,k),q.2)) =
       flagState (fun i => ∑ k : κ, μ (i,k)) (fun i => ∑ k : κ, f (i,k)) label := by
  ext p q
  by_cases hp : p = q
  · subst q
    simp only [flagState, realDiag, Matrix.diagonal_apply_eq]
    change (∑ k : κ, Complex.ofRealHom ((μ (p.1,k) + spin label * spin p.2 * f (p.1,k))/2)) = _
    rw [← map_sum Complex.ofRealHom]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.mul_sum]
    rfl
  · have hk (k : κ) : ((p.1,k),p.2) ≠ ((q.1,k),q.2) := by
      intro h
      exact hp (Prod.ext (congrArg (fun z : (ι × κ) × Fin 2 => z.1.1) h) (congrArg (fun z : (ι × κ) × Fin 2 => z.2) h))
    simp only [flagState, realDiag, Matrix.diagonal_apply_ne _ hp,
      Matrix.diagonal_apply_ne _ (hk _), Finset.sum_const_zero]

variable {α : Type*} [Fintype α] [DecidableEq α]
abbrev Flag (α : Type*) := Finset α × Fin 2

/-- Uniform mark and sign flags; the nontrivial readout remains a physical bit. -/
noncomputable def markMass (α : Type*) [Fintype α] : Flag α → ℝ :=
  fun _ => 1 / (2 * (Fintype.card (Finset α) : ℝ))

noncomputable def retainedBias (a b t c : ℝ) (w : α → ℝ) (p : ℕ) : Flag α → ℝ :=
  fun (U,j) => markMass α (U,j) * (selected (decide (U.card % 2 = p)) a b (signedShift t w U) j) / c

noncomputable def forgottenBias (a t c : ℝ) (w : α → ℝ) : Flag α → ℝ :=
  fun (U,j) => markMass α (U,j) * erased a (signedShift t w U) j / c

private theorem card_pos_finset (α : Type*) [Fintype α] :
    (0 : ℝ) < Fintype.card (Finset α) := by
  exact_mod_cast Fintype.card_pos (α := Finset α)

private theorem mass_pos (α : Type*) [Fintype α] (i : Flag α) : 0 < markMass α i := by
  unfold markMass
  exact one_div_pos.mpr (mul_pos (by norm_num) (card_pos_finset α))

theorem markMass_sum (α : Type*) [Fintype α] :
    (∑ i : Flag α, markMass α i) = 1 := by
  simp only [markMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have h := (card_pos_finset α).ne'
  field_simp

/-- The independent unobserved second bit cancels exactly in the physical
    marginal, not by replacing a rounded scalar. -/
theorem forgotten_is_actual_marginal
    (a b t c : ℝ) (w : α → ℝ) (label : Fin 2) :
    let μ := fun i : Flag α × Fin 2 => markMass α i.1 / 2
    let f := fun i : Flag α × Fin 2 =>
      μ i * (erased a (signedShift t w i.1.1) i.1.2 + spin i.2 * b) / c
    (fun (s r : Flag α × Fin 2) =>
      ∑ k : Fin 2, flagState μ f label ((s.1,k),s.2) ((r.1,k),r.2)) =
       flagState (markMass α) (forgottenBias a t c w) label := by
  dsimp only
  rw [forget_flag_state]
  congr 1 <;> funext i <;> rw [Fin.sum_univ_two]
  · ring
  · simp [spin, forgottenBias, show (1 : Fin 2) ≠ 0 by decide]
    ring

theorem marked_density (a b t c : ℝ) (w : α → ℝ) (p : ℕ)
    (hc : 0 < c) (h : ∀ U j,
      |selected (decide (U.card % 2 = p)) a b (signedShift t w U) j| ≤ c)
    (label : Fin 2) :
    (flagState (markMass α) (retainedBias a b t c w p) label).PosSemidef ∧
    (flagState (markMass α) (retainedBias a b t c w p) label).trace = 1 := by
  apply flagState_density _ _ _ (markMass_sum α)
  rintro ⟨U,j⟩
  rw [retainedBias, abs_div, abs_mul, abs_of_pos (mass_pos α _), abs_of_pos hc, div_le_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (h U j) (mass_pos α _).le

theorem forgotten_density (a t c : ℝ) (w : α → ℝ)
    (hc : 0 < c) (h : ∀ U j, |erased a (signedShift t w U) j| ≤ c)
    (label : Fin 2) :
    (flagState (markMass α) (forgottenBias a t c w) label).PosSemidef ∧
    (flagState (markMass α) (forgottenBias a t c w) label).trace = 1 := by
  apply flagState_density _ _ _ (markMass_sum α)
  rintro ⟨U,j⟩
  rw [forgottenBias, abs_div, abs_mul, abs_of_pos (mass_pos α _), abs_of_pos hc, div_le_iff₀ hc]
  exact mul_le_mul_of_nonneg_left (h U j) (mass_pos α _).le

omit [DecidableEq α] in
private theorem marked_rank_difference (a b t c : ℝ) (w : α → ℝ) (p : ℕ)
    (hc : 0 < c) (hb : 0 ≤ b) (hab : b ≤ a) :
    (∑ i, |retainedBias a b t c w p i|) - ∑ i, |forgottenBias a t c w i| =
      (∑ U : Finset α, ((if U.card % 2 = p then pairParity a b (signedShift t w U)
          else -pairParity a b (signedShift t w U)) +
        discardTent a b (signedShift t w U))) / ((Fintype.card (Finset α) : ℝ)*c) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro U _
  simp only [retainedBias, forgottenBias, abs_div, abs_mul, abs_of_pos hc,
    markMass, abs_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (card_pos_finset α), ← Finset.sum_div, ← Finset.mul_sum]
  have he := avg_selected_minus_erased (decide (U.card % 2 = p)) a b (signedShift t w U) hb hab
  simp only [decide_eq_true_eq] at he
  rw [← he]
  have hN := (card_pos_finset α).ne'
  field_simp


/-- A literal weighted-cube rank cap on optimal quantum discrimination.
    The selected and independently erased experiments each optimize over all
    effects. The finite upper bound and both optima use the same physical states. -/
theorem physical_marked_rank_cap (a b t c : ℝ) (w : α → ℝ) (p M : ℕ)
    (hc : 0 < c) (hb : 0 ≤ b) (hab : b ≤ a) (hw : ∀ i, a ≤ w i)
    (hr : ∀ k ≤ Fintype.card α, k % 2 = p → (Fintype.card α).choose k ≤ M) :
    ∃ EF EG : Op (Flag α × Fin 2), Effect EF ∧ Effect EG ∧
      (∀ E, Effect E → biasScore (markMass α) (retainedBias a b t c w p) E ≤
        biasScore (markMass α) (retainedBias a b t c w p) EF) ∧
      (∀ E, Effect E → biasScore (markMass α) (forgottenBias a t c w) E ≤
        biasScore (markMass α) (forgottenBias a t c w) EG) ∧
      biasScore (markMass α) (retainedBias a b t c w p) EF -
        biasScore (markMass α) (forgottenBias a t c w) EG ≤
          ((M : ℝ)*b) / ((Fintype.card (Finset α) : ℝ)*c) := by
  obtain ⟨hF,EF,hEF,eF⟩ := optimal_flag_bias (markMass α) (retainedBias a b t c w p)
  obtain ⟨hG,EG,hEG,eG⟩ := optimal_flag_bias (markMass α) (forgottenBias a t c w)
  refine ⟨EF, EG, hEF, hEG, ?_, ?_, ?_⟩
  · intro E hE
    rw [eF]
    exact hF E hE
  · intro E hE
    rw [eG]
    exact hG E hE
  · rw [eF, eG, marked_rank_difference a b t c w p hc hb hab]
    exact div_le_div_of_nonneg_right (weightedCubeParityDiscard a b t hb hab w hw p M hr)
      (mul_pos (card_pos_finset α) hc).le

private theorem abs_spin (j : Fin 2) : |spin j| = 1 := by
  unfold spin
  split <;> norm_num

private theorem abs_selected (same : Bool) (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ j, |selected same a b x j| ≤ |x| + a+b := by
  intro j
  unfold selected
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_spin, one_mul, add_assoc]
  apply add_le_add_right
  refine (abs_add_le ..).trans_eq ?_
  cases same <;> simp [abs_of_nonneg ha, abs_of_nonneg hb]

/-- The input-only scale gives valid density matrices for every experiment:
    selected, erased, and the physical independent state before its partial trace. -/
theorem all_experiments_density (a b t c : ℝ) (w : α → ℝ) (p : ℕ)
    (hc : 0 < c) (hb : 0 ≤ b) (hab : b ≤ a)
    (h : ∀ U : Finset α, |signedShift t w U| + a + b ≤ c)
    (label : Fin 2) :
    let μ := fun i : Flag α × Fin 2 => markMass α i.1 / 2
    let f := fun i : Flag α × Fin 2 =>
      μ i * (erased a (signedShift t w i.1.1) i.1.2 + spin i.2 * b) / c
    ((flagState (markMass α) (retainedBias a b t c w p) label).PosSemidef ∧
       (flagState (markMass α) (retainedBias a b t c w p) label).trace = 1) ∧
    ((flagState (markMass α) (forgottenBias a t c w) label).PosSemidef ∧
       (flagState (markMass α) (forgottenBias a t c w) label).trace = 1) ∧
    ((flagState μ f label).PosSemidef ∧ (flagState μ f label).trace = 1) := by
  dsimp only
  have ha := hb.trans hab
  have he (x : ℝ) (j : Fin 2) : |erased a x j| ≤ |x| + a := by
    unfold erased
    refine (abs_add_le ..).trans_eq ?_
    rw [abs_mul, abs_spin, one_mul, abs_of_nonneg ha]
  refine ⟨marked_density a b t c w p hc (fun U j => ?_) label,
    forgotten_density a t c w hc (fun U j => ?_) label, ?_⟩
  · exact (abs_selected _ _ _ _ ha hb j).trans (h U)
  · linarith [he (signedShift t w U) j, h U]
  · apply flagState_density
    · intro i
      have hμ : 0 < markMass α i.1 / 2 := div_pos (mass_pos _ _) (by norm_num)
      rw [abs_div, abs_mul, abs_of_pos hμ, abs_of_pos hc, div_le_iff₀ hc]
      apply mul_le_mul_of_nonneg_left _ hμ.le
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_spin, one_mul, abs_of_nonneg hb]
      linarith [he (signedShift t w i.1.1) i.1.2,h i.1.1]
    · rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      simpa only [add_halves] using markMass_sum α

theorem equal_prior_success {ι : Type*} [Fintype ι] [DecidableEq ι] (μ f : ι → ℝ)
    (E : Op (ι × Fin 2)) (hμ : (∑ i, μ i) = 1) :
    (((flagState μ f 0 * E).trace).re + ((flagState μ f 1 * (1-E)).trace).re) / 2 =
      (1 + biasScore μ f E) / 2 := by
  have ht : (flagState μ f 1).trace = 1 := by
    unfold flagState
    rw [realDiag_trace, Fintype.sum_prod_type]
    have h : (∑ i : ι, ∑ j : Fin 2, (μ i+spin 1 * spin j * f i)/2) = 1 := by
      rw [← hμ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp [spin]
      ring
    rw [h]
    norm_num
  simp only [biasScore, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub,
    Complex.sub_re, ht, Complex.one_re]
  ring

#print axioms equal_prior_success
#print axioms all_experiments_density
#print axioms physical_marked_rank_cap
#print axioms forgotten_is_actual_marginal
#print axioms marked_density
#print axioms forgotten_density
#print axioms optimal_flag_bias
end D5.S3.Quantum.Measurement.Discrimination.WalshDiscrimination
