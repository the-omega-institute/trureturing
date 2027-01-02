/- GID: D5/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/SteeringCyclicBalance
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Order, mathlib/module/Mathlib.Analysis.Matrix.PosDef]
   utility: none
   digest: Complete positive cyclic measurement balancing, zero-sum dummy effects and exact assisted/single-system score conversion of positive steering witnesses. -/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra
noncomputable section
namespace D5.S3.Quantum.Measurement.Discrimination.SteeringCyclicBalance

variable {d Y G : Type*} [Fintype d] [DecidableEq d]
  [Fintype Y] [Nonempty Y] [Fintype G] [AddGroup G] [DecidableEq G]

/-- Literal real Born pairing of an effect and a possibly subnormalized state. -/
def born (A ρ : Matrix d d ℂ) : ℝ := (A*ρ).trace.re

theorem born_add (A B ρ : Matrix d d ℂ) : born (A+B) ρ=born A ρ+born B ρ := by
  simp only [born,add_mul,Matrix.trace_add,Complex.add_re]

omit [DecidableEq d] in
theorem born_smul (c : ℝ) (A ρ : Matrix d d ℂ) : born (c • A) ρ=c*born A ρ := by
  rw [born,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re]
  rfl

omit [DecidableEq d] in
theorem born_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    born (∑ i ∈ s,A i) ρ=∑ i ∈ s,born (A i) ρ := by
  simp only [born,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]

omit [DecidableEq d] in
theorem born_sum_right {ι : Type*} (s : Finset ι) (A : Matrix d d ℂ) (ρ : ι → Matrix d d ℂ) :
    born A (∑ i ∈ s,ρ i)=∑ i ∈ s,born A (ρ i) := by
  simp only [born,Finset.mul_sum,Matrix.trace_sum,Complex.re_sum]

omit [DecidableEq d] in
theorem born_neg (A ρ : Matrix d d ℂ) : born (-A) ρ= -born A ρ := by
  simp only [born,neg_mul,Matrix.trace_neg,Complex.neg_re]

theorem born_zero_left (ρ : Matrix d d ℂ) : born 0 ρ=0 := by simp [born]
theorem born_zero_right (A : Matrix d d ℂ) : born A 0=0 := by simp [born]
theorem born_one (ρ : Matrix d d ℂ) : born 1 ρ=ρ.trace.re := by simp [born]

theorem born_nonnegative (A ρ : Matrix d d ℂ) (hA : A.PosSemidef) (hρ : ρ.PosSemidef) :
    0≤born A ρ := by
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [star_eq_conjTranspose] at hS
  have ht : 0≤trace (A*ρ) := by
    calc
      0 ≤ trace (S*ρ*Sᴴ) := (hρ.mul_mul_conjTranspose_same S).trace_nonneg
      _ = trace (A*ρ) := by rw [trace_mul_comm (S*ρ) Sᴴ,←mul_assoc,←hS]
  exact (Complex.nonneg_iff.mp ht).1

/-- Positive sum of the original witness effects at one setting. -/
def witnessSum (u : Finset G) (F : Y → G → Matrix d d ℂ) (y : Y) : Matrix d d ℂ :=
  ∑ b ∈ u,F y b

omit [Fintype d] [DecidableEq d] [Fintype Y] [Nonempty Y] [Fintype G] [AddGroup G] in
theorem witness_sum_psd (u : Finset G) (F : Y → G → Matrix d d ℂ)
    (hF : ∀ y b,b∈u → (F y b).PosSemidef) (y : Y) : (witnessSum u F y).PosSemidef := by
  unfold witnessSum
  induction u using Finset.induction_on with
  | empty => simp; exact Matrix.PosSemidef.zero
  | @insert b s hbs ih =>
    rw [Finset.sum_insert hbs]
    exact (hF y b (Finset.mem_insert_self b s)).add (ih (fun y' a ha => hF y' a (Finset.mem_insert_of_mem ha)))

/-- Spread the negative witness-sum equally over every dummy label. -/
def balancedWitness (u : Finset G) (F : Y → G → Matrix d d ℂ) (y : Y) (b : G) : Matrix d d ℂ :=
  if b∈u then F y b else -(((uᶜ).card:ℝ)⁻¹ • witnessSum u F y)

omit [Fintype d] [DecidableEq d] [Fintype Y] [Nonempty Y] [AddGroup G] in
theorem balanced_original (u : Finset G) (F : Y → G → Matrix d d ℂ) (y : Y)
    (b : G) (hb : b∈u) : balancedWitness u F y b=F y b := by simp [balancedWitness,hb]

omit [Fintype d] [DecidableEq d] [Fintype Y] [Nonempty Y] [AddGroup G] in
theorem balanced_dummy (u : Finset G) (F : Y → G → Matrix d d ℂ) (y : Y)
    (b : G) (hb : b∉u) :
    balancedWitness u F y b= -(((uᶜ).card:ℝ)⁻¹ • witnessSum u F y) := by simp [balancedWitness,hb]

omit [Fintype d] [DecidableEq d] [Fintype Y] [Nonempty Y] [AddGroup G] in
/-- Dummy dilution enforces the required exact zero total witness matrix. -/
theorem balanced_sum_zero (u : Finset G) (F : Y → G → Matrix d d ℂ)
    (hu : 0<(uᶜ).card) (y : Y) :
    ∑ b,balancedWitness u F y b=0 := by
  classical
  rw [←Finset.sum_add_sum_compl u]
  have h1 : (∑ b∈u,balancedWitness u F y b)=witnessSum u F y := by
    apply Finset.sum_congr rfl
    intro b hb
    exact balanced_original u F y b hb
  have h2 : (∑ b∈uᶜ,balancedWitness u F y b)=
      (uᶜ).card • (-(((uᶜ).card:ℝ)⁻¹ • witnessSum u F y)) := by
    rw [←Finset.sum_const]
    apply Finset.sum_congr rfl
    intro b hb
    exact balanced_dummy u F y b (Finset.mem_compl.mp hb)
  rw [h1,h2,←Nat.cast_smul_eq_nsmul ℝ,smul_neg,smul_smul]
  have hn : ((uᶜ).card:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hu
  rw [mul_inv_cancel₀ hn,one_smul,add_neg_cancel]

omit [Fintype d] [Fintype Y] [Nonempty Y] [AddGroup G] in
/-- A positive scalar shift dominates the negative dummy effect and preserves
    positive original effects. -/
theorem balanced_shift_psd (u : Finset G) (F : Y → G → Matrix d d ℂ) (c : ℝ)
    (hc : 0≤c) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (hbound : ∀ y,(c • (1:Matrix d d ℂ)-((uᶜ).card:ℝ)⁻¹ • witnessSum u F y).PosSemidef)
    (y : Y) (b : G) : (balancedWitness u F y b+c • (1:Matrix d d ℂ)).PosSemidef := by
  by_cases hb : b∈u
  · rw [balanced_original u F y b hb]
    exact (hF y b hb).add (Matrix.PosSemidef.one.smul hc)
  · rw [balanced_dummy u F y b hb,add_comm,←sub_eq_add_neg]
    exact hbound y

omit [DecidableEq G] in
/-- Translation in the hidden-label group is a literal bijection of all labels. -/
theorem sum_translate {M : Type*} [AddCommMonoid M] (f : G → M) (x : G) :
    (∑ j,f (x+j))=∑ b,f b := by
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro j
  rfl

omit [DecidableEq G] in
theorem sum_translate_right {M : Type*} [AddCommMonoid M] (f : G → M) (j : G) :
    (∑ x,f (x+j))=∑ b,f b := by
  apply Fintype.sum_equiv (Equiv.addRight j)
  intro x
  rfl

/-- The common normalization of the measurement effects. -/
def denominator (c : ℝ) : ℝ := (Fintype.card Y:ℝ)*(Fintype.card G:ℝ)*c

omit [DecidableEq G] in
theorem denominator_positive (c : ℝ) (hc : 0<c) :
    0<denominator (Y:=Y) (G:=G) c := by
  unfold denominator
  have hy : 0<(Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  have hg : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  positivity

/-- The actual destructive measurement associated with each hidden label x,
    returning a pair (y,j), not a subnormalized instrument. -/
def measurementEffect (Gm : Y → G → Matrix d d ℂ) (c : ℝ)
    (x : G) (a : Y×G) : Matrix d d ℂ :=
  (denominator (Y:=Y) (G:=G) c)⁻¹ • (Gm a.1 (x+a.2)+c • (1:Matrix d d ℂ))

omit [Fintype d] [DecidableEq G] in
theorem measurement_effect_psd (Gm : Y → G → Matrix d d ℂ) (c : ℝ) (hc : 0<c)
    (hpos : ∀ y b,(Gm y b+c • (1:Matrix d d ℂ)).PosSemidef)
    (x : G) (a : Y×G) : (measurementEffect Gm c x a).PosSemidef :=
  (hpos a.1 (x+a.2)).smul (inv_nonneg.mpr (denominator_positive c hc).le)

omit [Fintype d] [DecidableEq G] in
/-- Every hidden measurement has the same complete normalized outcome sum. -/
theorem measurement_complete_nested (Gm : Y → G → Matrix d d ℂ) (c : ℝ) (hc : 0<c)
    (hz : ∀ y,∑ b,Gm y b=0) (x : G) :
    ∑ y,∑ j,measurementEffect Gm c x (y,j)=1 := by
  unfold measurementEffect
  simp only [←Finset.smul_sum,Finset.sum_add_distrib]
  have hzero : (∑ y,∑ j,Gm y (x+j))=0 := by
    apply Finset.sum_eq_zero
    intro y _
    rw [sum_translate,hz]
  rw [hzero,zero_add]
  simp only [Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have hscalar : c*((Fintype.card Y:ℝ)*(Fintype.card G:ℝ))=denominator (Y:=Y) (G:=G) c := by
    unfold denominator
    ring
  rw [hscalar,inv_mul_cancel₀ (denominator_positive (Y:=Y) (G:=G) c hc).ne',one_smul]


omit [Fintype d] [DecidableEq G] in
/-- Exact original POVM outcome-set normalization. -/
theorem measurement_complete (Gm : Y → G → Matrix d d ℂ) (c : ℝ) (hc : 0<c)
    (hz : ∀ y,∑ b,Gm y b=0) (x : G) :
    ∑ a : Y×G,measurementEffect Gm c x a=1 := by
  rw [Fintype.sum_prod_type]
  exact measurement_complete_nested Gm c hc hz x

omit [Fintype d] in
/-- Fully normalized positive matrix POVM for every hidden label. -/
theorem physical_balanced_measurement (u : Finset G) (F : Y → G → Matrix d d ℂ)
    (c : ℝ) (hc : 0<c) (hu : 0<(uᶜ).card)
    (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (hbound : ∀ y,(c • (1:Matrix d d ℂ)-((uᶜ).card:ℝ)⁻¹ • witnessSum u F y).PosSemidef) :
    (∀ x a,(measurementEffect (balancedWitness u F) c x a).PosSemidef) ∧
    (∀ x,∑ a : Y×G,measurementEffect (balancedWitness u F) c x a=1) := by
  constructor
  · intro x a
    exact measurement_effect_psd _ _ hc (balanced_shift_psd u F c hc.le hF hbound) x a
  · intro x
    exact measurement_complete _ _ hc (balanced_sum_zero u F hu) x

/-- Maximal original witness value at one setting for a fixed quantum state. -/
def originalMax (u : Finset G) (hu : u.Nonempty) (F : Y → G → Matrix d d ℂ)
    (ρ : Matrix d d ℂ) (y : Y) : ℝ := u.sup' hu (fun b => born (F y b) ρ)

omit [Fintype Y] [Nonempty Y] [Fintype G] [AddGroup G] [DecidableEq G] in
theorem original_max_nonnegative (u : Finset G) (hu : u.Nonempty)
    (F : Y → G → Matrix d d ℂ) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (y : Y) :
    0≤originalMax u hu F ρ y := by
  obtain ⟨b,hb⟩ := hu
  exact (born_nonnegative _ _ (hF y b hb) hρ).trans
    (Finset.le_sup' (fun b => born (F y b) ρ) hb)

omit [Fintype Y] [Nonempty Y] [AddGroup G] in
theorem balanced_value_le_max (u : Finset G) (hu : u.Nonempty)
    (F : Y → G → Matrix d d ℂ) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (y : Y) (b : G) :
    born (balancedWitness u F y b) ρ ≤ originalMax u hu F ρ y := by
  by_cases hb : b∈u
  · rw [balanced_original u F y b hb]
    exact Finset.le_sup' (fun b => born (F y b) ρ) hb
  · rw [balanced_dummy u F y b hb,born_neg,born_smul]
    have hn := born_nonnegative _ _ (witness_sum_psd u F hF y) hρ
    have hh : 0≤((uᶜ).card:ℝ)⁻¹ := by positivity
    exact (neg_nonpos.mpr (mul_nonneg hh hn)).trans
      (original_max_nonnegative u hu F hF ρ hρ y)

omit [Fintype Y] [Nonempty Y] in
/-- The negative dummy labels do not change the attained classical maximum. -/
theorem balanced_max_exact (u : Finset G) (hu : u.Nonempty)
    (F : Y → G → Matrix d d ℂ) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (y : Y) :
    (Finset.univ.sup' Finset.univ_nonempty (fun b => born (balancedWitness u F y b) ρ))=
      originalMax u hu F ρ y := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun b _ => balanced_value_le_max u hu F hF ρ hρ y b)
  · obtain ⟨b,hb,hbmax⟩ := Finset.exists_mem_eq_sup' hu (fun b => born (F y b) ρ)
    unfold originalMax
    rw [hbmax,←balanced_original u F y b hb]
    exact Finset.le_sup' (fun b => born (balancedWitness u F y b) ρ) (Finset.mem_univ b)

/-- Uniform hidden-label prior times the literal event Born probability. -/
def decoderValue (Gm : Y → G → Matrix d d ℂ) (c : ℝ) (ρ : Matrix d d ℂ)
    (x : G) (a : Y×G) : ℝ :=
  (Fintype.card G:ℝ)⁻¹ * born (measurementEffect Gm c x a) ρ

def scoreFactor (c : ℝ) : ℝ :=
  (Fintype.card G:ℝ)⁻¹ * (denominator (Y:=Y) (G:=G) c)⁻¹

omit [DecidableEq G] in
theorem score_factor_positive (c : ℝ) (hc : 0<c) : 0<scoreFactor (Y:=Y) (G:=G) c := by
  have hG : 0<(Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.mpr hG) (inv_pos.mpr (denominator_positive c hc))

omit [Nonempty Y] [DecidableEq G] in
theorem decoder_value_expand (Gm : Y → G → Matrix d d ℂ) (c : ℝ) (ρ : Matrix d d ℂ)
    (x : G) (y : Y) (j : G) :
    decoderValue Gm c ρ x (y,j)=scoreFactor (Y:=Y) (G:=G) c *
      (born (Gm y (x+j)) ρ+c*ρ.trace.re) := by
  simp only [decoderValue,measurementEffect,born_smul,born_add,born_one,scoreFactor]
  ring

/-- Exact pointwise max-guess probability for every returned outcome, with
    translation surjectivity and literal negative-dummy suppression. -/
theorem classical_outcome_max (u : Finset G) (hu : u.Nonempty)
    (F : Y → G → Matrix d d ℂ) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (hr : ρ.trace.re=1)
    (c : ℝ) (hc : 0<c) (y : Y) (j : G) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun x => decoderValue (balancedWitness u F) c ρ x (y,j)) =
    scoreFactor (Y:=Y) (G:=G) c*(originalMax u hu F ρ y+c) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x _
    rw [decoder_value_expand,hr,mul_one]
    exact mul_le_mul_of_nonneg_left
      (by linarith [balanced_value_le_max u hu F hF ρ hρ y (x+j)])
      (score_factor_positive c hc).le
  · obtain ⟨b,hb,hbmax⟩ := Finset.exists_mem_eq_sup' hu (fun b => born (F y b) ρ)
    have hh := Finset.le_sup' (s:=Finset.univ)
      (fun x => decoderValue (balancedWitness u F) c ρ x (y,j)) (Finset.mem_univ (b-j))
    rw [decoder_value_expand,hr,mul_one,sub_add_cancel,balanced_original u F y b hb] at hh
    unfold originalMax
    rw [hbmax]
    exact hh

omit [Nonempty Y] [DecidableEq G] in
/-- Exact cancellation of the q priori weight after summing q cyclic copies. -/
theorem translated_score_factor (c : ℝ) :
    (Fintype.card G:ℝ)*scoreFactor (Y:=Y) (G:=G) c =
      (denominator (Y:=Y) (G:=G) c)⁻¹ := by
  unfold scoreFactor
  have hG : (Fintype.card G:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [←mul_assoc,mul_inv_cancel₀ hG,one_mul]

/-- Optimized classical decoder score for a fixed input density matrix. -/
def classicalScore (Gm : Y → G → Matrix d d ℂ) (c : ℝ) (ρ : Matrix d d ℂ) : ℝ :=
  ∑ y,∑ j,Finset.univ.sup' Finset.univ_nonempty
      (fun x => decoderValue Gm c ρ x (y,j))

/-- Exact affine conversion of the classical optimized score at any input state
    (the subsequent maximization over all density matrices preserves it). -/
theorem classical_score_exact (u : Finset G) (hu : u.Nonempty)
    (F : Y → G → Matrix d d ℂ) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (hr : ρ.trace.re=1)
    (c : ℝ) (hc : 0<c) :
    classicalScore (balancedWitness u F) c ρ =
      ((∑ y,originalMax u hu F ρ y)+(Fintype.card Y:ℝ)*c) /
        denominator (Y:=Y) (G:=G) c := by
  unfold classicalScore
  simp only [classical_outcome_max u hu F hF ρ hρ hr c hc,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,←mul_assoc,translated_score_factor,←Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [div_eq_mul_inv]
  ring

/-- Positive witness score of the actual Bob-produced assemblage, retaining
    only its original outcomes. -/
def witnessScore (u : Finset G) (F σ : Y → G → Matrix d d ℂ) : ℝ :=
  ∑ y,∑ b∈u,born (F y b) (σ y b)

/-- The doubled cyclic decoder uses the exactly relabelled Bob assemblage. -/
def shiftedScore (Gm σ : Y → G → Matrix d d ℂ) (c : ℝ) : ℝ :=
  ∑ y,∑ j,∑ x,decoderValue Gm c (σ y (x+j)) x (y,j)

omit [Fintype Y] [Nonempty Y] [AddGroup G] in
theorem padded_witness_score (u : Finset G) (F σ : Y → G → Matrix d d ℂ)
    (hz : ∀ y b,b∉u → σ y b=0) (y : Y) :
    (∑ b,born (balancedWitness u F y b) (σ y b))=∑ b∈u,born (F y b) (σ y b) := by
  classical
  rw [←Finset.sum_add_sum_compl u]
  have h1 : (∑ b∈u,born (balancedWitness u F y b) (σ y b))=∑ b∈u,born (F y b) (σ y b) := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [balanced_original u F y b hb]
  have h2 : (∑ b∈uᶜ,born (balancedWitness u F y b) (σ y b))=0 := by
    apply Finset.sum_eq_zero
    intro b hb
    rw [hz y b (Finset.mem_compl.mp hb),born_zero_right]
  rw [h1,h2,add_zero]

omit [DecidableEq d] [Fintype Y] [Nonempty Y] [AddGroup G] [DecidableEq G] in
/-- Exact normalization of each conditional density sum. -/
theorem assemblage_trace_sum (σ : Y → G → Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (hs : ∀ y,∑ b,σ y b=ρ) (hρ : ρ.trace.re=1) (y : Y) :
    ∑ b,(σ y b).trace.re=1 := by
  rw [←Complex.re_sum,←Matrix.trace_sum,hs,hρ]

omit [Nonempty Y] in
/-- Exact score of the relabelled original Bob strategy, with literal
    destructive matrix effects, complete ensemble and uniform prior. -/
theorem shifted_score_exact (u : Finset G) (F σ : Y → G → Matrix d d ℂ)
    (hz : ∀ y b,b∉u → σ y b=0) (ρ : Matrix d d ℂ)
    (hs : ∀ y,∑ b,σ y b=ρ) (hρ : ρ.trace.re=1) (c : ℝ) :
    shiftedScore (balancedWitness u F) σ c =
      (witnessScore u F σ+(Fintype.card Y:ℝ)*c) / denominator (Y:=Y) (G:=G) c := by
  have hinner (y : Y) (j : G) :
      (∑ x,decoderValue (balancedWitness u F) c (σ y (x+j)) x (y,j)) =
      scoreFactor (Y:=Y) (G:=G) c * ((∑ b∈u,born (F y b) (σ y b))+c) := by
    simp only [decoder_value_expand]
    rw [sum_translate_right (fun b => scoreFactor (Y:=Y) (G:=G) c *
      (born (balancedWitness u F y b) (σ y b)+c*(σ y b).trace.re)) j]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,padded_witness_score u F σ hz,
      assemblage_trace_sum σ ρ hs hρ y,mul_one]
  unfold shiftedScore witnessScore
  simp only [hinner,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc,
    translated_score_factor,←Finset.mul_sum,Finset.sum_add_distrib]
  rw [div_eq_mul_inv]
  ring

/-- A violated steering witness yields strictly larger actual assisted
    score than every possible input density (each with its optimal decoder). -/
theorem witness_strict_advantage (u : Finset G) (hu : u.Nonempty)
    (F σ : Y → G → Matrix d d ℂ)
    (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (hz : ∀ y b,b∉u → σ y b=0) (ρ : Matrix d d ℂ)
    (hs : ∀ y,∑ b,σ y b=ρ) (hρ : ρ.trace.re=1)
    (c L : ℝ) (hc : 0<c)
    (hL : ∀ τ : Matrix d d ℂ,τ.PosSemidef → τ.trace.re=1 →
      (∑ y,originalMax u hu F τ y)≤L)
    (hW : L<witnessScore u F σ) (τ : Matrix d d ℂ)
    (hτ : τ.PosSemidef) (ht : τ.trace.re=1) :
    classicalScore (balancedWitness u F) c τ < shiftedScore (balancedWitness u F) σ c := by
  rw [classical_score_exact u hu F hF τ hτ ht c hc,shifted_score_exact u F σ hz ρ hs hρ c]
  exact (div_lt_div_iff_of_pos_right (denominator_positive c hc)).mpr
    (by linarith [hL τ hτ ht,hW])


/-- A witness bound remains a single uniform bound on the actual optimized
    classical score over all single-system density matrices. -/
theorem classical_uniform_upper (u : Finset G) (hu : u.Nonempty)
    (F : Y → G → Matrix d d ℂ) (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (c L : ℝ) (hc : 0<c)
    (hL : ∀ τ : Matrix d d ℂ,τ.PosSemidef → τ.trace.re=1 →
      (∑ y,originalMax u hu F τ y)≤L) :
    ∀ τ : Matrix d d ℂ,τ.PosSemidef → τ.trace.re=1 →
      classicalScore (balancedWitness u F) c τ ≤
        (L+(Fintype.card Y:ℝ)*c)/denominator (Y:=Y) (G:=G) c := by
  intro τ hτ ht
  rw [classical_score_exact u hu F hF τ hτ ht c hc]
  exact (div_le_div_iff_of_pos_right (denominator_positive c hc)).mpr
    (by linarith [hL τ hτ ht])

/-- Complete physical witness conversion: one normalized positive POVM per
    hidden label, uniform classical upper barrier, strict actual strategy gap. -/
theorem physical_witness_advantage (u : Finset G) (hu : u.Nonempty)
    (F σ : Y → G → Matrix d d ℂ)
    (hF : ∀ y b,b∈u → (F y b).PosSemidef)
    (hz : ∀ y b,b∉u → σ y b=0) (ρ : Matrix d d ℂ)
    (hs : ∀ y,∑ b,σ y b=ρ) (hρ : ρ.trace.re=1)
    (c L : ℝ) (hc : 0<c) (hgap : 0<(uᶜ).card)
    (hbound : ∀ y,(c • (1:Matrix d d ℂ)-((uᶜ).card:ℝ)⁻¹ • witnessSum u F y).PosSemidef)
    (hL : ∀ τ : Matrix d d ℂ,τ.PosSemidef → τ.trace.re=1 →
      (∑ y,originalMax u hu F τ y)≤L) (hW : L<witnessScore u F σ) :
    ((∀ x a,(measurementEffect (balancedWitness u F) c x a).PosSemidef) ∧
      (∀ x,∑ a : Y×G,measurementEffect (balancedWitness u F) c x a=1)) ∧
    (∀ τ : Matrix d d ℂ,τ.PosSemidef → τ.trace.re=1 →
      classicalScore (balancedWitness u F) c τ ≤
        (L+(Fintype.card Y:ℝ)*c)/denominator (Y:=Y) (G:=G) c) ∧
    (L+(Fintype.card Y:ℝ)*c)/denominator (Y:=Y) (G:=G) c
      < shiftedScore (balancedWitness u F) σ c := by
  refine ⟨physical_balanced_measurement u F c hc hgap hF hbound,
    classical_uniform_upper u hu F hF c L hc hL,?_⟩
  rw [shifted_score_exact u F σ hz ρ hs hρ c]
  exact (div_lt_div_iff_of_pos_right (denominator_positive c hc)).mpr (by linarith)

omit [Fintype d] [Fintype Y] [Nonempty Y] [AddGroup G] in
/-- Dilution of the negative dummy into h outcomes produces a proportionately
    smaller positive matrix shift from a common PSD witness-sum bound. -/
theorem diluted_dummy_bound (u : Finset G) (F : Y → G → Matrix d d ℂ)
    (K : ℝ) (hK : ∀ y,(K • (1:Matrix d d ℂ)-witnessSum u F y).PosSemidef)
    (y : Y) :
    ((((uᶜ).card:ℝ)⁻¹*K) • (1:Matrix d d ℂ)-
      ((uᶜ).card:ℝ)⁻¹ • witnessSum u F y).PosSemidef := by
  have h := (hK y).smul (inv_nonneg.mpr (by positivity : 0≤((uᶜ).card:ℝ)))
  simpa only [smul_sub,smul_smul] using h

/-- Exact quantitative error of the diluted positive-shift ratio. -/
theorem diluted_ratio_difference (W L s : ℝ) (hL : 0<L) (hs : 0≤s) :
    W/L-(W+s)/(L+s)=s*(W-L)/(L*(L+s)) := by
  field_simp [hL.ne',ne_of_gt (add_pos_of_pos_of_nonneg hL hs)]
  ring

/-- Uniform explicit approximation bound for the witness ratio; setting s=K/h
    gives the elementary vanishing error under increasing dummy dilution. -/
theorem diluted_ratio_error (W L s : ℝ) (hL : 0<L) (hs : 0≤s) (hWL : L≤W) :
    0≤W/L-(W+s)/(L+s) ∧
    W/L-(W+s)/(L+s)≤s*(W-L)/L^2 := by
  rw [diluted_ratio_difference W L s hL hs]
  have hn : 0≤s*(W-L) := mul_nonneg hs (sub_nonneg.mpr hWL)
  refine ⟨div_nonneg hn (mul_nonneg hL.le (add_nonneg hL.le hs)),?_⟩
  apply div_le_div_of_nonneg_left hn (sq_pos_of_pos hL)
  nlinarith [mul_nonneg hL.le hs]

/-- Uniformly shifted actual basis measurements for perfect entangled
    discrimination, with no negative dummy effects needed. -/
def perfectEffect (P : Y → G → Matrix d d ℂ) (x : G) (a : Y×G) : Matrix d d ℂ :=
  (Fintype.card Y:ℝ)⁻¹ • P a.1 (x+a.2)

omit [Fintype d] [DecidableEq d] [Nonempty Y] [Fintype G] [DecidableEq G] in
theorem perfect_effect_psd (P : Y → G → Matrix d d ℂ)
    (hp : ∀ y b,(P y b).PosSemidef) (x : G) (a : Y×G) :
    (perfectEffect P x a).PosSemidef :=
  (hp a.1 (x+a.2)).smul (inv_nonneg.mpr (by positivity))

omit [Fintype d] [DecidableEq G] in
theorem perfect_measurement_complete (P : Y → G → Matrix d d ℂ)
    (hs : ∀ y,∑ b,P y b=1) (x : G) :
    ∑ a : Y×G,perfectEffect P x a=1 := by
  rw [Fintype.sum_prod_type]
  unfold perfectEffect
  simp only [←Finset.smul_sum]
  have hinner (y : Y) : ∑ j,P y (x+j)=1 := by rw [sum_translate,hs]
  simp only [hinner,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  have hn : (Fintype.card Y:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hn,one_smul]

omit [DecidableEq d] [DecidableEq G] in
/-- Literal maximally-entangled conditional projectors give success one
    for the shifted basis family, without requiring any MUB overlap assumption. -/
theorem perfect_entangled_score (P : Y → G → Matrix d d ℂ)
    (hi : ∀ y b,P y b*P y b=P y b)
    (ht : ∀ y b,(P y b).trace.re=1)
    (hd : Fintype.card d=Fintype.card G) :
    (∑ y,∑ j,∑ x,(Fintype.card G:ℝ)⁻¹ *
      born (perfectEffect P x (y,j)) ((Fintype.card d:ℝ)⁻¹ • P y (x+j)))=1 := by
  have hG : (Fintype.card G:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hbase (y : Y) (b : G) : born (P y b) (P y b)=1 := by
    rw [born,hi,ht]
  have hterm (y : Y) (j x : G) : born (perfectEffect P x (y,j))
        ((Fintype.card d:ℝ)⁻¹ • P y (x+j)) =
        (Fintype.card Y:ℝ)⁻¹ * (Fintype.card d:ℝ)⁻¹ := by
    unfold perfectEffect
    rw [born_smul]
    unfold born
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.smul_re]
    change (Fintype.card Y:ℝ)⁻¹ * ((Fintype.card d:ℝ)⁻¹ * born (P y (x+j)) (P y (x+j)))=_
    rw [hbase,mul_one]
  simp only [hterm]
  rw [hd]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp [hG,hY]


/-- Classical maximization at one basis setting and fixed density matrix. -/
def basisMax (P : Y → G → Matrix d d ℂ) (ρ : Matrix d d ℂ) (y : Y) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun b => born (P y b) ρ)

def perfectClassicalScore (P : Y → G → Matrix d d ℂ) (ρ : Matrix d d ℂ) : ℝ :=
  ∑ y,∑ j,Finset.univ.sup' Finset.univ_nonempty
    (fun x => (Fintype.card G:ℝ)⁻¹ * born (perfectEffect P x (y,j)) ρ)

omit [DecidableEq d] [DecidableEq G] in
/-- The shifted family has exactly the original independent basis maxima,
    scaled by the reciprocal number of basis settings. -/
theorem perfect_classical_exact (P : Y → G → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    perfectClassicalScore P ρ = (∑ y,basisMax P ρ y)/(Fintype.card Y:ℝ) := by
  let α : ℝ := (Fintype.card G:ℝ)⁻¹ * (Fintype.card Y:ℝ)⁻¹
  have hα : 0≤α := by dsimp [α]; positivity
  have hout (y : Y) (j : G) :
      Finset.univ.sup' Finset.univ_nonempty
        (fun x => (Fintype.card G:ℝ)⁻¹ * born (perfectEffect P x (y,j)) ρ) =
      α * basisMax P ρ y := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro x _
      unfold perfectEffect
      rw [born_smul,←mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun b => born (P y b) ρ) (Finset.mem_univ (x+j))) hα
    · obtain ⟨b,_,hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun b => born (P y b) ρ)
      have hh := Finset.le_sup' (s:=Finset.univ)
        (fun x => (Fintype.card G:ℝ)⁻¹ * born (perfectEffect P x (y,j)) ρ)
        (Finset.mem_univ (b-j))
      unfold perfectEffect at hh
      rw [born_smul,←mul_assoc,sub_add_cancel] at hh
      unfold basisMax
      rw [hb]
      exact hh
  unfold perfectClassicalScore
  simp only [hout,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
  have hG : (Fintype.card G:ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  dsimp [α]
  simp only [←mul_assoc,mul_inv_cancel₀ hG,one_mul,←Finset.mul_sum,div_eq_mul_inv]
  ring

omit [DecidableEq d] [Nonempty Y] [DecidableEq G] in
/-- Every classical basis-max sum is attained by one actual selected sum. -/
theorem basis_max_selected_sum (P : Y → G → Matrix d d ℂ) (ρ : Matrix d d ℂ) :
    ∃ f : Y → G, (∑ y,basisMax P ρ y)=born (∑ y,P y (f y)) ρ := by
  classical
  have h (y : Y) := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b => born (P y b) ρ)
  choose f hf hval using h
  refine ⟨f,?_⟩
  rw [born_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact hval y

omit [DecidableEq G] in
/-- Selected-sum PSD domination yields the simultaneous classical score bound
    on all density matrices of the original perfect discrimination ensemble. -/
theorem perfect_classical_upper (P : Y → G → Matrix d d ℂ) (ρ : Matrix d d ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace.re=1) (L : ℝ)
    (hL : ∀ f : Y → G,(L • (1:Matrix d d ℂ)-∑ y,P y (f y)).PosSemidef) :
    perfectClassicalScore P ρ ≤ L/(Fintype.card Y:ℝ) := by
  rw [perfect_classical_exact]
  obtain ⟨f,hf⟩ := basis_max_selected_sum P ρ
  rw [hf]
  have hpos := born_nonnegative _ _ (hL f) hρ
  have hdiff : born (L • (1:Matrix d d ℂ)-∑ y,P y (f y)) ρ =
      L-born (∑ y,P y (f y)) ρ := by
    rw [sub_eq_add_neg,born_add,born_smul,born_one,ht,mul_one,born_neg,sub_eq_add_neg]
  rw [hdiff] at hpos
  have hY : 0<(Fintype.card Y:ℝ) := by exact_mod_cast Fintype.card_pos
  exact (div_le_div_iff_of_pos_right hY).mpr (by linarith)


section FrameBound

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
  [DecidableEq J]

/-- The actual Gram row-sum estimate at any nonzero eigenvector.
    This is the elementary Gershgorin argument specialized to unit diagonal. -/
theorem unit_gram_eigen_bound (A : Matrix J J ℂ) (u : ℝ) (_hu : 0≤u)
    (hdiag : ∀ i,A i i=1) (hOff : ∀ i j,i≠j → ‖A i j‖≤u)
    (v : J → ℂ) (hv : v≠0) (l : ℝ) (he : A *ᵥ v=l • v) :
    l ≤ 1+((Fintype.card J-1:ℕ):ℝ)*u := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖v i‖)
  have hmax (j : J) : ‖v j‖≤‖v i‖ :=
    hi ▸ Finset.le_sup' (fun i => ‖v i‖) (Finset.mem_univ j)
  have hvi : 0<‖v i‖ := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h0
    apply hv
    funext j
    apply norm_eq_zero.mp
    exact le_antisymm ((hmax j).trans_eq h0.symm) (norm_nonneg _)
  have hsum : (∑ j,‖A i j‖) ≤ 1+((Fintype.card J-1:ℕ):ℝ)*u := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,norm_one]
    have hh : (∑ j∈Finset.univ.erase i,‖A i j‖) ≤ ∑ _j∈Finset.univ.erase i,u := by
      apply Finset.sum_le_sum
      intro j hj
      exact hOff i j (Finset.mem_erase.mp hj).1.symm
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ] at hh
    linarith
  have hrow : (∑ j,A i j*v j)=l • v i := congrArg (fun w : J → ℂ => w i) he
  have hnorm : |l| *‖v i‖ ≤ (1+((Fintype.card J-1:ℕ):ℝ)*u)*‖v i‖ := by
    calc
      |l| *‖v i‖=‖l • v i‖ := by rw [norm_smul,Real.norm_eq_abs]
      _ = ‖∑ j,A i j*v j‖ := congrArg norm hrow.symm
      _ ≤ ∑ j,‖A i j*v j‖ := norm_sum_le _ _
      _ ≤ ∑ j,‖A i j‖*‖v i‖ := by
        simp only [norm_mul]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j) (norm_nonneg _)
      _ = (∑ j,‖A i j‖)*‖v i‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum hvi.le
  exact (le_abs_self l).trans (le_of_mul_le_mul_right hnorm hvi)

omit [DecidableEq I] [Nonempty J] [DecidableEq J] in
/-- Transfer a positive eigenvalue of the actual physical frame operator to
    the actual rectangular Gram operator, with a nonzero transported vector. -/
theorem physical_eigen_to_gram (V : Matrix I J ℂ) (v : I → ℂ) (hv : v≠0)
    (l : ℝ) (hl : 0<l) (he : (V*Vᴴ) *ᵥ v=l • v) :
    Vᴴ *ᵥ v ≠ 0 ∧ (Vᴴ*V) *ᵥ (Vᴴ *ᵥ v)=l • (Vᴴ *ᵥ v) := by
  constructor
  · intro hz
    have h := he
    rw [←Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero] at h
    exact hv ((smul_eq_zero.mp h.symm).resolve_left hl.ne')
  · rw [←Matrix.mulVec_mulVec,Matrix.mulVec_mulVec v V Vᴴ,he,Matrix.mulVec_smul]

/-- Actual physical frame operator has the Gram row-sum upper spectral cap,
    expressed as a PSD difference. -/
theorem physical_frame_psd_cap (V : Matrix I J ℂ) (u : ℝ) (hu : 0≤u)
    (hdiag : ∀ j,(Vᴴ*V) j j=1)
    (hOff : ∀ i j,i≠j → ‖(Vᴴ*V) i j‖≤u) :
    ((1+((Fintype.card J-1:ℕ):ℝ)*u) • (1:Matrix I I ℂ)-V*Vᴴ).PosSemidef := by
  let L : ℝ := 1+((Fintype.card J-1:ℕ):ℝ)*u
  have hL : 0<L := by dsimp [L]; positivity
  let S : Matrix I I ℂ := V*Vᴴ
  let A : Matrix I I ℂ := L • 1-S
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.sub
    · exact (Matrix.PosSemidef.one.smul hL.le).isHermitian
    · exact (Matrix.posSemidef_self_mul_conjTranspose V).isHermitian
  change A.PosSemidef
  apply hA.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  by_contra hn
  have hneg : hA.eigenvalues i<0 := lt_of_not_ge hn
  let v : I → ℂ := ⇑(hA.eigenvectorBasis i)
  have hv : v≠0 := by
    intro hz
    have hh : hA.eigenvectorBasis i=0 := (WithLp.ofLp_eq_zero 2).mp hz
    have hh' := hA.eigenvectorBasis.norm_eq_one i
    simp [hh] at hh'
  have he : A *ᵥ v=(hA.eigenvalues i) • v := hA.mulVec_eigenvectorBasis i
  have hSu : (V*Vᴴ) *ᵥ v=(L-hA.eigenvalues i) • v := by
    change ((L • (1:Matrix I I ℂ)-V*Vᴴ) *ᵥ v)=(hA.eigenvalues i) • v at he
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec] at he
    rw [sub_smul,←he]
    abel
  obtain ⟨hw,hG⟩ := physical_eigen_to_gram V v hv _ (by linarith) hSu
  have hb := unit_gram_eigen_bound (Vᴴ*V) u hu hdiag hOff _ hw _ hG
  change L-hA.eigenvalues i≤L at hb
  linarith

end FrameBound


/-- Literal rank-one outer product of a selected column. -/
def rankOne (v : d → ℂ) : Matrix d d ℂ := fun i j => v i * star (v j)

def selectedFrame (v : Y → G → d → ℂ) (f : Y → G) : Matrix d Y ℂ :=
  fun i y => v y (f y) i

omit [Fintype d] [DecidableEq d] [Nonempty Y] [Fintype G] [AddGroup G] [DecidableEq G] in
/-- The actual selected sum of rank-one projectors is the frame operator. -/
theorem selected_rankone_frame (v : Y → G → d → ℂ) (f : Y → G) :
    (∑ y,rankOne (v y (f y)))=selectedFrame v f*(selectedFrame v f)ᴴ := by
  ext i j
  simp [Matrix.sum_apply,rankOne,selectedFrame,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [DecidableEq d] [Fintype Y] [Nonempty Y] [Fintype G] [AddGroup G] [DecidableEq G] in
/-- Gram entries of the actual selected frame are the literal basis overlaps. -/
theorem selected_frame_gram (v : Y → G → d → ℂ) (f : Y → G) (y z : Y) :
    ((selectedFrame v f)ᴴ*selectedFrame v f) y z =
      ∑ i,star (v y (f y) i)*v z (f z) i := by
  simp [selectedFrame,Matrix.mul_apply,Matrix.conjTranspose_apply]

omit [Fintype G] [AddGroup G] [DecidableEq G] in
/-- Every selected sum from a mutually overlapping rank-one basis family
    has the exact Gershgorin PSD cap. -/
theorem selected_overlap_cap [DecidableEq Y] (P : Y → G → Matrix d d ℂ)
    (v : Y → G → d → ℂ) (hP : ∀ y b,P y b=rankOne (v y b))
    (hunit : ∀ y b,∑ i,star (v y b i)*v y b i=1)
    (u : ℝ) (hu : 0≤u)
    (hoverlap : ∀ y z,y≠z → ∀ b e,‖∑ i,star (v y b i)*v z e i‖≤u)
    (f : Y → G) :
    ((1+((Fintype.card Y-1:ℕ):ℝ)*u) • (1:Matrix d d ℂ)-∑ y,P y (f y)).PosSemidef := by
  simp only [hP]
  rw [selected_rankone_frame]
  apply physical_frame_psd_cap _ _ hu
  · intro y
    rw [selected_frame_gram,hunit]
  · intro y z h
    rw [selected_frame_gram]
    exact hoverlap y z h _ _

omit [DecidableEq G] in
/-- All input densities satisfy the MUB classical upper bound for the actual
    perfect-discrimination ensemble, using only unit column norms and the
    pairwise basis overlap cap. -/
theorem perfect_overlap_classical_bound [DecidableEq Y] (P : Y → G → Matrix d d ℂ)
    (v : Y → G → d → ℂ) (hP : ∀ y b,P y b=rankOne (v y b))
    (hunit : ∀ y b,∑ i,star (v y b i)*v y b i=1)
    (u : ℝ) (hu : 0≤u)
    (hoverlap : ∀ y z,y≠z → ∀ b e,‖∑ i,star (v y b i)*v z e i‖≤u)
    (ρ : Matrix d d ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace.re=1) :
    perfectClassicalScore P ρ ≤
      (1+((Fintype.card Y-1:ℕ):ℝ)*u)/(Fintype.card Y:ℝ) := by
  apply perfect_classical_upper P ρ hρ ht
  exact selected_overlap_cap P v hP hunit u hu hoverlap


omit [DecidableEq G] in
/-- Actual complete rank-one MUB data produce normalized shifted measurements,
    perfect maximally-entangled score, and the simultaneous classical
    upper cap (1+sqrt(d))/(d+1) for every density matrix. -/
theorem complete_mub_discrimination [DecidableEq Y]
    (P : Y → G → Matrix d d ℂ) (v : Y → G → d → ℂ)
    (hP : ∀ y b,P y b=rankOne (v y b))
    (hunit : ∀ y b,∑ i,star (v y b i)*v y b i=1)
    (hp : ∀ y b,(P y b).PosSemidef) (hi : ∀ y b,P y b*P y b=P y b)
    (hs : ∀ y,∑ b,P y b=1) (ht : ∀ y b,(P y b).trace.re=1)
    (hd : Fintype.card d=Fintype.card G) (hy : Fintype.card Y=Fintype.card d+1)
    (hoverlap : ∀ y z,y≠z → ∀ b e,‖∑ i,star (v y b i)*v z e i‖≤
      1/Real.sqrt (Fintype.card d:ℝ)) :
    ((∀ x a,(perfectEffect P x a).PosSemidef) ∧ (∀ x,∑ a : Y×G,perfectEffect P x a=1)) ∧
    ((∑ y,∑ j,∑ x,(Fintype.card G:ℝ)⁻¹ *
      born (perfectEffect P x (y,j)) ((Fintype.card d:ℝ)⁻¹ • P y (x+j)))=1) ∧
    (∀ ρ : Matrix d d ℂ,ρ.PosSemidef → ρ.trace.re=1 →
      perfectClassicalScore P ρ≤(1+Real.sqrt (Fintype.card d:ℝ))/((Fintype.card d:ℝ)+1)) := by
  refine ⟨⟨perfect_effect_psd P hp,perfect_measurement_complete P hs⟩,
    perfect_entangled_score P hi ht hd,?_⟩
  intro ρ hρ htr
  have hdp : 0<(Fintype.card d:ℝ) := by
    rw [hd]
    exact_mod_cast Fintype.card_pos
  have hb := perfect_overlap_classical_bound P v hP hunit _ (by positivity) hoverlap ρ hρ htr
  rw [hy,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb
  have hh : (Fintype.card d:ℝ)*(1/Real.sqrt (Fintype.card d:ℝ))=Real.sqrt (Fintype.card d:ℝ) := by
    field_simp [(Real.sqrt_pos.2 hdp).ne']
    nlinarith [Real.sq_sqrt hdp.le]
  rwa [hh] at hb

end D5.S3.Quantum.Measurement.Discrimination.SteeringCyclicBalance
