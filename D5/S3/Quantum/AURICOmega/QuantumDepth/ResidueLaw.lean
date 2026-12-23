/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/ResidueLaw
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The residue experiment for two ordinary calls. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
import D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.BayesDecision

open Finset
open D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall (Residues)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw

variable {ι β : Type*} [Fintype ι]

def mixedSuccess (short long : ι → ℝ) (observe : ι → β) (effect : β → ℝ) : ℝ :=
  (∑ i, ((1 - effect (observe i)) * short i + effect (observe i) * long i)) / 2

/-- Equality in the full-information Bayes bound forces an effect to take
opposite endpoint values on the two strictly preferred output supports. -/
private theorem mixedSuccess_eq_iff {short excess : ι → ℝ} {a : ℝ}
    (ha : a < 1) (hshort : ∀ i, 0 ≤ short i) (hexcess : ∀ i, 0 ≤ excess i)
    (hsm : ∑ i, short i = 1) (hem : ∑ i, excess i = 1 - a)
    (observe : ι → β) (effect : β → ℝ)
    (heffect : ∀ y, 0 ≤ effect y ∧ effect y ≤ 1) :
    mixedSuccess short (fun i => a * short i + excess i) observe effect = 1 - a / 2 ↔
      (∀ i, 0 < short i → effect (observe i) = 0) ∧
      (∀ i, 0 < excess i → effect (observe i) = 1) := by
  let loss (i : ι) := (1-a) * short i * effect (observe i) + excess i * (1-effect (observe i))
  have leftNonneg (i : ι) : 0 ≤ (1-a) * short i * effect (observe i) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (hshort i)) (heffect _).1
  have rightNonneg (i : ι) : 0 ≤ excess i * (1 - effect (observe i)) :=
    mul_nonneg (hexcess i) (sub_nonneg.mpr (heffect _).2)
  have lossNonneg (i : ι) : 0 ≤ loss i := add_nonneg (leftNonneg i) (rightNonneg i)
  have formula :
      mixedSuccess short (fun i => a * short i + excess i) observe effect =
        1 - a / 2 - (∑ i, loss i) / 2 := by
    unfold mixedSuccess
    have term (i : ι) : (1-effect (observe i)) * short i +
        effect (observe i) * (a * short i + excess i) = short i + excess i - loss i := by
      dsimp [loss]
      ring
    simp only [term, sum_sub_distrib, sum_add_distrib, hsm, hem]
    ring
  rw [formula, sub_eq_self]
  have iffSum : (∑ i, loss i) / 2 = 0 ↔ ∀ i, loss i = 0 := by
    rw [div_eq_zero_iff]
    simp only [OfNat.ofNat_ne_zero, or_false]
    simpa only [mem_univ, true_implies] using
      (sum_eq_zero_iff_of_nonneg (s := (univ : Finset ι)) (fun i _ => lossNonneg i))
  rw [iffSum]
  constructor
  · intro h
    constructor
    · intro i hi
      have hzero : (1-a) * short i * effect (observe i) = 0 := by
        have hz := h i
        dsimp only [loss] at hz
        linarith only [hz, leftNonneg i, rightNonneg i]
      exact (mul_eq_zero.mp hzero).resolve_left (mul_pos (sub_pos.mpr ha) hi).ne'
    · intro i hi
      have hzero : excess i * (1 - effect (observe i)) = 0 := by
        have hz := h i
        dsimp only [loss] at hz
        linarith only [hz, leftNonneg i, rightNonneg i]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hi.ne')).symm
  · rintro ⟨left, right⟩ i
    rcases (hshort i).eq_or_lt with hs | hs <;> rcases (hexcess i).eq_or_lt with he | he
    · simp [loss, ← hs, ← he]
    · simp [loss, ← hs, right i he]
    · simp [loss, ← he, left i hs]
    · exact (zero_ne_one (left i hs |>.symm.trans (right i he))).elim

private def joint (r : Residues → ℝ) (w : Cell → ℝ) (p : Residues × Cell) : ℝ :=
  r p.1 * w p.2

private theorem positive_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < x*y ↔ 0 < x ∧ 0 < y := by
  constructor
  · intro h
    have hx' : x ≠ 0 := fun hz => h.ne' (by simp [hz])
    have hy' : y ≠ 0 := fun hz => h.ne' (by simp [hz])
    exact ⟨lt_of_le_of_ne hx hx'.symm, lt_of_le_of_ne hy hy'.symm⟩
  · rintro ⟨hx',hy'⟩
    exact mul_pos hx' hy'

/-- After dephasing, a normalized pure probe attains full-information success
exactly when its weight is supported on one of the nine nonidentity axis pairs. -/
private theorem optimal_probe_support
    (w : Cell → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1)
    (short excess : Residues → ℝ) {a : ℝ} (ha : a < 1)
    (hs : ∀ r, 0 ≤ short r) (he : ∀ r, 0 ≤ excess r)
    (hsm : ∑ r, short r = 1) (hem : ∑ r, excess r = 1 - a)
    (hshort : ∀ r, 0 < short r ↔ oneStep r = true)
    (hexcess : ∀ r, 0 < excess r ↔ oneStep r = false) :
    (∃ effect : Cell → ℝ, (∀ x, 0 ≤ effect x ∧ effect x ≤ 1) ∧
      mixedSuccess (joint short w) (fun t => a * joint short w t + joint excess w t)
        (fun t => move t.1 t.2) effect = 1 - a/2) ↔
    ∃ i : Cell, (univ.filter (fun j => 0 < w j)) = {i} ∧ nonidentity i = true := by
  classical
  let C := univ.filter (fun j => 0 < w j)
  have Cpos : C.Nonempty := by
    by_contra hn
    have hz (i : Cell) : w i = 0 := by
      by_contra hne
      exact hn ⟨i, mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (hw i) (Ne.symm hne)⟩⟩
    simp [hz] at hm
  have shortMass : ∑ t, joint short w t = 1 := by
    simp only [joint, Fintype.sum_prod_type, ← Finset.mul_sum, hm, mul_one, hsm]
  have excessMass : ∑ t, joint excess w t = 1-a := by
    simp only [joint, Fintype.sum_prod_type, ← Finset.mul_sum, hm, mul_one, hem]
  have shortNonneg (t : Residues × Cell) : 0 ≤ joint short w t :=
    mul_nonneg (hs _) (hw _)
  have excessNonneg (t : Residues × Cell) : 0 ≤ joint excess w t :=
    mul_nonneg (he _) (hw _)
  have shortPos (t : Residues × Cell) :
      0 < joint short w t ↔ oneStep t.1 = true ∧ t.2 ∈ C := by
    have h := positive_product (hs t.1) (hw t.2)
    simpa only [joint, C, mem_filter, mem_univ, true_and, hshort] using h
  have excessPos (t : Residues × Cell) :
      0 < joint excess w t ↔ oneStep t.1 = false ∧ t.2 ∈ C := by
    have h := positive_product (he t.1) (hw t.2)
    simpa only [joint, C, mem_filter, mem_univ, true_and, hexcess] using h
  rw [← separated_support_iff C Cpos]
  constructor
  · rintro ⟨effect, heffect, attained⟩ i hi j hj r s hr hs hcollision
    obtain ⟨zero,one⟩ :=
      (mixedSuccess_eq_iff ha shortNonneg excessNonneg shortMass excessMass _ effect heffect).mp attained
    have hzero := zero (r,i) ((shortPos (r,i)).mpr ⟨hr,hi⟩)
    have hone := one (s,j) ((excessPos (s,j)).mpr ⟨hs,hj⟩)
    change effect (move r i) = 0 at hzero
    change effect (move s j) = 1 at hone
    exact zero_ne_one (hzero.symm.trans ((congrArg effect hcollision).trans hone))
  · intro separated
    let effect (x : Cell) : ℝ :=
      if ∃ r j, oneStep r = false ∧ j ∈ C ∧ x = move r j then 1 else 0
    have heffect (x : Cell) : 0 ≤ effect x ∧ effect x ≤ 1 := by
      unfold effect
      split <;> norm_num
    refine ⟨effect,heffect,?_⟩
    apply (mixedSuccess_eq_iff ha shortNonneg excessNonneg shortMass excessMass _ effect heffect).mpr
    constructor
    · rintro ⟨r,i⟩ h
      obtain ⟨hr,hi⟩ := (shortPos (r,i)).mp h
      apply ite_eq_right
      rintro ⟨s,j,hs,hj,collision⟩
      exact separated i hi j hj r s hr hs collision
    · rintro ⟨r,i⟩ h
      obtain ⟨hr,hi⟩ := (excessPos (r,i)).mp h
      exact ite_eq_left ⟨r,i,hr,hi,rfl⟩

def mass (p : ℝ) (r : ZMod 3) : ℝ := if r = 0 then p else (1-p)/2

def pairLaw (p : ℝ) (rs : Residues) : ℝ := mass p rs.1 * mass p rs.2

def residual (p : ℝ) (rs : Residues) : ℝ := if oneStep rs then 0 else pairLaw p rs

private theorem mass_normalized (p : ℝ) : ∑ r : ZMod 3, mass p r = 1 := by
  have elems : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  have h₀ : (0 : ZMod 3) ∉ ({1,2} : Finset (ZMod 3)) := by decide
  have h₁ : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  rw [elems, sum_insert h₀, sum_insert h₁, sum_singleton]
  simp only [mass, ite_true, ite_eq_right h10, ite_eq_right h20]
  ring

theorem pair_normalized (p : ℝ) : ∑ r, pairLaw p r = 1 := by
  simp only [Fintype.sum_prod_type, pairLaw, ← Finset.mul_sum, mass_normalized p, mul_one]

private theorem mass_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (r : ZMod 3) :
    0 ≤ mass p r := by
  unfold mass
  split
  · exact h0
  · exact div_nonneg (sub_nonneg.mpr h1) (by norm_num)

private theorem mass_positive {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (r : ZMod 3) :
    0 < mass p r := by
  unfold mass
  split
  · exact h0
  · exact div_pos (sub_pos.mpr h1) (by norm_num)

private theorem short_on_support (r : Residues) :
    pairLaw 0 r = if oneStep r then 1/4 else 0 := by
  rcases r with ⟨a,b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    norm_num [pairLaw, mass, oneStep,ha,hb]

private theorem deep_mixture (p : ℝ) (r : Residues) :
    pairLaw p r = (1-p)^2 * pairLaw 0 r + residual p r := by
  rcases r with ⟨a,b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    norm_num [pairLaw,mass,residual,oneStep,ha,hb] <;> ring

private theorem residual_normalized (p : ℝ) :
    ∑ r, residual p r = 1 - (1-p)^2 := by
  have total := pair_normalized p
  simp only [deep_mixture p, sum_add_distrib, ← Finset.mul_sum, pair_normalized 0, mul_one] at total
  linarith only [total]

/-- Under the actual independent residue laws, a dephased pure input has
the full-information optimum exactly on the nine individual axis pairs. -/
theorem residue_experiment_optimal_probe (n : ℕ)
    (w : Cell → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) :
    let p := zeroResidueMass (n+2)
    let depthLaw (u : ℝ) (t : Residues × Cell) := pairLaw u t.1 * w t.2
    (∃ effect : Cell → ℝ, (∀ j, 0 ≤ effect j ∧ effect j ≤ 1) ∧
      mixedSuccess (depthLaw 0) (depthLaw p) (fun t => move t.1 t.2) effect =
        1 - (1-p)^2/2) ↔
      ∃ j : Cell, (univ.filter (fun k => 0 < w k)) = {j} ∧ nonidentity j = true := by
  let p := zeroResidueMass (n+2)
  have hp_le : p ≤ 1/2 := zeroResidueMass_succ_bounds (n+1)
  have hp0 : 0 < p := by
    change 0 < zeroResidueMass (n+2)
    rw [zeroResidueMass]
    linarith only [zeroResidueMass_succ_bounds n]
  have hp1 : p < 1 := hp_le.trans_lt (by norm_num)
  have a_lt : (1-p)^2 < 1 := by
    have h := mul_pos hp0 (show 0 < 2-p by linarith only [hp1])
    nlinarith only [h]
  have hs (r : Residues) : 0 ≤ pairLaw 0 r :=
    mul_nonneg (mass_nonneg (by norm_num) (by norm_num) _) (mass_nonneg (by norm_num) (by norm_num) _)
  have he (r : Residues) : 0 ≤ residual p r := by
    unfold residual
    split
    · exact le_rfl
    · exact mul_nonneg (mass_nonneg hp0.le hp1.le _) (mass_nonneg hp0.le hp1.le _)
  have hsp (r : Residues) : 0 < pairLaw 0 r ↔ oneStep r = true := by
    cases h : oneStep r <;> norm_num [short_on_support,h]
  have hep (r : Residues) : 0 < residual p r ↔ oneStep r = false := by
    cases h : oneStep r
    · simp [residual,h,pairLaw,mul_pos (mass_positive hp0 hp1 r.1) (mass_positive hp0 hp1 r.2)]
    · simp [residual,h]
  have h := optimal_probe_support w hw hsum (pairLaw 0) (residual p) a_lt hs he
    (pair_normalized 0) (residual_normalized p) hsp hep
  have law : (fun t : Residues × Cell => pairLaw p t.1 * w t.2) =
      fun t => (1-p)^2 * (pairLaw 0 t.1 * w t.2) + residual p t.1 * w t.2 := by
    funext t
    rw [deep_mixture p t.1]
    ring
  dsimp only
  rw [law]
  exact h

/-- An observer's depth-independent conditional decision probabilities,
even with access to both residues, cannot exceed the full endpoint optimum. -/
theorem endpoint_strategy_upper (n : ℕ) (longDecision : Residues → ℝ)
    (bounds : ∀ r, 0 ≤ longDecision r ∧ longDecision r ≤ 1) :
    let p := zeroResidueMass (n+2)
    mixedSuccess (pairLaw 0) (pairLaw p) id longDecision ≤ 1-(1-p)^2/2 := by
  let p := zeroResidueMass (n+2)
  have pBounds := zeroResidueMass_unitInterval (n+2)
  have alpha : (1-p)^2 ≤ 1 := by
    have h : 1-p ≤ (1 : ℝ) := by linarith only [pBounds.1]
    simpa only [one_pow] using (sq_le_sq₀ (sub_nonneg.mpr pBounds.2) zero_le_one).mpr h
  have hterm (r : Residues) :
      (1-longDecision r) * pairLaw 0 r + longDecision r * pairLaw p r ≤
        pairLaw 0 r + residual p r := by
    have hs : 0 ≤ pairLaw 0 r :=
      mul_nonneg (mass_nonneg (by norm_num) (by norm_num) _) (mass_nonneg (by norm_num) (by norm_num) _)
    have he : 0 ≤ residual p r := by
      unfold residual
      split
      · exact le_rfl
      · exact mul_nonneg (mass_nonneg pBounds.1 pBounds.2 _) (mass_nonneg pBounds.1 pBounds.2 _)
    have hd := mul_nonneg (mul_nonneg (sub_nonneg.mpr alpha) hs) (bounds r).1
    have hc := mul_nonneg he (sub_nonneg.mpr (bounds r).2)
    rw [deep_mixture p r]
    linarith only [show pairLaw 0 r + residual p r -
        ((1-longDecision r) * pairLaw 0 r + longDecision r *
          ((1-p)^2 * pairLaw 0 r + residual p r)) =
        (1-(1-p)^2) * pairLaw 0 r * longDecision r + residual p r * (1-longDecision r) by ring, hd, hc]
  have h := Finset.sum_le_sum (fun r (_ : r ∈ (univ : Finset Residues)) => hterm r)
  simp only [sum_add_distrib, pair_normalized 0, residual_normalized p] at h
  change mixedSuccess (pairLaw 0) (pairLaw p) id longDecision ≤ _
  unfold mixedSuccess
  simp only [id_eq, sum_add_distrib]
  linarith only [h]

end D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw
