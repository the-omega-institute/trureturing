/- GID: D5/S3/Observer/Tomography/PaletteCovariance
   generality: G
   mirror-B: D5/B/S3/Observer/Tomography/PaletteCovariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Distinct probability mixtures on actual partial matchings agree for every normalized palette and every two response tables. -/

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Observer.Tomography.PaletteCovariance

open scoped BigOperators Matrix
open Finset Matrix

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Mean colour response of one slot, and shared and independent pair responses. -/
def mean (w f : I → R) : R := ∑ a, w a * f a

def shared (w f g : I → R) : R := ∑ a, w a * f a * g a

def independent (w f g : I → R) : R := mean w f * mean w g

/-- Centred left-right observation on every pair of slots. -/
def contrast (w : I → R) (L B : Matrix I I R) : Matrix I I R :=
  of fun i j => shared w (L i) (B j) - independent w (L i) (B j)

private def centered (w : I → R) : Matrix I I R :=
  of fun a b => (if a = b then w a else 0) - w a * w b

private theorem factor (w : I → R) (L B : Matrix I I R) :
    contrast w L B = L * centered w * B.transpose := by
  ext i j
  simp only [contrast, of_apply, mul_apply, transpose_apply, centered, shared, independent, mean]
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp [mul_ite]
    apply Finset.sum_congr rfl
    intro a _
    ring
  · rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring

private theorem centered_det [Nonempty I] (w : I → R) (hw : ∑ a, w a = 1) :
    (centered w).det = 0 := by
  let v : I → R := fun _ => 1
  have null : centered w *ᵥ v = 0 := by
    ext a
    simp [v, centered, Matrix.mulVec, dotProduct, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors null
    (i := Classical.choice ‹Nonempty I›) (by simp [v])

/-- Expanding each contrast chooses a tied pair or two independent draws. The full
permutation and subset sum vanishes for every normalized palette and all emission tables. -/
private theorem determinant_identity [Nonempty I] (w : I → R) (hw : ∑ a, w a = 1)
    (L B : Matrix I I R) :
    (∑ σ : Equiv.Perm I, (Equiv.Perm.sign σ : R) *
      ∑ S ∈ (Finset.univ : Finset I).powerset, (-1 : R) ^ S.card *
        (∏ i ∈ Finset.univ \ S, shared w (L (σ i)) (B i)) *
        ∏ i ∈ S, independent w (L (σ i)) (B i)) = 0 := by
  have hz : (contrast w L B).det = 0 := by rw [factor, Matrix.det_mul, Matrix.det_mul, centered_det w hw]; ring
  rw [Matrix.det_apply'] at hz
  simpa only [contrast, Matrix.of_apply, Finset.prod_sub] using hz


/-- A partial matching records the partner of every right slot and the independent left slots. -/
def matchingKey (σ : Equiv.Perm I) (S : Finset I) : (I → Option I) × Finset I :=
  (fun i => if i ∈ S then none else some (σ i), S.image σ)

/-- Only partial matchings arising from actual pair and singleton preparations are included. -/
def Preparation (I : Type*) [Fintype I] [DecidableEq I] :=
  {x : (I → Option I) × Finset I // ∃ (σ : Equiv.Perm I) (S : Finset I), x = matchingKey σ S}

noncomputable instance : Fintype (Preparation I) := by
  unfold Preparation
  classical
  infer_instance
private def prepare (σ : Equiv.Perm I) (S : Finset I) : Preparation I :=
  ⟨matchingKey σ S, σ, S, rfl⟩

/-- Joint response of the tied blocks and unmatched singletons of one ordered preparation. -/
def response (p : Preparation I) (w : I → R) (L B : Matrix I I R) : R :=
  (∏ i, match p.val.1 i with
    | none => mean w (B i)
    | some j => shared w (L j) (B i)) * ∏ j ∈ p.val.2, mean w (L j)

private theorem response_prepare (σ : Equiv.Perm I) (S : Finset I) (w : I → R)
    (L B : Matrix I I R) : response (prepare σ S) w L B =
    (∏ i ∈ univ \ S, shared w (L (σ i)) (B i)) * ∏ i ∈ S, independent w (L (σ i)) (B i) := by
  classical
  unfold response prepare matchingKey
  simp only
  rw [Finset.prod_image (fun a _ b _ e => σ.injective e)]
  let f : I → R := fun i => match (if i ∈ S then none else some (σ i)) with
    | none => mean w (B i)
    | some j => shared w (L j) (B i)
  change (∏ i, f i) * _ = _
  rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ S)]
  have a : (∏ i ∈ univ \ S, f i) = ∏ i ∈ univ \ S, shared w (L (σ i)) (B i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f, (Finset.mem_sdiff.mp hi).2]
  have b : (∏ i ∈ S, f i) = ∏ i ∈ S, mean w (B i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [f, hi]
  rw [a,b]
  simp [independent, Finset.prod_mul_distrib, mul_comm, mul_left_comm, mul_assoc]

private theorem unique_complete (σ : Equiv.Perm I) (S : Finset I) :
    prepare σ S = prepare 1 ∅ ↔ σ = 1 ∧ S = ∅ := by
  constructor
  · intro h
    have e := congrArg (fun p : Preparation I => p.val.2) h
    have empty : S = ∅ := by simpa [prepare, matchingKey] using e
    subst S
    have partner := congrArg (fun p : Preparation I => p.val.1) h
    refine ⟨?_, rfl⟩
    ext i
    simpa [prepare, matchingKey] using congrFun partner i
  · rintro ⟨rfl,rfl⟩
    rfl

private noncomputable def coefficient (p : Preparation I) : ℝ := by
  classical
  exact ∑ σ : Equiv.Perm I, ∑ S : Finset I, if prepare σ S = p then
    (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ)^S.card else 0

private theorem complete_coefficient : coefficient (prepare (1 : Equiv.Perm I) ∅) = 1 := by
  classical
  simp [coefficient, unique_complete, ite_and]

private theorem sum_coefficient (f : Preparation I → ℝ) :
    ∑ p, coefficient p * f p =
    ∑ σ : Equiv.Perm I, ∑ S : Finset I,
      ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ)^S.card) * f (prepare σ S) := by
  classical
  simp only [coefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem invisible [Nonempty I] (w : I → ℝ) (hw : ∑ a, w a = 1) (L B : Matrix I I ℝ) :
    ∑ p, coefficient p * response p w L B = 0 := by
  rw [sum_coefficient]
  simpa [response_prepare, Finset.mul_sum, mul_assoc] using (determinant_identity w hw L B)

private theorem zero_mass [Nonempty I] : ∑ p : Preparation I, coefficient p = 0 := by
  classical
  let a : I := Classical.choice inferInstance
  let w : I → ℝ := fun i => if i = a then 1 else 0
  have hw : ∑ i, w i = 1 := by simp [w]
  let E : Matrix I I ℝ := Matrix.of fun _ _ => 1
  have hr (p : Preparation I) : response p w E E = 1 := by
    obtain ⟨x,σ,S,rfl⟩ := p
    change response (prepare σ S) w E E = 1
    rw [response_prepare]
    simp [E, shared, independent, mean, hw]
  simpa [hr] using invisible w hw E E

/-- A mixture is a probability mass function on labelled partial matchings. -/
def IsProbability (p : Preparation I → ℝ) : Prop := (∀ t, 0 ≤ p t) ∧ ∑ t, p t = 1

/-- Mean joint reading from a mixture of actual pair and singleton preparations. -/
noncomputable def reading (p : Preparation I → ℝ) (w : I → ℝ) (L B : Matrix I I ℝ) : ℝ :=
  ∑ t, p t * response t w L B

/-- Difference of joint readings, indexed by normalized palettes and both response tables. -/
noncomputable def contrastProfile (p : (Preparation I → ℝ) × (Preparation I → ℝ))
    (w : {w : I → ℝ // ∑ a, w a = 1}) (L B : Matrix I I ℝ) : ℝ :=
  reading p.1 w.val L B - reading p.2 w.val L B

private theorem sum_quotient (f : Preparation I → ℝ) (z : ℝ) :
    (∑ t, f t) / z = ∑ t, f t / z := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Two distinct probability mixtures on actual partial matchings give equal joint readings
for every normalized real palette and every pair of response tables on the 2|I| slots. -/
theorem matching_obstruction [Nonempty I] :
    ∃ p : (Preparation I → ℝ) × (Preparation I → ℝ),
      IsProbability p.1 ∧ IsProbability p.2 ∧ p.1 ≠ p.2 ∧ contrastProfile p = 0 := by
  classical
  let d : Preparation I → ℝ := coefficient
  let Z : ℝ := ∑ t, |d t|
  let c : Preparation I := prepare 1 ∅
  have hc : d c = 1 := complete_coefficient
  have hZ : 0 < Z := Finset.sum_pos' (fun t _ => abs_nonneg (d t))
    ⟨c, mem_univ _, by rw [hc]; norm_num⟩
  let μ : Preparation I → ℝ := fun t => (|d t| + d t) / Z
  let ν : Preparation I → ℝ := fun t => |d t| / Z
  have hd : ∑ t, d t = 0 := zero_mass
  refine ⟨(μ,ν),⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro t
    exact div_nonneg (by linarith [neg_le_abs (d t)]) hZ.le
  · change ∑ t, (|d t| + d t) / Z = 1
    rw [← sum_quotient, Finset.sum_add_distrib, hd, add_zero]
    exact div_self hZ.ne'
  · intro t
    exact div_nonneg (abs_nonneg _) hZ.le
  · change ∑ t, |d t| / Z = 1
    rw [← sum_quotient]
    exact div_self hZ.ne'
  · intro same
    have e := congrFun same c
    change (|d c| + d c) / Z = |d c| / Z at e
    have equal := (div_left_inj' hZ.ne').mp e
    rw [hc, abs_one] at equal
    linarith
  · funext palette L B
    obtain ⟨w, hw⟩ := palette
    apply sub_eq_zero.mpr
    have h := invisible w hw L B
    change ∑ t, ((|d t| + d t) / Z) * response t w L B = ∑ t, (|d t| / Z) * response t w L B
    simp only [div_mul_eq_mul_div, ← sum_quotient, add_mul, Finset.sum_add_distrib]
    change (_ + ∑ t, coefficient t * response t w L B) / Z = _
    rw [h, add_zero]

end D5.S3.Observer.Tomography.PaletteCovariance
