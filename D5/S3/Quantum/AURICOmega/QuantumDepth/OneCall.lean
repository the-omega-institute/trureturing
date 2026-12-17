/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/OneCall
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete depolarization by one ordinary query to a uniform bilateral word. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.GateCoordinates
import Mathlib.Analysis.Complex.Basic

/-! A single ordinary query to a uniform bilateral word. -/

open Finset Matrix
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.QuaternionCoordinates
  (bilat inner)
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates
  (bilateral_hilbert_product)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber (residue_population)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall

abbrev Axis := Fin 4
abbrev Residues := ZMod 3 × ZMod 3

/-- Entries of the physical bilateral quaternion action in the standard basis. -/
def gateEntry (ab : Side × Side) (i j : Fin 4) : ℚ :=
  bilateralMatrix (projectiveHurwitz ab.1) (projectiveHurwitz ab.2) i j

def sideClass (r : ZMod 3) : Finset Side := univ.filter (fun s => rotationResidue s = r)

private def sideDot (a b : Side) : ℚ :=
  let x := projectiveHurwitz a
  let y := projectiveHurwitz b
  x.re*y.re + x.imI*y.imI + x.imJ*y.imJ + x.imK*y.imK

private theorem same_class_orthonormal (a b : Side) (h : rotationResidue a = rotationResidue b) :
    sideDot a b = if a = b then 1 else 0 := by
  have checked : ∀ a b : Side, rotationResidue a = rotationResidue b →
      sideDot a b = if a = b then 1 else 0 := by decide +kernel
  exact checked a b h

private def classIndex (r : ZMod 3) : Axis ≃ ↥(sideClass r) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (residue_population r).symm)

private def classSide (r : ZMod 3) (i : Axis) : Side := classIndex r i

private theorem selected_residue (r : ZMod 3) (i : Axis) : rotationResidue (classSide r i) = r :=
  (Finset.mem_filter.mp (classIndex r i).property).2

private theorem classSide_eq_iff (r : ZMod 3) (i j : Axis) :
    classSide r i = classSide r j ↔ i = j :=
  ⟨fun h => (classIndex r).injective (Subtype.ext h), congrArg (classSide r)⟩

private theorem sum_class (r : ZMod 3) (f : Side → ℚ) :
    (∑ i : Axis, f (classSide r i)) = ∑ a ∈ sideClass r, f a := by
  rw [show (∑ i : Axis, f (classSide r i)) =
      ∑ a : ↥(sideClass r), f a from Equiv.sum_comp (classIndex r) (fun a => f a)]
  exact Finset.sum_attach _ _

private abbrev Cell := Axis × Axis

private def cosetBasis (rs : Residues) : Matrix Cell Cell ℚ := fun position entry =>
  gateEntry (classSide rs.1 position.1, classSide rs.2 position.2) entry.1 entry.2 / 2

private theorem cosetBasis_rows (rs : Residues) :
    cosetBasis rs * (cosetBasis rs)ᵀ = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  let a := classSide rs.1 x.1
  let b := classSide rs.2 x.2
  let c := classSide rs.1 y.1
  let d := classSide rs.2 y.2
  have h := bilateral_hilbert_product (projectiveHurwitz a) (projectiveHurwitz b)
    (projectiveHurwitz c) (projectiveHurwitz d)
  change (∑ t : Cell, (gateEntry (a,b) t.1 t.2 / 2) * (gateEntry (c,d) t.1 t.2 / 2)) =
    sideDot a c * sideDot b d at h
  change (∑ t : Cell, (gateEntry (a,b) t.1 t.2 / 2) * (gateEntry (c,d) t.1 t.2 / 2)) =
    if x = y then 1 else 0
  rw [h, same_class_orthonormal a c (by simp [a,c,selected_residue]),
    same_class_orthonormal b d (by simp [b,d,selected_residue])]
  dsimp only [a,b,c,d]
  simp only [classSide_eq_iff]
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> simp [h₁,h₂,Prod.mk.injEq]

/-- Orthogonality and completeness give the same matrix-unit coefficients at every residue pair. -/
private theorem uniform_coset_channel_coefficients (rs : Residues) (ij kl : Cell) :
    ∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
      gateEntry (a,b) ij.1 kl.1 * gateEntry (a,b) ij.2 kl.2 =
      if ij.1 = ij.2 ∧ kl.1 = kl.2 then 4 else 0 := by
  have cols := mul_eq_one_comm.mp (cosetBasis_rows rs)
  have h := congrArg (fun M : Matrix Cell Cell ℚ => M (ij.1,kl.1) (ij.2,kl.2)) cols
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Prod.mk.injEq,
    cosetBasis] at h
  have h' : (∑ x : Cell, (1/4 : ℚ) *
      (gateEntry (classSide rs.1 x.1,classSide rs.2 x.2) ij.1 kl.1 *
       gateEntry (classSide rs.1 x.1,classSide rs.2 x.2) ij.2 kl.2)) =
      if ij.1 = ij.2 ∧ kl.1 = kl.2 then 1 else 0 := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro x _
    ring
  let f (a b : Side) := gateEntry (a,b) ij.1 kl.1 * gateEntry (a,b) ij.2 kl.2
  have regroup :
      (∑ x : Cell, f (classSide rs.1 x.1) (classSide rs.2 x.2)) =
        ∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2, f a b := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Axis, ∑ b ∈ sideClass rs.2, f (classSide rs.1 i) b :=
        Finset.sum_congr rfl (fun i _ => sum_class rs.2 (f (classSide rs.1 i)))
      _ = _ := sum_class rs.1 (fun a => ∑ b ∈ sideClass rs.2, f a b)
  change (∑ x : Cell, (1/4 : ℚ)*f (classSide rs.1 x.1) (classSide rs.2 x.2)) = _ at h'
  rw [← Finset.mul_sum, regroup] at h'
  change (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2, f a b) = _
  by_cases he : ij.1 = ij.2 ∧ kl.1 = kl.2 <;> simp [he] at h' ⊢ <;> linarith

/-- The equal mixture over the sixteen bilateral actions in the two
selected residue classes, with the reference coordinates left untouched. -/
def cosetAction {R : Type*} (rs : Residues)
    (X : (Axis × R) → (Axis × R) → ℂ) (i j : Axis) (u v : R) : ℂ :=
  (1/16 : ℂ) * ∑ k : Axis, ∑ l : Axis,
    (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
      ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) * X (k,u) (l,v)

/-- The signal is completely depolarized at each residue pair.
The reference keeps exactly its original marginal. -/
theorem cosetAction_eq {R : Type*} (rs : Residues)
    (X : (Axis × R) → (Axis × R) → ℂ) (i j : Axis) (u v : R) :
    cosetAction rs X i j u v = if i = j then (∑ k : Axis, X (k,u) (k,v)) / 4 else 0 := by
  have coeff (k l : Axis) :
      (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2,
        ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) =
        if i = j ∧ k = l then 4 else 0 := by
    have h := uniform_coset_channel_coefficients rs (i,j) (k,l)
    by_cases hkl : i = j ∧ k = l
    · rw [ite_eq_left hkl] at h ⊢
      exact_mod_cast h
    · rw [ite_eq_right hkl] at h ⊢
      exact_mod_cast h
  unfold cosetAction
  simp only [coeff]
  by_cases hij : i = j
  · subst j
    have diagonal (k : Axis) :
        (∑ l : Axis, if k = l then (4 : ℂ) * X (k,u) (l,v) else 0) = 4 * X (k,u) (k,v) := by
      simp [Finset.sum_ite_eq]
    simp only [true_and, ite_mul, zero_mul, ite_true, diagonal, ← Finset.mul_sum]
    ring
  · simp [hij]

/-- The common averaging law over the actual bilateral pairs sampled after a positive depth. -/
def physicalChannelAtDepth {R : Type*} (n : ℕ)
    (X : (Axis × R) → (Axis × R) → ℂ) (i j : Axis) (u v : R) : ℂ :=
  ∑ k : Axis, ∑ l : Axis,
    (∑ a : Side, ∑ b : Side,
      ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ) *
        ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) * X (k,u) (l,v)

/-- After any positive number of uniform bilateral draws, the one-use channel
depolarizes the signal and retains the reference marginal. -/
theorem physical_positive_depth_one_call {R : Type*} (n : ℕ)
    (X : (Axis × R) → (Axis × R) → ℂ) (i j : Axis) (u v : R) :
    physicalChannelAtDepth n X i j u v =
      if i = j then (∑ k : Axis, X (k,u) (k,v)) / 4 else 0 := by
  let p := zeroResidueMass (n+1)
  let w (r : ZMod 3) := residueWeight p r
  have cast_side (a : Side) : (sideLawAfterMore n a : ℂ) = (w (rotationResidue a) : ℂ) :=
    congrArg ((↑) : ℝ → ℂ) (sideLawAfterMore_formula n a)
  have total : ∑ r : ZMod 3, (w r : ℂ) = 1/4 := by
    have each : (∑ a : Side, (w (rotationResidue a) : ℂ)) = ∑ r : ZMod 3, 4*(w r : ℂ) := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset Side) rotationResidue]
      apply Finset.sum_congr rfl
      intro r _
      calc
        _ = ∑ _a ∈ sideClass r, (w r : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [(Finset.mem_filter.mp ha).2]
        _ = _ := by
          simp only [Finset.sum_const, show (sideClass r).card = 4 from residue_population r]
          norm_num
    rw [← Finset.mul_sum] at each
    have h : (∑ a : Side, (sideLawAfterMore n a : ℂ)) = 1 := by
      exact_mod_cast sideLawAfterMore_mass n
    simp only [cast_side, each] at h
    linear_combination h / 4
  have coefficient (k l : Axis) :
      (∑ a : Side, ∑ b : Side,
        ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ) *
          ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) =
        if i = j ∧ k = l then 1/4 else 0 := by
    simp only [Complex.ofReal_mul, cast_side]
    rw [← Finset.sum_fiberwise (Finset.univ : Finset Side) rotationResidue]
    have outer (r : ZMod 3) :
        (∑ a ∈ sideClass r, ∑ b : Side, (w (rotationResidue a) : ℂ) *
          (w (rotationResidue b) : ℂ) * ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) =
        ∑ s : ZMod 3, ((w r : ℂ) * (w s : ℂ)) *
          (∑ a ∈ sideClass r, ∑ b ∈ sideClass s,
            ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) := by
      calc
        _ = ∑ a ∈ sideClass r, ∑ s : ZMod 3, ∑ b ∈ sideClass s,
            ((w r : ℂ) * (w s : ℂ)) *
              ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.sum_fiberwise (Finset.univ : Finset Side) rotationResidue]
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro b hb
          rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2]
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          simp only [Finset.mul_sum]
    simp_rw [show (Finset.univ.filter (fun a : Side => rotationResidue a = _)) = sideClass _ from rfl]
    simp_rw [outer]
    have uniform (r s : ZMod 3) :
        (∑ a ∈ sideClass r, ∑ b ∈ sideClass s,
          ((gateEntry (a,b) i k * gateEntry (a,b) j l : ℚ) : ℂ)) =
          if i = j ∧ k = l then 4 else 0 := by
      have h := uniform_coset_channel_coefficients (r,s) (i,j) (k,l)
      by_cases he : i = j ∧ k = l
      · rw [ite_eq_left he] at h ⊢
        exact_mod_cast h
      · rw [ite_eq_right he] at h ⊢
        exact_mod_cast h
    simp_rw [uniform]
    by_cases he : i = j ∧ k = l
    · rw [ite_eq_left he]
      simp only [he]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, total]
      norm_num
    · simp [he]
  unfold physicalChannelAtDepth
  simp only [coefficient]
  by_cases hij : i = j
  · subst j
    have diag (k : Axis) :
        (∑ l : Axis, if k = l then (1/4 : ℂ) * X (k,u) (l,v) else 0) =
        (1/4 : ℂ) * X (k,u) (k,v) := by
      simp [Finset.sum_ite_eq]
    simp only [true_and, ite_mul, zero_mul, ite_true, diag, ← Finset.mul_sum]
    ring
  · simp [hij]

/-- Any measurement of the single-query output (including an arbitrary
reference) has equal-prior success one half at any two positive depths. -/
theorem one_call_success (n m : ℕ) {R : Type*}
    (X : (Fin 4 × R) → (Fin 4 × R) → ℂ)
    (decision : (Fin 4 → Fin 4 → R → R → ℂ) → ℝ) :
    (1 - decision (physicalChannelAtDepth n X) + decision (physicalChannelAtDepth m X))/2 =
      1/2 := by
  have identical : physicalChannelAtDepth n X = physicalChannelAtDepth m X := by
    funext i j u v
    rw [physical_positive_depth_one_call, physical_positive_depth_one_call]
  rw [identical]
  ring

end D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall
