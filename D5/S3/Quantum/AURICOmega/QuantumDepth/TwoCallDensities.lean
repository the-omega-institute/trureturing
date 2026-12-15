/- GID: D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Output densities under reuse of one sampled word. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
import D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
import D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw
import Mathlib.LinearAlgebra.Matrix.PosDef

open Matrix Finset
open D5.S3.Quantum.AURICOmega.QuantumDepth.AxisDephasing
open D5.S3.Quantum.AURICOmega.QuantumDepth.OneCall (Residues sideClass)
open D5.S3.Quantum.AURICOmega.QuantumDepth.ResidueLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BilateralChannel
open scoped Kronecker ComplexOrder
set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities

private theorem diagonal_trace_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (effect : Matrix ι ι ℂ) (μ : ι → ℝ) :
    ((effect * diagonal (fun i => (μ i : ℂ))).trace).re =
      ∑ i, (effect i i).re * μ i := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- Average over the sixteen physical axis-basis matrices conditional on the two residues. -/
def twoCallConditional (rs : Residues) (X : Matrix Cell Cell ℂ) (u v : Cell) : ℂ :=
  (1/16 : ℂ) * ∑ a : Cell, ∑ b : Cell,
    (∑ l ∈ sideClass rs.1, ∑ r ∈ sideClass rs.2,
      ((twoCallEntry l r u a * twoCallEntry l r v b : ℚ) : ℂ)) * X a b

/-- The conditional output retains exactly the squared-amplitude law, moved
by the two residues. All off-diagonal entries vanish. -/
private theorem twoCallConditional_eq (rs : Residues) (X : Matrix Cell Cell ℂ) (u v : Cell) :
    twoCallConditional rs X u v =
      if u = v then ∑ a : Cell, if u = move rs a then X a a else 0 else 0 := by
  have coeff (a b : Cell) :
      (∑ l ∈ sideClass rs.1, ∑ r ∈ sideClass rs.2,
        ((twoCallEntry l r u a * twoCallEntry l r v b : ℚ) : ℂ)) =
        if a = b ∧ u = move rs a ∧ v = move rs a then 16 else 0 := by
    have h := conditional_twoCall_coefficients rs u v a b
    by_cases hyp : a = b ∧ u = move rs a ∧ v = move rs a
    · rw [ite_eq_left hyp] at h ⊢
      exact_mod_cast h
    · rw [ite_eq_right hyp] at h ⊢
      exact_mod_cast h
  unfold twoCallConditional
  simp only [coeff, ite_mul, zero_mul]
  by_cases huv : u = v
  · subst v
    rw [ite_eq_left rfl]
    have collapse (a : Cell) :
        (∑ b : Cell, if a = b ∧ u = move rs a ∧ u = move rs a then 16 * X a b else 0) =
          (16 : ℂ) * (if u = move rs a then X a a else 0) := by
      by_cases h : u = move rs a
      · simp [h, Finset.sum_ite_eq]
      · simp [h]
    rw [show (∑ a : Cell, ∑ b : Cell, if a = b ∧ u = move rs a ∧ u = move rs a then
        (16 : ℂ) * X a b else 0) =
        ∑ a : Cell, (16 : ℂ) * (if u = move rs a then X a a else 0) from
      Finset.sum_congr rfl (fun a _ => collapse a), ← Finset.mul_sum]
    ring
  · rw [ite_eq_right huv]
    have aside (a b : Cell) : ¬(a=b ∧ u=move rs a ∧ v=move rs a) :=
      fun ⟨_,hu,hv⟩ => huv (hu.trans hv.symm)
    simp only [show ∀ a b : Cell, (if a=b ∧ u=move rs a ∧ v=move rs a then
      (16 : ℂ) * X a b else 0) = 0 from fun a b => ite_eq_right (aside a b),
      Finset.sum_const_zero, mul_zero]

/-- The actual bilateral gate, used on both quantum registers. -/
private def gate (a b : Side) : Matrix (Fin 4) (Fin 4) ℚ :=
  bilateralMatrix (projectiveHurwitz a) (projectiveHurwitz b)

private def physicalTwoCallEntry (a b : Side) (u i : Cell) : ℚ :=
  ∑ x : Cell, axisPairInput u x * (((gate a b) ⊗ₖ (gate a b)) *ᵥ axisPairInput i) x

/-- The signed permutation entry is the matrix element of the physical tensor-square
gate between normalized bilateral input and output vectors. -/
private theorem physical_twoCall_basis_entry (a b : Side) (u i : Cell) :
    physicalTwoCallEntry a b u i = twoCallEntry a b u i := by
  unfold physicalTwoCallEntry
  have h : ((gate a b) ⊗ₖ (gate a b)) *ᵥ axisPairInput i =
      (axisSign a i.1 * axisSign b i.2) •
        axisPairInput (move (rotationResidue a, rotationResidue b) i) :=
    physical_twoCall_axisPair (a,b) i
  rw [h]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ (x : Cell) (c : ℚ) (j : Cell), axisPairInput u x * (c * axisPairInput j x) =
    c * (axisPairInput u x * axisPairInput j x) from fun x c j => by ring, ← Finset.mul_sum]
  rw [axisPairInput_inner]
  simp only [twoCallEntry, mul_ite, mul_one, mul_zero]

theorem sum_side_classes {R : Type*} [AddCommMonoid R] (f : Side → Side → R) :
    (∑ a : Side, ∑ b : Side, f a b) =
      ∑ rs : Residues, ∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2, f a b := by
  rw [Fintype.sum_prod_type, ← Finset.sum_fiberwise (Finset.univ : Finset Side) rotationResidue]
  apply Finset.sum_congr rfl
  intro r _
  change (∑ a ∈ sideClass r, ∑ b : Side, f a b) =
    ∑ s : ZMod 3, ∑ a ∈ sideClass r, ∑ b ∈ sideClass s, f a b
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  exact (Finset.sum_fiberwise (Finset.univ : Finset Side) rotationResidue (f a)).symm

theorem side_law_mass (n : ℕ) (a : Side) :
    sideLawAfterMore n a = mass (zeroResidueMass (n+1)) (rotationResidue a) / 4 := by
  rw [sideLawAfterMore_formula]
  unfold mass residueWeight
  split <;> ring

/-- Average output in the orthonormal bilateral basis when the two calls reuse
one sampled word of depth n+1. -/
def sharedWordOutput (n : ℕ) (X : Matrix Cell Cell ℂ) : Matrix Cell Cell ℂ := fun u v =>
  ∑ i : Cell, ∑ j : Cell,
    (∑ a : Side, ∑ b : Side,
      ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ) *
      ((twoCallEntry a b u i * twoCallEntry a b v j : ℚ) : ℂ)) * X i j

/-- Actual mean output in the bilateral basis. Each word acts by the
tensor square of its physical bilateral quaternion matrix. -/
def physicalWordOutput (n : ℕ) (X : Matrix Cell Cell ℂ) : Matrix Cell Cell ℂ := fun u v =>
  ∑ i : Cell, ∑ j : Cell,
    (∑ a : Side, ∑ b : Side,
      ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ) *
      ((physicalTwoCallEntry a b u i * physicalTwoCallEntry a b v j : ℚ) : ℂ)) * X i j

/-- The actual tensor-square output equals the signed permutation model. -/
theorem physicalWordOutput_eq_sharedWordOutput (n : ℕ) (X : Matrix Cell Cell ℂ) :
    physicalWordOutput n X = sharedWordOutput n X := by
  ext u v
  simp only [physicalWordOutput, sharedWordOutput, physical_twoCall_basis_entry]

/-- The physical two-query average is the residue mixture of the conditional
channels. The conditional channel is diagonal in the bilateral basis. -/
private theorem sharedWordOutput_eq (n : ℕ) (X : Matrix Cell Cell ℂ) (u v : Cell) :
    sharedWordOutput n X u v =
      ∑ rs : Residues, (pairLaw (zeroResidueMass (n+1)) rs : ℂ) *
        twoCallConditional rs X u v := by
  let p := zeroResidueMass (n+1)
  let coeff (i j : Cell) (a b : Side) := ((twoCallEntry a b u i * twoCallEntry a b v j : ℚ) : ℂ)
  have hcoeff (i j : Cell) :
      (∑ a : Side, ∑ b : Side,
        ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ) * coeff i j a b) =
      ∑ rs : Residues, ((pairLaw p rs : ℂ) * (1/16 : ℂ)) *
        (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2, coeff i j a b) := by
    rw [sum_side_classes]
    apply Finset.sum_congr rfl
    intro rs _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rw [side_law_mass, side_law_mass, ha', hb']
    simp only [pairLaw, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  unfold sharedWordOutput twoCallConditional
  change (∑ i : Cell, ∑ j : Cell,
    (∑ a : Side, ∑ b : Side, ((sideLawAfterMore n a * sideLawAfterMore n b : ℝ) : ℂ) *
      coeff i j a b) * X i j) =
    ∑ rs : Residues, (pairLaw p rs : ℂ) *
      ((1/16 : ℂ) * ∑ i : Cell, ∑ j : Cell,
        (∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2, coeff i j a b) * X i j)
  simp only [hcoeff]
  let g (rs : Residues) (i j : Cell) :=
    ((pairLaw p rs : ℂ) * (1/16 : ℂ)) *
      ((∑ a ∈ sideClass rs.1, ∑ b ∈ sideClass rs.2, coeff i j a b) * X i j)
  calc
    _ = ∑ i : Cell, ∑ j : Cell, ∑ rs : Residues, g rs i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, Finset.sum_mul, mul_assoc]
    _ = ∑ i : Cell, ∑ rs : Residues, ∑ j : Cell, g rs i j :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ rs : Residues, ∑ i : Cell, ∑ j : Cell, g rs i j :=
      Finset.sum_comm
    _ = _ := by
      simp only [g, Finset.mul_sum, mul_assoc]

/-- Pure-state density of the input expressed in the orthonormal bilateral basis. -/
def pureDensity (ψ : Cell → ℂ) : Matrix Cell Cell ℂ :=
  fun i j => amplitudes ψ i * star (amplitudes ψ j)

/-- The independently sampled residue pair and the pure input's squared coefficient. -/
def pureWordMass (ψ : Cell → ℂ) (p : ℝ) (t : Residues × Cell) : ℝ :=
  pairLaw p t.1 * Complex.normSq (amplitudes ψ t.2)

private def outputMass (ψ : Cell → ℂ) (p : ℝ) (u : Cell) : ℝ :=
  ∑ t : Residues × Cell, if u = move t.1 t.2 then pureWordMass ψ p t else 0

/-- Actual mean output density under reuse of a word. The diagonal is the
pushforward of the product of the residue law and the squared input amplitudes. -/
theorem sharedWordOutput_pure_density (n : ℕ) (ψ : Cell → ℂ) :
    sharedWordOutput n (pureDensity ψ) =
      diagonal (fun u => (outputMass ψ (zeroResidueMass (n+1)) u : ℂ)) := by
  ext u v
  rw [sharedWordOutput_eq]
  simp only [twoCallConditional_eq]
  by_cases huv : u = v
  · subst v
    rw [Matrix.diagonal_apply_eq]
    rw [show outputMass ψ (zeroResidueMass (n+1)) u =
      ∑ r : Residues, ∑ i : Cell, if u = move r i then
        pureWordMass ψ (zeroResidueMass (n+1)) (r,i) else 0 from
      Fintype.sum_prod_type _]
    simp only [ite_true, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : u = move r i
    · simp only [h, ite_true, pureDensity, pureWordMass, Complex.ofReal_mul,
        Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    · simp [h]
  · simp [huv]

/-- Long-depth measurement probability computed by the trace rule. -/
def physicalLongDecision (n : ℕ) (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ) : ℝ :=
  ((E * physicalWordOutput n (pureDensity ψ)).trace).re

/-- The physical trace of an arbitrary measurement effect agrees with the
dephased classical experiment on the actual tensor-square output. -/
theorem physicalLongDecision_eq (n : ℕ) (ψ : Cell → ℂ) (E : Matrix Cell Cell ℂ) :
    physicalLongDecision n ψ E =
      ∑ t : Residues × Cell, (E (move t.1 t.2) (move t.1 t.2)).re *
        pureWordMass ψ (zeroResidueMass (n+1)) t := by
  unfold physicalLongDecision
  rw [physicalWordOutput_eq_sharedWordOutput, sharedWordOutput_pure_density, diagonal_trace_effect]
  unfold outputMass
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]

end D5.S3.Quantum.AURICOmega.QuantumDepth.TwoCallDensities
