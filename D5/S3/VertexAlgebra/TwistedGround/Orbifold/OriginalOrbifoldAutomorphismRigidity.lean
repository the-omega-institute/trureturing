/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldAutomorphismRigidity
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/OriginalOrbifoldAutomorphismRigidity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native fixed-sector rigidity from the stress mode and twisted vacuum pairing. -/

import D5.S3.VertexAlgebra.HalfFock.LatticeHalfFockOddFixedModeIrreducibility
import D5.S3.VertexAlgebra.HalfFock.NormFourFirstGradeSpectrum
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldFaithfulness
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldTranslation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! The original modes determine the sign of any automorphism over the fixed sector. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped VertexOperator

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldAutomorphismRigidity

open LatticeGeneratingFieldLocality LatticeInvolution
open LatticeHalfFock LatticeHalfFockChargedTensorCoefficients LatticeHalfFockCorrectedField
open LatticeHalfFockGradedTrace
open HalfFock.LatticeHalfFockParityField HalfFock.LatticeHalfFockOddFixedModeIrreducibility
open HalfFock.NormFourFirstGradeSpectrum
open OriginalOrbifoldField
open OriginalFourMChargeCoset (originalI)
open private stress from D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldTranslation
open private mixedMode from D5.S3.VertexAlgebra.TwistedGround.MixedJacobiFinite

private theorem stress_one_val (D : LatticeData) (hu : IsUnit D.G.det)
    (v : paritySpace D hu (-1)) :
    (((fixedParitySlice D hu (-1) (stress D))[[1]]) v : ActualTensor D hu) =
      actualTensorL0 D hu v.val := by
  change ((correctedField D hu
    (LatticeActualConformalState.omega D (HalfFockSpectralFiberSource.actualInverse D))).coeff
      (-4)) v.val = _
  rw [LatticeHalfFockCorrectedConformal.correctedField_omega D hu _
    (HalfFockSpectralFiberSource.actualInverse_left D hu)]
  simp only [tensorStressField, HVertexOperator.coeff_of_coeff, stressCoeff,
    show (-4 : ℤ) % 2 = 0 by decide, ite_eq_left,
    show (-(-4 : ℤ) - 4) / 2 = 0 by decide]
  rfl

private theorem energy_two_finrank (D : LatticeData) (hu : IsUnit D.G.det)
    (h24 : D.rank = 24) : Module.finrank ℂ (parityMinusEnergyTwo D hu) = 98304 := by
  rw [← actual_grade_one_eq_parity_minus_energy_two D hu h24]
  exact (actual_rank24_grade_one_finrank_98304 D hu h24).2.1

private theorem exists_eigenvalue_from_energy_two (D : LatticeData) (hu : IsUnit D.G.det)
    (h24 : D.rank = 24) (f : Module.End ℂ (paritySpace D hu (-1)))
    (commutes : ∀ (a : FixedCarrier D) (n : ℤ) (v : paritySpace D hu (-1)),
      f (((fixedParitySlice D hu (-1) a)[[n]]) v) =
        ((fixedParitySlice D hu (-1) a)[[n]]) (f v)) :
    ∃ eigenvalue : ℂ, f.HasEigenvalue eigenvalue := by
  let energy := parityMinusEnergyTwo D hu
  let incl : energy →ₗ[ℂ] paritySpace D hu (-1) :=
    Submodule.inclusion inf_le_left
  have hdim : Module.finrank ℂ energy = 98304 := energy_two_finrank D hu h24
  have hpos : 0 < Module.finrank ℂ energy := by rw [hdim]; decide
  let : FiniteDimensional ℂ energy := FiniteDimensional.of_finrank_pos hpos
  let : Nontrivial energy := Module.nontrivial_of_finrank_pos hpos
  have stable (v : energy) : (f (incl v)).val ∈ energy := by
    refine ⟨(f (incl v)).property, Module.End.mem_eigenspace_iff.mpr ?_⟩
    have hv : ((fixedParitySlice D hu (-1) (stress D))[[1]]) (incl v) = (2 : ℂ) • incl v := by
      apply Subtype.ext
      rw [stress_one_val]
      exact Module.End.mem_eigenspace_iff.mp v.property.2
    have h := congrArg Subtype.val (commutes (stress D) 1 (incl v)).symm
    simpa only [hv, map_smul, stress_one_val, Submodule.coe_smul] using h
  let fEnergy : Module.End ℂ energy :=
    (((paritySpace D hu (-1)).subtype.comp f).comp incl).codRestrict energy stable
  obtain ⟨eigenvalue, heigenvalue⟩ := fEnergy.exists_eigenvalue
  obtain ⟨v, hv⟩ := heigenvalue.exists_hasEigenvector
  refine ⟨eigenvalue, Module.End.hasEigenvalue_of_hasEigenvector (x := incl v) ⟨?_, ?_⟩⟩
  · apply Module.End.mem_eigenspace_iff.mpr
    apply Subtype.ext
    exact congrArg (fun w : energy => w.val) hv.apply_eq_smul
  · intro he
    exact hv.2 ((Submodule.inclusion_injective inf_le_left) he)

private theorem fixedVacuum_ne_zero (D : LatticeData) : fixedVacuum D ≠ 0 := by
  intro h
  have h₀ := congrArg (fun a : FixedCarrier D => a.val 0) h
  simp [fixedVacuum, LatticeAllStateField.vacuum] at h₀

/-- The native rank-24 orbifold automorphisms that fix the fixed sector pointwise
and preserve the negative twisted sector are exactly the identity and the
equivalence acting by minus the identity on the negative twisted sector. -/
theorem automorphism_eq_id_or_sign_iff (D : LatticeData) (hu : IsUnit D.G.det)
    (hD : Matrix.PosDef (D.G.map (Int.cast : ℤ → ℝ))) (h24 : D.rank = 24)
    (e : Carrier D hu ≃ₗ[ℂ] Carrier D hu) :
    ((∀ a : FixedCarrier D, e (a, 0) = (a, 0)) ∧
      (∀ v : paritySpace D hu (-1), (e (0, v)).1 = 0) ∧
      (∀ (n : ℤ) (a b : Carrier D hu),
        e (((Y D hu hD a)[[n]]) b) = ((Y D hu hD (e a))[[n]]) (e b))) ↔
      e = LinearEquiv.refl ℂ (Carrier D hu) ∨
        e = (LinearEquiv.refl ℂ (FixedCarrier D)).prodCongr
          (LinearEquiv.neg ℂ : paritySpace D hu (-1) ≃ₗ[ℂ] paritySpace D hu (-1)) := by
  constructor
  · rintro ⟨hfixed, hnegative, hY⟩
    let f : Module.End ℂ (paritySpace D hu (-1)) :=
      (LinearMap.snd ℂ _ _).comp (e.toLinearMap.comp (LinearMap.inr ℂ _ _))
    have on_negative (v : paritySpace D hu (-1)) : e (0, v) = (0, f v) :=
      Prod.ext (hnegative v) rfl
    have commutes (a : FixedCarrier D) (n : ℤ) (v : paritySpace D hu (-1)) :
        f (((fixedParitySlice D hu (-1) a)[[n]]) v) =
          ((fixedParitySlice D hu (-1) a)[[n]]) (f v) := by
      simpa only [Y_fixed_ncoeff_apply, map_zero, hfixed, on_negative] using
        congrArg Prod.snd (hY n (a, 0) (0, v))
    obtain ⟨eigenvalue, heigenvalue⟩ := exists_eigenvalue_from_energy_two D hu h24 f commutes
    have stable (a : FixedCarrier D) (n : ℤ) (v : paritySpace D hu (-1))
        (hv : v ∈ f.eigenspace eigenvalue) :
        ((fixedParitySlice D hu (-1) a)[[n]]) v ∈ f.eigenspace eigenvalue := by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [commutes, hv, map_smul]
    have whole : f.eigenspace eigenvalue = ⊤ :=
      (fixedParitySlice_odd_irreducible D hu (by omega)
        (f.eigenspace eigenvalue) stable).resolve_left heigenvalue
    have scalar (v : paritySpace D hu (-1)) : f v = eigenvalue • v :=
      Module.End.mem_eigenspace_iff.mp (by rw [whole]; exact Submodule.mem_top)
    -- Twisted mode three pairs to the fixed vacuum, so the scalar squares to one.
    obtain ⟨u, v, hvac⟩ := MixedIntertwiner.originalI_three_eq_vacuum D hu hD h24
    have pair_mode (x y : paritySpace D hu (-1)) :
        ((Y D hu hD (0, x))[[3]]) (0, y) = (originalI D hu hD 3 x y, 0) := by
      rw [Y_ncoeff_apply]
      simp only [map_zero, zero_add, add_zero]
      refine Prod.ext rfl ?_
      change mixedMode D hu 3 0 y = 0
      rw [map_zero, LinearMap.zero_apply]
    have hpair := hY 3 (0, u) (0, v)
    rw [pair_mode, hvac, hfixed, on_negative, on_negative, pair_mode] at hpair
    have hfst : fixedVacuum D = originalI D hu hD 3 (f u) (f v) := congrArg Prod.fst hpair
    simp only [scalar u, scalar v, map_smul, LinearMap.smul_apply, smul_smul, hvac] at hfst
    have hsquare : eigenvalue * eigenvalue = 1 :=
      smul_left_injective ℂ (fixedVacuum_ne_zero D) (by simpa only [one_smul] using hfst.symm)
    have action (a : Carrier D hu) : e a = (a.1, eigenvalue • a.2) := calc
      e a = e ((a.1, 0) + (0, a.2)) := by simp
      _ = (a.1, eigenvalue • a.2) := by
        rw [map_add, hfixed, on_negative, scalar]
        simp
    rcases mul_self_eq_one_iff.mp hsquare with h | h
    · exact Or.inl (LinearEquiv.ext fun a => by simpa [h] using action a)
    · exact Or.inr (LinearEquiv.ext fun a => by simpa [h] using action a)
  · rintro (rfl | rfl)
    · exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    · refine ⟨?_, fun _ => rfl, ?_⟩
      · intro a
        simp
      · intro n a b
        simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.neg_apply,
          Y_ncoeff_apply, map_neg, LinearMap.neg_apply, neg_neg, neg_add]

/-- One state in the actual energy-two carrier distinguishes the two automorphisms. -/
theorem exists_energy_two_sign_witness (D : LatticeData) (hu : IsUnit D.G.det)
    (h24 : D.rank = 24) :
    ∃ v : paritySpace D hu (-1), v.val ∈ parityMinusEnergyTwo D hu ∧ v ≠ -v := by
  let : Nontrivial (parityMinusEnergyTwo D hu) := Module.nontrivial_of_finrank_pos
    (by rw [energy_two_finrank D hu h24]; decide)
  obtain ⟨w, hw⟩ := exists_ne (0 : parityMinusEnergyTwo D hu)
  let v : paritySpace D hu (-1) := ⟨w.val, w.property.1⟩
  refine ⟨v, w.property, ?_⟩
  have hv : v ≠ 0 := by
    intro h
    apply hw
    exact Subtype.ext (congrArg (fun x : paritySpace D hu (-1) => x.val) h)
  intro h
  have hsign : (1 : ℂ) = -1 :=
    smul_left_injective ℂ hv (by simpa only [one_smul, neg_one_smul] using h)
  exact (by norm_num : (1 : ℂ) ≠ -1) hsign

#check automorphism_eq_id_or_sign_iff
#print axioms automorphism_eq_id_or_sign_iff
#check exists_energy_two_sign_witness
#print axioms exists_energy_two_sign_witness

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldAutomorphismRigidity
