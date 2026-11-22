/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechExtensionCofiniteness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The literal assembled Leech extension has a finite-dimensional C2 quotient. -/


import D5.S3.VertexAlgebra.Ising.ActualLeechJointIsingGeneration
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2

/-! The finite joint cyclic images span the actual odd relative C₂ quotient. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechExtensionCofiniteness

open ActualLeechExtensionC2
open ActualLeechIsingFrame (AxisIndex)
open ActualLeechJointIsingGeneration (oddAxisMode exists_finite_jointHighestWeight_generators)
open ActualLeechJointIsingC2 (LeechOdd Exponents oddMode oddClass negativeWord representative
  joint_cyclic_image_span)
open IsingGradedSplitting (negativeModeSpan negativeModeSpan_le)

private theorem oddAxisMode_eq_oddMode (p : AxisIndex) (n : ℤ) :
    oddAxisMode p n = oddMode p n := by
  apply LinearMap.ext
  intro v
  exact congrArg Prod.snd ((ActualLeechJointIsingGeneration.axisMode_on_odd p n v).symm.trans
    (ActualLeechJointIsingC2.axisMode_on_odd p n v))

private theorem word_span_eq_top (s : Finset LeechOdd)
    (hspan : negativeModeSpan oddAxisMode (s : Set LeechOdd) = ⊤) :
    Submodule.span ℂ {x | ∃ v ∈ s, ∃ w, negativeWord v w = x} = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply negativeModeSpan_le
  · intro v hv
    exact Submodule.subset_span ⟨v, hv, [], rfl⟩
  · intro p n hn x hx
    have hindex : -(((-n - 1).toNat : ℕ) : ℤ) - 1 = n := by omega
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨v, hv, w, rfl⟩
      apply Submodule.subset_span
      refine ⟨v, hv, (p, (-n - 1).toNat) :: w, ?_⟩
      simp only [negativeWord, List.map_cons, List.prod_cons, Module.End.mul_apply, hindex,
        oddAxisMode_eq_oddMode]
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx

/-- The actual relative C₂ quotient of the negative twisted Leech sector is finite dimensional. -/
theorem leech_relative_odd_c2_cofinite : FiniteDimensional ℂ LeechRelativeOddQuotient := by
  classical
  obtain ⟨s, highest, hspan⟩ := exists_finite_jointHighestWeight_generators
  obtain ⟨exponents, mem_exponents⟩ : ∃ t : Finset Exponents, ∀ e, e ∈ t := by
    let exponentFintype : Fintype Exponents := inferInstance
    exact ⟨@Finset.univ Exponents exponentFintype, @Finset.mem_univ Exponents exponentFintype⟩
  let representatives : Finset LeechRelativeOddQuotient :=
    (s.product exponents).image fun ve => representative ve.1 ve.2
  apply Module.Finite.of_fg_top
  refine ⟨representatives, top_unique ?_⟩
  calc
    ⊤ = (Submodule.span ℂ {x | ∃ v ∈ s, ∃ w, negativeWord v w = x}).map oddClass := by
      rw [word_span_eq_top s hspan, Submodule.map_top]
      exact (LinearMap.range_eq_top_of_surjective oddClass (Submodule.mkQ_surjective _)).symm
    _ ≤ Submodule.span ℂ (representatives : Set LeechRelativeOddQuotient) := by
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, w, rfl⟩
      change oddClass (negativeWord v w) ∈
        Submodule.span ℂ (representatives : Set LeechRelativeOddQuotient)
      obtain ⟨_, h, _, _, _, hhighest, hlabel⟩ := highest v hv
      have hcyclic := joint_cyclic_image_span v h hlabel
        (fun p => by simpa only [oddAxisMode_eq_oddMode] using (hhighest.2 p).1)
        (fun p n hn => by simpa only [oddAxisMode_eq_oddMode] using (hhighest.2 p).2 n hn)
      have hword : oddClass (negativeWord v w) ∈
          (Submodule.span ℂ (Set.range (negativeWord v))).map oddClass :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨w, rfl⟩)
      rw [hcyclic] at hword
      refine (Submodule.span_le.mpr ?_) hword
      rintro _ ⟨e, rfl⟩
      have hpair : (v, e) ∈ s.product exponents :=
        Finset.mk_mem_product (s := s) (t := exponents) hv (mem_exponents e)
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨(v, e), hpair, rfl⟩

/-- The C₂ quotient of the actual assembled Leech orbifold is finite dimensional. -/
theorem leech_extension_c2_cofinite : FiniteDimensional ℂ LeechExtensionQuotient :=
  leech_extension_c2_cofinite_of_relative_odd_finite leech_relative_odd_c2_cofinite

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechExtensionCofiniteness
