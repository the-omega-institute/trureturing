/- GID: D5/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AnalyticFoldDimension
   generality: G
   mirror-B: D5/B/S3/Quantum/TensorNetworks/PeriodicMPS/Geometry/AnalyticFoldDimension
   mirror-E: none(waiver:static-algebraic-identifiability)
   anchors: [lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.AnalyticZeroDimension,
     lake/module/D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSAnalyticFold]
   utility: none
   digest: The dimension of coincidences between two analytic branches. -/
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.Geometry.AnalyticZeroDimension
import D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSAnalyticFold

/-! # Dimension bound for coincident observations in an analytic fold -/

set_option autoImplicit false

namespace D5.S3.Quantum.TensorNetworks.PeriodicMPSAnalyticFold.FoldChart

open Set MeasureTheory Module
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {h : E × ℝ → ℝ} {w : E × ℝ} {C : FoldChart h w}

open private forward_mem_target from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSAnalyticFold
open private sheet sheet_analytic sheet_source exists_sheet from
  D5.S3.Quantum.TensorNetworks.PeriodicMPS.PeriodicMPSAnalyticFold

private theorem forward_mem_target_of_distinct {x z : E × ℝ}
    (hx : x ∈ C.source) (hz : z ∈ C.source) (hne : z ≠ x)
    (he : C.forward z = C.forward x) : C.forward x ∈ C.target := by
  apply forward_mem_target C hx
  intro hc
  have hu := congrArg Prod.fst (C.forward_eq_forward_iff.mp he)
  change z.1 = x.1 at hu
  have hlevel : C.level z = C.level x := congrArg Prod.snd he
  have hx₀ := (C.level_eq_zero_iff ⟨hx.1.1, Ioo_subset_Icc_self hx.1.2⟩).mpr hc
  have hzcrit := (C.level_eq_zero_iff ⟨hz.1.1, Ioo_subset_Icc_self hz.1.2⟩).mp
    (hlevel.trans hx₀)
  exact hne (Prod.ext hu (hzcrit.trans ((congrArg C.critical hu).trans hc.symm)))

/-- Both sheets above an ambiguous positive level are images of the zero set of the
residual difference. A differing pair anywhere in the source certifies nontriviality. -/
theorem dimH_image_ambiguous_le [FiniteDimensional ℝ E] {j : E × ℝ → ℝ} {P : E × ℝ → F}
    (hj : AnalyticOnNhd ℝ j C.source) (hP : DifferentiableOn ℝ P C.source)
    (hpair : ∃ x ∈ C.source, ∃ z ∈ C.source, (x.1, h x) = (z.1, h z) ∧ j x ≠ j z) :
    dimH (P '' {x ∈ C.source | ∃ z ∈ C.source, z ≠ x ∧
      (z.1, h z, j z) = (x.1, h x, j x)}) ≤ (finrank ℝ E : ℝ≥0∞) := by
  let := FiniteDimensional.complete ℝ E
  obtain ⟨B⟩ := C.exists_branches
  let D (y : E × ℝ) := j (sheet B false y) - j (sheet B true y)
  have hD : AnalyticOnNhd ℝ D C.target := fun y hy =>
    ((hj _ (sheet_source B false hy)).comp (sheet_analytic B false y hy)).sub
      ((hj _ (sheet_source B true hy)).comp (sheet_analytic B true y hy))
  have hnonzero : ∃ y ∈ C.target, D y ≠ 0 := by
    obtain ⟨x, hx, z, hz, he, hjne⟩ := hpair
    have hf := C.forward_eq_forward_iff.mpr he.symm
    have hy := forward_mem_target_of_distinct hx hz (fun hzx => hjne (congrArg j hzx.symm)) hf
    obtain ⟨i, hi⟩ := exists_sheet B hx hy rfl
    obtain ⟨k, hk⟩ := exists_sheet B hz hy hf
    refine ⟨C.forward x, hy, ?_⟩
    cases i <;> cases k <;> rw [hi, hk] at hjne
    · exact (hjne rfl).elim
    · exact sub_ne_zero.mpr hjne
    · exact sub_ne_zero.mpr hjne.symm
    · exact (hjne rfl).elim
  let Z := {y ∈ C.target | D y = 0}
  have hZ : dimH Z ≤ (finrank ℝ E : ℝ≥0∞) := by
    have ht := AnalyticZeroLocus.dimH_zero_le C.open_target C.connected_target.isPreconnected hD
      hnonzero
    simpa only [Z, finrank_prod, finrank_self, Nat.add_sub_cancel] using ht
  have hcover : (P '' {x ∈ C.source | ∃ z ∈ C.source, z ≠ x ∧
      (z.1, h z, j z) = (x.1, h x, j x)}) ⊆ ⋃ i : Bool, (P ∘ sheet B i) '' Z := by
    rintro _ ⟨x, ⟨hx, z, hz, hzx, he⟩, rfl⟩
    have hf := C.forward_eq_forward_iff.mpr (congrArg (fun a => (a.1, a.2.1)) he)
    have hy := forward_mem_target_of_distinct hx hz hzx hf
    obtain ⟨i, hi⟩ := exists_sheet B hx hy rfl
    obtain ⟨k, hk⟩ := exists_sheet B hz hy hf
    have hne : i ≠ k := fun hik => hzx (hk.trans (hik ▸ hi.symm))
    have hjEq := congrArg (fun a => a.2.2) he
    change j z = j x at hjEq
    have hzD : D (C.forward x) = 0 := by
      cases i <;> cases k
      · exact (hne rfl).elim
      · exact sub_eq_zero.mpr ((congrArg j hi.symm).trans (hjEq.symm.trans (congrArg j hk)))
      · exact sub_eq_zero.mpr ((congrArg j hk.symm).trans (hjEq.trans (congrArg j hi)))
      · exact (hne rfl).elim
    exact mem_iUnion.mpr ⟨i, C.forward x, ⟨hy, hzD⟩, congrArg P hi.symm⟩
  apply (dimH_mono hcover).trans
  rw [dimH_iUnion]
  refine iSup_le fun i => ?_
  have hsheet : DifferentiableOn ℝ (P ∘ sheet B i) Z :=
    hP.comp ((sheet_analytic B i).differentiableOn.mono fun _ hy => hy.1)
      (fun _ hy => sheet_source B i hy.1)
  exact hsheet.dimH_image_le.trans hZ

end D5.S3.Quantum.TensorNetworks.PeriodicMPSAnalyticFold.FoldChart

#print axioms D5.S3.Quantum.TensorNetworks.PeriodicMPSAnalyticFold.FoldChart.dimH_image_ambiguous_le
