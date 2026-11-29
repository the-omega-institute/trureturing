import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.DihedralKernelReduction

/-! Source-bound readouts for the cyclic-profile and dihedral kernel reductions. -/

namespace Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction

open _root_.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
open _root_.D5.S3.Quantum.AURICOmega.DihedralKernelReduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open DihedralGroup (r sr)

set_option autoImplicit false

universe u

noncomputable section

private def constantKernel (G : Type*) : G → G → ℝ := fun _ _ => 1

private theorem constant_isKernel (G : Type*) [Group G] : IsKernel (constantKernel G) where
  normalized := by simp [constantKernel]
  nonneg := by simp [constantKernel]
  symmetric := by simp [constantKernel]
  left := by simp [constantKernel]
  right := by simp [constantKernel]
  psd := by
    intro n x c
    simp only [constantKernel, mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_self_nonneg _

private theorem constant_attainable : Attainable 1 0 := by
  refine ⟨Unit, inferInstance, constantKernel Unit, 1, 1, constant_isKernel Unit, rfl, ?_⟩
  norm_num [discrepancy, constantKernel]

namespace FiniteProfile

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Cyclic (2 * n) → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [Group G] {K : G → G → ℝ} (_hk : IsKernel K)
    (g h : G) (n : ℕ) (_hn : g ^ n = 1),
    ∃ F : Cyclic (2 * n) → ℝ, IsProfile F ∧
      (RationalEntries K → ∀ a, ∃ q : ℚ, F a = (q : ℝ)) ∧
      R.readout () n F = overlap K g ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod (2 * n))) = discrepancy K g h

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_F, _, _, hRead, _⟩ := h (constant_isKernel (ULift.{u} Unit)) 1 1 0 (pow_zero _)
  change (2 : ℝ) = overlap (constantKernel _) (1 : ULift.{u} Unit) at hRead
  norm_num [overlap, discrepancy, constantKernel] at hRead

def family : Registration arena.{u} (type_of% @finite_profile_reduction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_profile_reduction.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨0, fun _ => 1, fun _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_profile_reduction.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.FiniteProfile.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.FiniteProfile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.DihedralKernelReduction
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteProfile

namespace FiniteDihedral

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => DihedralGroup (2 * n) → DihedralGroup (2 * n) → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ L => discrepancy L (r 1) (sr 0)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [Group G] {K : G → G → ℝ} (_hk : IsKernel K)
    (g h : G) (n : ℕ) (_hn : g ^ n = 1),
    ∃ L : DihedralGroup (2 * n) → DihedralGroup (2 * n) → ℝ, IsKernel L ∧
      (RationalEntries K → RationalEntries L) ∧
      overlap L (r 1) = overlap K g ∧ contrast L (r 1) (sr 0) = 0 ∧
      R.readout () n L = discrepancy K g h

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_L, _, _, _, _, hRead⟩ := h (constant_isKernel (ULift.{u} Unit)) 1 1 0 (pow_zero _)
  change (2 : ℝ) = discrepancy (constantKernel _) (1 : ULift.{u} Unit) 1 at hRead
  norm_num [overlap, discrepancy, constantKernel] at hRead

def family : Registration arena.{u} (type_of% @finite_reduction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_reduction.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨0, constantKernel _, fun _ _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_reduction.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.FiniteDihedral.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.FiniteDihedral.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ L => discrepancy L (r 1) (sr 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.DihedralKernelReduction
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteDihedral

namespace InfiniteDihedral

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => DihedralGroup 0 → DihedralGroup 0 → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ L => discrepancy L (r 1) (sr 0)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t J : ℝ, Attainable t J ↔ ∃ L : DihedralGroup 0 → DihedralGroup 0 → ℝ, IsKernel L ∧
      overlap L (r 1) = t ∧ contrast L (r 1) (sr 0) = 0 ∧
      R.readout () () L = J

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_L, _, _, _, hRead⟩ := (h 1 0).mp constant_attainable
  change (2 : ℝ) = 0 at hRead
  norm_num [overlap, discrepancy, constantKernel] at hRead

def family : Registration arena (type_of% @attainable_iff_dihedral) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_dihedral, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), constantKernel _, fun _ _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_dihedral) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.InfiniteDihedral.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.InfiniteDihedral.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ L => discrepancy L (r 1) (sr 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.DihedralKernelReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end InfiniteDihedral

namespace IntegerProfile

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Cyclic 0 → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ t J : ℝ, Attainable t J ↔ ∃ F : Cyclic 0 → ℝ, IsProfile F ∧
      R.readout () () F = t ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod 0)) = J

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_F, _, hRead, _⟩ := (h 1 0).mp constant_attainable
  change (2 : ℝ) = 1 at hRead
  norm_num [overlap, discrepancy, constantKernel] at hRead

def family : Registration arena (type_of% @attainable_iff_profile) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_profile, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), fun _ => 1, fun _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_profile) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.IntegerProfile.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.IntegerProfile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.DihedralKernelReduction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegerProfile

end
end Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction
