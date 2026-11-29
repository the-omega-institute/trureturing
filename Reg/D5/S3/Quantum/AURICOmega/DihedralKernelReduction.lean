import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.DihedralKernelReduction

/-! Source-bound first sample of the integer and finite-period transfers. -/

namespace Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction

open _root_.D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
open _root_.D5.S3.Quantum.AURICOmega.DihedralKernelReduction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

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

universe u

private theorem constant_attainable :
    ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
      IsKernel K ∧ overlap K g = 1 ∧ discrepancy K g h = 0 := by
  let G := ULift.{u} Unit
  refine ⟨G, inferInstance, constantKernel G, 1, 1, constant_isKernel G, rfl, ?_⟩
  norm_num [discrepancy, constantKernel]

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
  Law R := ∀ t J : ℝ,
    (∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
      IsKernel K ∧ overlap K g = t ∧ discrepancy K g h = J) ↔ ∃ F : Cyclic 0 → ℝ, IsProfile F ∧
      R.readout () () F = t ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod 0)) = J

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_F, _, hRead, _⟩ := (h 1 0).mp constant_attainable.{u}
  change (2 : ℝ) = 1 at hRead
  norm_num [overlap, discrepancy, constantKernel] at hRead

def family : Registration arena.{u} (type_of% @attainable_iff_profile.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_profile.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), fun _ => 1, fun _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_profile.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.IntegerProfile.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.IntegerProfile.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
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

namespace PeriodTransfer

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Cyclic (2*n) → ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ F => F (Multiplicative.ofAdd 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [Group G] {K : G → G → ℝ}
    (_ : IsKernel K) (g h : G) (n : ℕ) (_ : g ^ n = 1),
    ∃ F : Cyclic (2*n) → ℝ, R.readout () n F = overlap K g ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod (2*n))) = discrepancy K g h ∧
      IsProfile F ∧
      (RationalEntries K → ∀ k, ∃ q : ℚ, F k = (q : ℝ)) ∧
      (let L := kernelOf (dihedralReading F)
       IsKernel L ∧ (RationalEntries K → RationalEntries L) ∧
       overlap L (.r 1) = overlap K g ∧ contrast L (.r 1) (.sr 0) = 0 ∧
       discrepancy L (.r 1) (.sr 0) = discrepancy K g h)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let G := ULift.{u} Unit
  obtain ⟨_, hbad, _⟩ := h (constant_isKernel G) 1 1 2 (one_pow 2)
  change (2 : ℝ) = 1 at hbad
  norm_num at hbad

def family : Registration arena.{u} (type_of% @dihedral_profile_transfer.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@dihedral_profile_transfer.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨2, fun _ => 1, fun _ => 0, ?_⟩
    norm_num [actual, realize, discrepancy, constantKernel]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dihedral_profile_transfer.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.PeriodTransfer.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction.PeriodTransfer.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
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
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PeriodTransfer

end
end Reg.D5.S3.Quantum.AURICOmega.DihedralKernelReduction
