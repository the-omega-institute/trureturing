import D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for changing the generator of the actual Weyl restriction. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer
open LeanInformationAudit
open MvPolynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer

noncomputable section

universe u

private abbrev Polynomial (ι : Type u) := MvPolynomial (ι ⊕ ι) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Type u) Polynomial
    (fun ι => ℝ → (ι ⊕ ι → ℝ) → Polynomial ι → ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ H => weylAt H) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R :=
    ∀ {ι : Type u} (H : Polynomial ι) (hbar : ℝ) (_ : hbar ≠ 0) (trace : Set (ι ⊕ ι)),
      (∀ v : ι ⊕ ι → ℝ, (∀ i ∈ trace, v i = 0) →
        ∀ A, R.readout () ι H hbar v A = 0) ↔
      (∀ x, eval (tracePart trace x) H = eval x H) ∧
        ∀ x, eval (-x) H = eval x H

private abbrev TestVar := PUnit.{u + 1}

private def oddGenerator : Polynomial TestVar := X (Sum.inl PUnit.unit)

private theorem parity_fails :
    ¬ ∀ x : TestVar ⊕ TestVar → ℝ, eval (-x) oddGenerator = eval x oddGenerator := by
  intro h
  have bad := h (fun _ => 1)
  norm_num [oddGenerator] at bad

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  exact parity_fails ((h oddGenerator 1 one_ne_zero Set.univ).mp (fun _ _ _ => rfl)).2

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨TestVar, 0, oddGenerator, ?_⟩
  intro heq
  have hzero : ∀ (v : TestVar ⊕ TestVar → ℝ),
      (∀ i ∈ (Set.univ : Set (TestVar ⊕ TestVar)), v i = 0) →
      ∀ A, weylAt (0 : Polynomial TestVar) 1 v A = 0 := by
    apply (trace_slice_weyl_stabilizer (0 : Polynomial TestVar) 1 one_ne_zero Set.univ).mpr
    simp
  have heq' : weylAt (0 : Polynomial TestVar) = weylAt oddGenerator := heq
  rw [heq'] at hzero
  exact parity_fails ((trace_slice_weyl_stabilizer oddGenerator 1 one_ne_zero Set.univ).mp hzero).2

def source : Registration arena.{u} (type_of% (@trace_slice_weyl_stabilizer.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_slice_weyl_stabilizer.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@trace_slice_weyl_stabilizer.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``trace_slice_weyl_stabilizer "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => weylAt H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "body", "body", "body", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.NullConeGravity.TraceSliceWeylStabilizer
