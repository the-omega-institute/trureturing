import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Arith.Lattices.B6CollinearClassification

/-! # Exact arithmetic readouts for the six-boundary classifications -/

namespace Reg.D5.S3.Arith.Lattices.B6CollinearClassification

open LeanInformationAudit
open _root_.D5.S3.Arith.Lattices.B6CollinearClassification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

namespace Collinearity

private def actual : Realization signature :=
  realize signature (fun _ _ k => k) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 0 < k →
    (B6Collinear k ↔ R.readout () () k = 1 ∨ k = 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (b6_collinear_iff_unconditional 1 (by decide)).mpr (Or.inl rfl)
  have bad : 0 = 1 ∨ 1 = 2 := (h 1 (by decide)).mp h1
  omega

private theorem bridge :
    (type_of% @b6_collinear_iff_unconditional) ↔ arena.Law actual :=
  Iff.rfl

def family : Registration arena (type_of% @b6_collinear_iff_unconditional) where
  actual := actual
  bridge := bridge
  variation := ⟨@b6_collinear_iff_unconditional, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@b6_collinear_iff_unconditional) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Arith.Lattices.B6CollinearClassification "CollinearityInformationUnit"
  realizationName := `Reg.D5.S3.Arith.Lattices.B6CollinearClassification.Collinearity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.B6CollinearClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Collinearity

namespace Feasibility

private def actual : Realization signature :=
  realize signature (fun _ _ k => k % 2) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), 0 < k →
    ((∃ T : Triangle, T.boundaryCount = 6 ∧ T.interiorCount = k) ↔
      R.readout () () k = 0 ∨ k % 3 = 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad : 3 % 2 = 0 ∨ 3 % 3 = 1 :=
    (b6_interior_count_exists_iff_unconditional 3 (by decide)).mp
      ((h 3 (by decide)).mpr (Or.inl rfl))
  omega

private theorem bridge :
    (type_of% @b6_interior_count_exists_iff_unconditional) ↔ arena.Law actual :=
  Iff.rfl

def family : Registration arena (type_of% @b6_interior_count_exists_iff_unconditional) where
  actual := actual
  bridge := bridge
  variation := ⟨@b6_interior_count_exists_iff_unconditional, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@b6_interior_count_exists_iff_unconditional) (Realization signature) Unit Unit where
  unitName := Lean.Name.str
    `D5.S3.Arith.Lattices.B6CollinearClassification "FeasibilityInformationUnit"
  realizationName := `Reg.D5.S3.Arith.Lattices.B6CollinearClassification.Feasibility.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => k % 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Lattices.B6CollinearClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Feasibility

end Reg.D5.S3.Arith.Lattices.B6CollinearClassification
