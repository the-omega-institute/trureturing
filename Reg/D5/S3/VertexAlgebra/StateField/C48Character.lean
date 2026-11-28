import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.VertexAlgebra.StateField.C48Character

set_option autoImplicit false

namespace Reg.D5.S3.VertexAlgebra.StateField.C48Character

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.StateField.C48Character
open _root_.D5.S3.Arith.ModularForms
open UpperHalfPlane ModularForm EisensteinSeries PowerSeries
open scoped BigOperators MatrixGroups

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => PowerSeries ℂ) (fun _ => PowerSeries ℂ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ → ℕ)
    (hd0 : d 0 = 1) (hd1 : d 1 = 0) (hd2 : d 2 = 1) (f : ModularForm 𝒮ℒ 24)
    (character : R.readout () () (qExpansion 1 f)
      ((qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
        PowerSeries.mk (fun n => (d n : ℂ)))),
    (let delta := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
     f = ModularForm.mcast (by decide) (E₄.pow 6) -
       (1488 : ℂ) • ModularForm.mcast (by decide) ((E₄.pow 3).mul delta) +
       (159769 : ℂ) • ModularForm.mcast (by decide) (delta.pow 2)) ∧
      d 3 = 42987520 ∧ d 4 = 40491909396 ∧ d 5 = 8504046600192

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let d : ℕ → ℕ := fun
    | 0 => 1
    | 2 => 1
    | _ => 0
  have h3 : (0 : ℕ) = 42987520 := (h d rfl rfl rfl 0 True.intro).2.1
  exact (by decide : (0 : ℕ) ≠ 42987520) h3

def family : Registration arena (type_of% @character_formula_and_dimensions) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@character_formula_and_dimensions, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := by
    intro role
    refine ⟨(), 0, 1, ?_⟩
    intro h
    exact (one_ne_zero : (1 : PowerSeries ℂ) ≠ 0) (Eq.mp (congrFun h 0) rfl)

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@character_formula_and_dimensions) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48Character.character_formula_and_dimensions.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48Character.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48Character
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48Character
