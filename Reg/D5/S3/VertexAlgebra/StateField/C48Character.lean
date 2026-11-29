import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.VertexAlgebra.StateField.C48Character

/-! Expansion readouts for the character formula and its analytic consequence. -/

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

namespace Analytic

open _root_.D5.S3.VertexAlgebra.StateField.C48SerreSolution (mlde)
open Derivative

private abbrev analyticArena : Arena where
  signature := signature
  Law R := ∀ (d : ℕ → ℕ), d 0 = 1 → d 1 = 0 → d 2 = 1 →
    ∀ (f : ModularForm 𝒮ℒ 24),
    R.readout () () (qExpansion 1 f)
      ((qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
        PowerSeries.mk (fun n => (d n : ℂ))) →
    ∀ (F : ℍ → ℂ), (∀ z, ModularForm.discriminant z ^ 2 * F z = f z) →
    mlde 0 F = 0

private theorem constant_not_solution : mlde 0 1 ≠ 0 := by
  have dOne : serreDerivative 0 (1 : ℍ → ℂ) = 0 := by
    funext z
    change serreDerivative 0 (fun _ => 1) z = 0
    simp
  have dZero (k : ℂ) : serreDerivative k (0 : ℍ → ℂ) = 0 := by
    funext z
    change serreDerivative k (fun _ => 0) z = 0
    simp
  intro h
  apply (EisensteinSeries.E_ne_zero (k := 4) (by decide) (by decide) : E₄ ≠ 0)
  ext z
  have hz := congrFun h z
  simp only [mlde, dOne, dZero, Pi.zero_apply, Pi.one_apply, mul_zero,
    zero_sub, sub_zero, zero_add, mul_one, neg_eq_zero] at hz
  by_contra hne
  exact pow_ne_zero 2 hne ((mul_eq_zero.mp hz).resolve_left (by norm_num))

private theorem rejected_analytic_law : ¬ analyticArena.Law rejected := by
  intro h
  let d : ℕ → ℕ := fun
    | 0 => 1
    | 2 => 1
    | _ => 0
  let delta := (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  let f : ModularForm 𝒮ℒ 24 := ModularForm.mcast (by decide) (delta.pow 2)
  exact constant_not_solution (h d rfl rfl rfl f True.intro 1 (fun z => by
    change ModularForm.discriminant z ^ 2 * 1 = ModularForm.discriminant z ^ 2
    exact mul_one _))

def analyticFamily : Registration analyticArena (type_of% @analytic_character_solves_mlde) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@analytic_character_solves_mlde, rejected, rejected_analytic_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_analytic_law
  dependence := family.dependence

def analyticAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@analytic_character_solves_mlde) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48Character.analytic_character_solves_mlde.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48Character.Analytic.analyticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨analyticArena⟩
  objectArena := .source ⟨analyticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source analyticArena ⟨analyticFamily⟩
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

end Analytic

end

end Reg.D5.S3.VertexAlgebra.StateField.C48Character
