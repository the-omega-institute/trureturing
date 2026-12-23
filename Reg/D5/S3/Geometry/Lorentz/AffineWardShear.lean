import D5.S3.Geometry.Lorentz.AffineWardShear
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.AffineWardShear

open _root_.D5.S3.Geometry.Lorentz.AffineWardShear (affine_ward shearedDerivative stressSymbol)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev signature : Signature where
  Params := Type u
  State R := Fin 3 → R
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ R := Fin 3 → R
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ slope => slope) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ slope _ => slope 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law obs :=
    ∀ {R : Type u} [CommRing R] (slope : Fin 3 → R),
      (∀ (d : Fin 3 → R) (dt : R),
        let ds := shearedDerivative slope d dt
        (∀ i j, stressSymbol ds i j = stressSymbol ds j i) ∧
        (∑ i, stressSymbol ds i i) = 0 ∧
        ∀ j, (∑ i, ds i * stressSymbol ds i j) = 0) ∧
      ((∀ (d : Fin 3 → R) (dt : R) (j : Fin 3),
        (∑ i, shearedDerivative slope d dt i * stressSymbol d i j) = 0) ↔
        obs.readout () R slope = 0)

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro enforce
  let slope : Fin 3 → ULift.{u} ℚ := ![0, 1, 0]
  have zeroRead : erased.readout () (ULift.{u} ℚ) slope = 0 := by
    funext i
    change slope 0 = (0 : ULift.{u} ℚ)
    simp [slope]
  have sampled := (enforce slope).2.mpr zeroRead
  have impossible := (affine_ward slope).2.mp sampled
  have atSecond := congrFun impossible (1 : Fin 3)
  simp [slope] at atSecond

def family : Registration arena.{u} (type_of% (@affine_ward.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@affine_ward.{u}, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨erased, fun other h => (h (Subsingleton.elim other role)).elim, rfl, erased_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    refine ⟨ULift.{u} ℚ, 0, ![1, 0, 0], ?_⟩
    intro equal
    have atZero := congrFun equal (0 : Fin 3)
    change (0 : ULift.{u} ℚ) = 1 at atZero
    exact zero_ne_one atZero

def slopeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@affine_ward.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.AffineWardShear.affine_ward.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.AffineWardShear.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ slope => slope) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.AffineWardShear
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.AffineWardShear
