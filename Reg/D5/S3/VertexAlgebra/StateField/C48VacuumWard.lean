import D5.S3.VertexAlgebra.StateField.C48VacuumWard
import Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
import Reg.Support.UniverseSingleReadout

/-! Source-bound readouts for the operator Ward identity. -/

namespace Reg.D5.S3.VertexAlgebra.StateField.C48VacuumWard

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open _root_.D5.S3.VertexAlgebra.StateField.BorcherdsPermutations (modesOfStateField)
open _root_.D5.S3.VertexAlgebra.StateField.C48VacuumWard
open _root_.Reg.D5.S3.VertexAlgebra.StateField.GradeThreeTraceReduction
  (zeroVertexAlgebra)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false
noncomputable section
universe u

private abbrev iterateSignature := signature (Type u) id (fun V => V → Prop)

private def iterateReadout : Realization iterateSignature.{u} :=
  realize _ (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejectedIterate : Realization iterateSignature.{u} :=
  realize _ (fun _ _ x y => x ≠ y) (fun e => nomatch e)

private abbrev iterateArena : Arena where
  signature := iterateSignature.{u}
  Law R := ∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
    {F : StateFieldVertexAlgebra V} {ω a b : V} {h : ℤ}
    (_comm : ∀ r > (0 : ℤ), ∀ j,
      modesOfStateField F.stateField (r + 1) ω (modesOfStateField F.stateField j a b) -
        modesOfStateField F.stateField j a (modesOfStateField F.stateField (r + 1) ω b) =
      (((r + 1) * (h - 1) - j : ℤ) : ℂ) • modesOfStateField F.stateField (r + j) a b)
    (_primary : ∀ r > (0 : ℤ), modesOfStateField F.stateField (r + 1) ω b = 0)
    (rs : List ℤ) (_hrs : ∀ r ∈ rs, 0 < r) (j : ℤ),
    R.readout () V (positiveWord F ω rs (modesOfStateField F.stateField j a b))
      ((wardFactor h j rs : ℂ) • modesOfStateField F.stateField (rs.sum + j) a b)

private theorem rejectedIterateLaw : ¬ iterateArena.{u}.Law rejectedIterate := by
  intro law
  refine law (F := zeroVertexAlgebra) (ω := 0) (a := 0) (b := 0) (h := 0)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    [] (by simp) 0 ?_
  exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (ULift.{u} (Fin 0) → ℂ))) _ _

def iterateSource : Registration iterateArena.{u}
    (type_of% @positiveWord_on_primary_iterate.{u}) where
  actual := iterateReadout
  bridge := Iff.rfl
  variation := ⟨@positiveWord_on_primary_iterate, rejectedIterate, rejectedIterateLaw⟩
  sensitivity := sensitivity _ _ _ rejectedIterateLaw
  dependence := by
    intro role
    refine ⟨ULift.{u} ℂ, ⟨0⟩, ⟨1⟩, ?_⟩
    intro h
    have he : (ULift.up (1 : ℂ) : ULift.{u} ℂ) = ULift.up 0 :=
      Eq.mp (congrFun h (ULift.up 0)) rfl
    exact one_ne_zero (congrArg ULift.down he)

def iterateRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@positiveWord_on_primary_iterate.{u}) (Realization iterateSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.VertexAlgebra.StateField.C48VacuumWard.positiveWord_on_primary_iterate.__information_unit
  realizationName := `Reg.D5.S3.VertexAlgebra.StateField.C48VacuumWard.iterateSource
  realizationSource := none
  arena := .source ⟨iterateArena⟩
  objectArena := .source ⟨iterateArena⟩
  catalog := Lean.Name.anonymous
  generated := false
  localNames := false
  realization := .source iterateArena ⟨iterateSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize iterateSignature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.StateField.C48VacuumWard
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.VertexAlgebra.StateField.C48VacuumWard
