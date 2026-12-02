import LeanInformationAuditInterface.Contract.Registration
import D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift

/-! Removing the degree certificate allows a representative whose degree
exceeds the cutoff even when its jet data have a degree-zero solution. -/

namespace Reg.D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation

open LeanInformationAudit Polynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.VertexAlgebra.GenusFive (exists_degree_le_with_twoJet_iff)

set_option autoImplicit false

universe u

private abbrev Degrees := WithBot ℕ

private abbrev degreeSignature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Degrees)
    (fun _ => Degrees → Prop)

private def degreeComparison : Realization degreeSignature :=
  realize _ (fun _ _ degree limit => degree < limit) (fun e => nomatch e)

private def withoutDegreeBound : Realization degreeSignature :=
  realize _ (fun _ _ _ _ => True) (fun e => nomatch e)

private def degreeLaw (readout : Realization degreeSignature) : Prop :=
  ∀ {K : Type u} [CommRing K] {D R A₀ A₁ A₂ : K[X]}
    (_hD : D.Monic) (_hcop : IsCoprime D D.derivative)
    (_hR : readout.readout () () R.degree (D ^ 3).degree)
    (_hR₀ : R %ₘ D = A₀) (_hR₁ : R.derivative %ₘ D = A₁)
    (_hR₂ : hasseDeriv 2 R %ₘ D = A₂) (b : ℕ),
    (∃ P : K[X], P.degree ≤ (b : WithBot ℕ) ∧
      P %ₘ D = A₀ ∧ P.derivative %ₘ D = A₁ ∧ hasseDeriv 2 P %ₘ D = A₂) ↔
    R.degree ≤ (b : WithBot ℕ)

private abbrev degreeArena : Arena := ⟨degreeSignature, degreeLaw.{u}⟩

private theorem degreeRejected : ¬ degreeArena.{u}.Law withoutDegreeBound := by
  intro h
  have test := h (K := ULift.{u} ℤ) (D := 1) (R := X) (A₀ := 0) (A₁ := 0) (A₂ := 0)
    monic_one isCoprime_one_left True.intro
    (modByMonic_one _) (modByMonic_one _) (modByMonic_one _) 0
  have bad := test.mp ⟨0, by simp [modByMonic_one]⟩
  exact (by decide : ¬ (1 : Degrees) ≤ (↑(0 : ℕ) : Degrees))
    (by simpa only [degree_X] using bad)

private theorem degreeDependence : ObservationalDependence _ degreeComparison := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have hlt : (0 : Degrees) < 1 := by decide
  exact (lt_irrefl (1 : Degrees)) (Eq.mp (congrFun h 1) hlt)

private abbrev degreeStatement : Prop := type_of% @exists_degree_le_with_twoJet_iff.{u}

private def degreeFamily : Registration degreeArena.{u} degreeStatement.{u} where
  actual := degreeComparison
  bridge := Iff.rfl
  variation := ⟨@exists_degree_le_with_twoJet_iff, withoutDegreeBound, degreeRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ degreeRejected
  dependence := degreeDependence

def degreeAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_degree_le_with_twoJet_iff.{u}) (Realization degreeSignature) Unit Unit where
  unitName := `Reg.D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation.degreeUnit
  realizationName := ``degreeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreeArena ⟨degreeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize _ (fun _ _ degree limit => degree < limit) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation
