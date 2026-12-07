import D5.S3.Geometry.Lorentz.CompactWardDensity
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.NormNum
import Reg.Support.DependentFamily

open scoped BigOperators
open MvPolynomial

noncomputable section

namespace Reg.D5.S3.Geometry.Lorentz.CompactWardDensity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.CompactWardDensity

universe uI uR

abbrev signature : Signature where
  Params := Σ _ : Type uI, Σ R : Type uR, CommRing R
  State p := @MvPolynomial p.1 p.2.1 p.2.2.toCommSemiring
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{uI, uR} :=
  realize signature (fun _ p rho => by
    letI := p.2.2
    exact eval (fun _ => 1) rho) (fun a => nomatch a)

def unitMass : Realization signature.{uI, uR} :=
  realize signature (fun _ p _ => by
    letI := p.2.2
    exact 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature.{uI, uR}
  Law q :=
    ∀ {ι : Type uI} {R : Type uR} [Fintype ι] [CommRing R] [IsDomain R]
      (k half : R), k ≠ 0 → half + half = 1 →
      ∀ rho : MvPolynomial ι R,
        (q.readout () ⟨ι, R, inferInstance⟩ rho = 0 ∧
          ∀ i, eval (fun _ => 1) (pderiv i rho) = 0) ↔
        ∃ J : ι → MvPolynomial ι R, ∃ S : ι → ι → MvPolynomial ι R,
          (∀ i j, S i j = S j i) ∧
            C k * rho + ∑ i, (X i - 1) * J i = 0 ∧
            ∀ j, C k * J j + ∑ i, (X i - 1) * S i j = 0

private theorem unitMass_fails : ¬ arena.{uI, uR}.Law unitMass := by
  intro enforce
  let half : ULift.{uR} ℚ := ⟨1 / 2⟩
  have hhalf : half + half = 1 := by
    apply ULift.down_injective
    change (1 / 2 : ℚ) + 1 / 2 = 1
    norm_num
  have claim := enforce (ι := ULift.{uI} Unit) (R := ULift.{uR} ℚ) 1 half one_ne_zero hhalf 0
  have h := (claim.mpr
    ⟨fun _ => 0, fun _ _ => 0, by simp, by simp, by simp⟩).1
  exact one_ne_zero (show (1 : ULift.{uR} ℚ) = 0 from h)

private theorem dependence : ObservationalDependence signature.{uI, uR} actual := by
  intro role
  let p : signature.{uI, uR}.Params := ⟨ULift.{uI} Unit, ULift.{uR} ℚ, inferInstance⟩
  refine ⟨p, (0 : MvPolynomial (ULift.{uI} Unit) (ULift.{uR} ℚ)),
    (1 : MvPolynomial (ULift.{uI} Unit) (ULift.{uR} ℚ)), ?_⟩
  simp [actual, realize, p]

def family : Registration arena.{uI, uR} (type_of% (@ward_completion_iff.{uI, uR})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ward_completion_iff.{uI, uR}, unitMass, unitMass_fails⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨unitMass, fun other h => (h (Subsingleton.elim other role)).elim, rfl,
        unitMass_fails⟩
    · intro anchor
      exact nomatch anchor
  dependence := dependence

def massRegistration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,uR,0,0}
      (@ward_completion_iff.{uI, uR}) (Realization signature.{uI, uR}) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.CompactWardDensity.ward_completion_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.CompactWardDensity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{uI, uR}⟩
  objectArena := .source ⟨arena.{uI, uR}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{uI, uR} ⟨family.{uI, uR}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p rho => by
    letI := p.2.2
    exact eval (fun _ => 1) rho) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.CompactWardDensity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Lorentz.CompactWardDensity
