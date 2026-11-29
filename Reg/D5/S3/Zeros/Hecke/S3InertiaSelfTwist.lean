import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Hecke.S3InertiaSelfTwist
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Group.ULift

/-! Full-telescope source registration of the inertia Frobenius polynomial equality. -/

namespace Reg.D5.S3.Zeros.Hecke.S3InertiaSelfTwist

open _root_.D5.S3.Zeros.Hecke.S3InertiaSelfTwist
open _root_.D5.S3.Zeros.Hecke.S3MaskCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Polynomial ℚ) (fun _ => Polynomial ℚ → Prop)

def actual : Realization signature :=
  realize signature (fun _ _ p q => p = q) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} [Group G]
    (π : G →* Equiv.Perm (Fin 3)) (I : Subgroup G)
    (φ : G) (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set (Equiv.Perm (Fin 3)))),
    R.readout () ()
      (inertiaFrobenius standardRepresentation π I φ hφ).charpoly
      (inertiaFrobenius signTwist π I φ hφ).charpoly

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let π : ULift.{u} ℚˣ →* Equiv.Perm (Fin 3) := 1
  exact h π ⊤ 1 (by simp)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (0 : Polynomial ℚ), (1 : Polynomial ℚ), ?_⟩
  intro he
  have hf : (1 : Polynomial ℚ) = 0 := Eq.mp (congrFun he 0) rfl
  exact one_ne_zero hf

def source_registration : Registration arena.{u}
    (type_of% (@inertia_frobenius_charpoly_eq.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inertia_frobenius_charpoly_eq.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@inertia_frobenius_charpoly_eq.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.S3InertiaSelfTwist.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.S3InertiaSelfTwist.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p q => p = q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Hecke.S3InertiaSelfTwist
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.Hecke.S3InertiaSelfTwist
