import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Hecke.QuaternionHomInertia
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Full-telescope source registration of the quaternion inertia polynomial product. -/

namespace Reg.D5.S3.Zeros.Hecke.QuaternionHomInertia

open _root_.D5.S3.Zeros.Hecke.QuaternionHomInertia
open _root_.D5.S3.Zeros.Hecke.DihedralHomInertia (inertiaFrobenius)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u v

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ k : Type u, Field k)
    (fun p => letI : Field p.1 := p.2; Polynomial p.1)
    (fun p => letI : Field p.1 := p.2; Polynomial p.1 → Prop)

def actual : Realization signature.{u} :=
  realize signature (fun _ _ p q => p = q) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {k : Type u} [field : Field k] {n : ℕ} {G : Type v} [Group G]
    (χ ψ : Multiplicative (ZMod (2 * n)) →* kˣ)
    (π : G →* QuaternionGroup n) (I : Subgroup G) (φ : G)
    (hφ : π φ ∈ Subgroup.normalizer (I.map π : Set (QuaternionGroup n))),
    R.readout () ⟨k, field⟩
      (inertiaFrobenius
        (Representation.linHom (quaternionRepresentation ψ) (quaternionRepresentation χ))
        π I φ hφ).charpoly
      ((inertiaFrobenius (quaternionRepresentation (χ / ψ)) π I φ hφ).charpoly *
        (inertiaFrobenius (quaternionRepresentation (χ * ψ)) π I φ hφ).charpoly)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  exact h (k := ULift.{u} ℚ) (n := 1) (G := ULift.{v} ℚˣ)
    1 1 1 ⊤ 1 (by simp)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℚ, inferInstance⟩,
    (0 : Polynomial (ULift.{u} ℚ)), (1 : Polynomial (ULift.{u} ℚ)), ?_⟩
  intro he
  have hf : (1 : Polynomial (ULift.{u} ℚ)) = 0 := Eq.mp (congrFun he 0) rfl
  exact one_ne_zero hf

def source_registration : Registration arena.{u,v}
    (type_of% (@inertia_hom_charpoly.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@inertia_hom_charpoly.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@inertia_hom_charpoly.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.QuaternionHomInertia.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.QuaternionHomInertia.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source_registration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p q => p = q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Hecke.QuaternionHomInertia
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "fn"]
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
end Reg.D5.S3.Zeros.Hecke.QuaternionHomInertia
