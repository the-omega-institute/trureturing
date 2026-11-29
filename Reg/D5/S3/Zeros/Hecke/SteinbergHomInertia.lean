import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Hecke.SteinbergHomInertia
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Group.PUnit

/-! Full-telescope source binding for the actual Steinberg Hom trace. -/

namespace Reg.D5.S3.Zeros.Hecke.SteinbergHomInertia

open _root_.D5.S3.Zeros.Hecke.SteinbergHomInertia
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u v w z

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ k : Type u, Field k)
    (fun p => p.1) (fun p => p.1 → Prop)

def actual : Realization signature.{u} :=
  realize signature (fun _ _ p q => p = q) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {k : Type u} {J : Type v} {U : Type w} {V : Type z}
    [field : Field k] [Monoid J] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k J U) (σ : Representation k J V)
    (θ : J ≃* J) (A : U ≃ₗ[k] U) (B : Module.End k V)
    (hA : ∀ g x, A (ρ g x) = ρ (θ g) (A x))
    (hB : ∀ g y, B (σ g y) = σ (θ g) (B y))
    [FiniteDimensional k U] [FiniteDimensional k V] (c : kˣ) (n : ℕ),
    R.readout () ⟨k,field⟩
      (LinearMap.trace k (homKernel ρ σ) ((homFrobenius ρ σ θ A B hA hB c)^n))
      ((1 + ((c⁻¹ : kˣ) : k)^n) * LinearMap.trace k (Representation.IntertwiningMap ρ σ)
        ((inertiaFrobenius ρ σ θ A B hA hB)^n))

private theorem rejected_law : ¬ arena.{u,v,w,z}.Law rejected := by
  intro h
  let ρ := Representation.trivial (ULift.{u} ℚ) PUnit.{v+1} PUnit.{w+1}
  let σ := Representation.trivial (ULift.{u} ℚ) PUnit.{v+1} PUnit.{z+1}
  exact h ρ σ (MulEquiv.refl _) (LinearEquiv.refl _ _) 0 (by simp [ρ]) (by simp) 1 0

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℚ, inferInstance⟩, 0, 1, ?_⟩
  intro he
  have hf : (1 : ULift.{u} ℚ) = 0 := Eq.mp (congrFun he 0) rfl
  exact one_ne_zero hf

def source_registration : Registration arena.{u,v,w,z}
    (type_of% (@steinberg_hom_trace.{u,v,w,z})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@steinberg_hom_trace.{u,v,w,z}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@steinberg_hom_trace.{u,v,w,z}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.SteinbergHomInertia.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.SteinbergHomInertia.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w,z}⟩
  objectArena := .source ⟨arena.{u,v,w,z}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v,w,z} ⟨source_registration.{u,v,w,z}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p q => p = q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.Hecke.SteinbergHomInertia
