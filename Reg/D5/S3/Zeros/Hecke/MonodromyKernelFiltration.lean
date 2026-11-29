import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Hecke.MonodromyKernelFiltration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Module.PUnit

/-! Full-telescope source registration for the graded monodromy recursion. -/

namespace Reg.D5.S3.Zeros.Hecke.MonodromyKernelFiltration

open _root_.D5.S3.Zeros.Hecke.MonodromyKernelFiltration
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
  Law R := ∀ {k : Type u} {V : Type v} [field : Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V]
    (N B : Module.End k V) (c : kˣ) (h : N * B = (c : k) • (B * N)) (r : ℕ),
    Function.Injective (lowering N r) ∧
    (gradedFrobenius N B c h r).comp (lowering N r) =
      (lowering N r).comp ((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)) ∧
    R.readout () ⟨k, field⟩ (gradedFrobenius N B c h r).charpoly
      (((↑c⁻¹ : k) • gradedFrobenius N B c h (r + 1)).charpoly *
        (primitiveFrobenius N B c h r).charpoly)

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  exact (h (k := ULift.{u} ℚ) (V := PUnit.{v+1}) 0 0 1 (by simp) 0).2.2

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℚ, inferInstance⟩,
    (0 : Polynomial (ULift.{u} ℚ)), (1 : Polynomial (ULift.{u} ℚ)), ?_⟩
  intro he
  have hf : (1 : Polynomial (ULift.{u} ℚ)) = 0 := Eq.mp (congrFun he 0) rfl
  exact one_ne_zero hf

def source_registration : Registration arena.{u,v}
    (type_of% (@graded_charpoly_recursion.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@graded_charpoly_recursion.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@graded_charpoly_recursion.{u,v}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.MonodromyKernelFiltration.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.MonodromyKernelFiltration.source_registration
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
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms registration

end
end Reg.D5.S3.Zeros.Hecke.MonodromyKernelFiltration
