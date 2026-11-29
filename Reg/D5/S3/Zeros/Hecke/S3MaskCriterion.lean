import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.Hecke.S3MaskCriterion
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Group.ULift

/-! Dependent realizations of the two S3 all-power kernel equivalences. -/

namespace Reg.D5.S3.Zeros.Hecke.S3MaskCriterion
open _root_.D5.S3.Zeros.Hecke.S3MaskCriterion
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Equiv.Perm (Fin 3)) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ σ => standardCharacter σ)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Preserve the complete original telescope and both sides of the equivalence. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} {A : Type v} [Group G] [Monoid A]
      (π : G →* Equiv.Perm (Fin 3)) (u : G →* A) (η : G →* ℚˣ),
    (∀ (g : G) (m : ℕ), u g ^ m = 1 →
      (1 - (η g : ℚ) ^ m) * R.readout () () (π g ^ m) = 0) ↔
    u.ker ⊓ (Equiv.Perm.sign.comp π).ker ≤ η.ker

/-- Universe lifts retain a counterexample in every universe of the original theorem. -/
private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let π : ULift.{u} ℚˣ →* Equiv.Perm (Fin 3) := 1
  let obs : ULift.{u} ℚˣ →* ULift.{v} ℚˣ := 1
  let η : ULift.{u} ℚˣ →* ℚˣ := MulEquiv.ulift.toMonoidHom
  have hk : obs.ker ⊓ (Equiv.Perm.sign.comp π).ker ≤ η.ker :=
    (h π obs η).mp (by
      intro g m hm
      change (1 - (η g : ℚ) ^ m) * 0 = 0
      exact mul_zero _)
  have hg : (ULift.up (-1 : ℚˣ) : ULift.{u} ℚˣ) ∈
      obs.ker ⊓ (Equiv.Perm.sign.comp π).ker := by
    constructor <;> simp [π, obs]
  have he := hk hg
  change (-1 : ℚˣ) = 1 at he
  have hev := congrArg (fun z : ℚˣ => (z : ℚ)) he
  norm_num at hev

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1, ?_⟩
  change standardCharacter 1 ≠
    standardCharacter (Equiv.swap (0 : Fin 3) 1)
  simp only [standardCharacter, standardRepresentation, MonoidHom.coe_mk,
    OneHom.coe_mk, Matrix.trace_toLin'_eq]
  decide +kernel

def source_registration : Registration arena.{u,v}
    (type_of% (@mask_vanishes_iff_kernel_inclusion.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mask_vanishes_iff_kernel_inclusion.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@mask_vanishes_iff_kernel_inclusion.{u,v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.S3MaskCriterion.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.S3MaskCriterion.source_registration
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
    (fun _ _ σ => standardCharacter σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Hecke.S3MaskCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source_registration
#print axioms registration

namespace Permutation

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Equiv.Perm (Fin 3)) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ σ => permutationCharacter σ)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Preserve the complete original telescope and both sides of the equivalence. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {G : Type u} {A : Type v} [Group G] [Monoid A]
      (π : G →* Equiv.Perm (Fin 3)) (u : G →* A) (η : G →* ℚˣ),
    (∀ (g : G) (m : ℕ), u g ^ m = 1 →
      (1 - (η g : ℚ) ^ m) * R.readout () () (π g ^ m) = 0) ↔
    u.ker ≤ η.ker

/-- Universe lifts retain a counterexample in every universe of the original theorem. -/
private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let π : ULift.{u} ℚˣ →* Equiv.Perm (Fin 3) := 1
  let obs : ULift.{u} ℚˣ →* ULift.{v} ℚˣ := 1
  let η : ULift.{u} ℚˣ →* ℚˣ := MulEquiv.ulift.toMonoidHom
  have hk : obs.ker ≤ η.ker :=
    (h π obs η).mp (by
      intro g m hm
      change (1 - (η g : ℚ) ^ m) * 0 = 0
      exact mul_zero _)
  have hg : (ULift.up (-1 : ℚˣ) : ULift.{u} ℚˣ) ∈
      obs.ker := by
    simp [obs]
  have he := hk hg
  change (-1 : ℚˣ) = 1 at he
  have hev := congrArg (fun z : ℚˣ => (z : ℚ)) he
  norm_num at hev

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), (1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 3) 1, ?_⟩
  change permutationCharacter 1 ≠
    permutationCharacter (Equiv.swap (0 : Fin 3) 1)
  simp only [permutationCharacter, standardCharacter, standardRepresentation,
    MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_toLin'_eq]
  decide +kernel

def source_registration : Registration arena.{u,v}
    (type_of% (@permutation_mask_vanishes_iff_kernel_inclusion.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@permutation_mask_vanishes_iff_kernel_inclusion.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@permutation_mask_vanishes_iff_kernel_inclusion.{u,v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.Hecke.S3MaskCriterion.Permutation.unit
  realizationName := `Reg.D5.S3.Zeros.Hecke.S3MaskCriterion.Permutation.source_registration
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
    (fun _ _ σ => permutationCharacter σ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Hecke.S3MaskCriterion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


#print axioms source_registration
#print axioms registration

end Permutation

end
end Reg.D5.S3.Zeros.Hecke.S3MaskCriterion
