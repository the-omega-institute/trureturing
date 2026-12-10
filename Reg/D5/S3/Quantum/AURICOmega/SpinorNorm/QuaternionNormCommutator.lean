import D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import Reg.Support.UniverseSingleReadout

/-! Escape registrations for the quaternion norm and commutator theorems. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator

open _root_.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Quaternion

universe u v

/-- The rationals lifted to an arbitrary universe, with their order. -/
private abbrev Q := ULift.{u} ℚ

private instance : IsStrictOrderedRing Q.{u} :=
  Function.Injective.isStrictOrderedRing (R := ℚ) ULift.down rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl

/-- The readout is the norm; its parameters are the carrier and the field dictionary it uses. -/
private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ F : Type u, Field F)
    (fun p => letI := p.2; ℍ[p.1]) (fun p => p.1)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p q => letI := p.2; normSq q) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  refine ⟨⟨Q.{u}, inferInstance⟩, 0, 1, ?_⟩
  change normSq (0 : ℍ[Q.{u}]) ≠ normSq (1 : ℍ[Q.{u}])
  simp

private theorem two_ne : ((2 : Q.{u}) : ℍ[Q.{u}]) ≠ 0 := by
  rw [Ne, ← Quaternion.coe_zero, Quaternion.coe_inj]
  exact two_ne_zero

private theorem normSq_two : normSq ((2 : Q.{u}) : ℍ[Q.{u}]) ≠ normSq (1 : ℍ[Q.{u}]) := by
  rw [normSq_coe, map_one]
  intro h
  have h' := congrArg ULift.down h
  norm_num at h'

namespace NormOne

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2; (1 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {F : Type u} [field : Field F] [LinearOrder F] [IsStrictOrderedRing F] (q : ℍ[F]),
    r.readout () ⟨F, field⟩ q = 1 ↔ ∃ x u : ℍ[F], x ≠ 0 ∧ u ≠ 0 ∧ q = x * u * x⁻¹ * u⁻¹

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨x, w, hx, hw, h0⟩ := (h (F := Q.{u}) 0).mp rfl
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hw) (inv_ne_zero hx)) (inv_ne_zero hw)) h0.symm

def source : Registration arena.{u} (type_of% @normSq_eq_one_iff_commutator.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normSq_eq_one_iff_commutator, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normSq_eq_one_iff_commutator.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.normSq_eq_one_iff_commutator.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.NormOne.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => letI := p.2; normSq q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormOne

namespace AbelianFactor

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2; (0 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {F : Type u} [field : Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {A : Type v} [CommMonoid A] (f : (ℍ[F])ˣ →* A) {g h : (ℍ[F])ˣ},
    r.readout () ⟨F, field⟩ (g : ℍ[F]) = r.readout () ⟨F, field⟩ (h : ℍ[F]) → f g = f h

/-- The norm character, landing in a commutative monoid of the requested universe. -/
private def normCharacter : (ℍ[Q.{u}])ˣ →* ULift.{v} ℚ :=
  ((MulEquiv.ulift (α := ℚ)).symm.toMonoidHom).comp
    ((ULift.ringEquiv (R := ℚ)).toRingHom.toMonoidHom.comp
      ((normSq : ℍ[Q.{u}] →*₀ Q.{u}).toMonoidHom.comp (Units.coeHom ℍ[Q.{u}])))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected.{u} := by
  intro h
  have hk := h (F := Q.{u}) (A := ULift.{v} ℚ) normCharacter.{u, v}
    (g := Units.mk0 _ two_ne) (h := 1) rfl
  have h2 := congrArg ULift.down hk
  change (normSq ((2 : Q.{u}) : ℍ[Q.{u}])).down = (normSq (1 : ℍ[Q.{u}])).down at h2
  exact normSq_two (ULift.ext h2)

def source : Registration arena.{u, v} (type_of% @map_eq_of_normSq_eq.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@map_eq_of_normSq_eq.{u, v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@map_eq_of_normSq_eq.{u, v}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.map_eq_of_normSq_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.AbelianFactor.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u, v}⟩
  objectArena := .source ⟨arena.{u, v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u, v} ⟨source.{u, v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => letI := p.2; normSq q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AbelianFactor

namespace AbelianDetects

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2; (0 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {F : Type u} [field : Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (g h : (ℍ[F])ˣ),
    r.readout () ⟨F, field⟩ (g : ℍ[F]) = r.readout () ⟨F, field⟩ (h : ℍ[F]) ↔
      ∀ {A : Type u} [CommMonoid A] (f : (ℍ[F])ˣ →* A), f g = f h

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have hk := (h (F := Q.{u}) (Units.mk0 _ two_ne) 1).mp rfl
    ((normSq : ℍ[Q.{u}] →*₀ Q.{u}).toMonoidHom.comp (Units.coeHom ℍ[Q.{u}]))
  exact normSq_two hk

def source : Registration arena.{u} (type_of% @normSq_eq_iff_forall_map_eq.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨normSq_eq_iff_forall_map_eq, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@normSq_eq_iff_forall_map_eq.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.normSq_eq_iff_forall_map_eq.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.AbelianDetects.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => letI := p.2; normSq q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AbelianDetects

namespace SquareNorm

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => letI := p.2; (-1 : p.1)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {F : Type u} [field : Field F] [LinearOrder F] [IsStrictOrderedRing F] (q : ℍ[F]),
    IsSquare (r.readout () ⟨F, field⟩ q) ↔ ∃ (c : F) (x : ℍ[F]), q = c • (x * x)

private theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨a, ha⟩ := (h (F := Q.{u}) 0).mpr ⟨0, 0, by simp⟩
  change (-1 : Q.{u}) = a * a at ha
  have hn : (0 : Q.{u}) ≤ a * a := mul_self_nonneg a
  rw [← ha] at hn
  exact absurd hn (by norm_num)

def source : Registration arena.{u} (type_of% @isSquare_normSq_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨isSquare_normSq_iff, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isSquare_normSq_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.isSquare_normSq_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator.SquareNorm.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => letI := p.2; normSq q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SquareNorm

end Reg.D5.S3.Quantum.AURICOmega.SpinorNorm.QuaternionNormCommutator
