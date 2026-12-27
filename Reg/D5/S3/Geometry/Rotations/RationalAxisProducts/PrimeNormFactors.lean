import D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the factors of prime norm of an integer quaternion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion

namespace PrimeFactor

private abbrev sig : Signature :=
  signature Unit (fun _ => ℍ[ℤ]) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ _ z => normSq z)
    (fun e => nomatch e)

/-- A norm that vanishes identically would give every quaternion a factor of norm two. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {ℓ : ℕ} (_ : ℓ.Prime) (z : ℍ[ℤ]),
      (ℓ : ℤ) ∣ r.readout () () z ↔ ∃ y π : ℍ[ℤ], normSq π = ℓ ∧ z = y * π

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 := (prime_dvd_normSq_iff Nat.prime_two 1).mpr ((h Nat.prime_two 1).mp (dvd_zero _))
  rw [map_one] at h1
  norm_num at h1

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change normSq (0 : ℍ[ℤ]) ≠ normSq (1 : ℍ[ℤ])
  rw [map_zero, map_one]
  norm_num

def source : Registration arena (type_of% @prime_dvd_normSq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prime_dvd_normSq_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_dvd_normSq_iff) (Realization sig) Unit Unit where
  unitName := .str ``prime_dvd_normSq_iff "__information_unit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ z => normSq z)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimeFactor

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
