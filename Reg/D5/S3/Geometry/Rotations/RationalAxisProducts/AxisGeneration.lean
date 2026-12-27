import D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Registration for the norm criterion for products of rational axis rotations. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration

open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open Quaternion
open _root_.D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions

namespace NormCriterion

private abbrev sig : Signature :=
  signature Unit (fun _ => ℍ[ℤ]) (fun _ => ℤ)

private def actual : Realization sig :=
  realize sig (fun _ _ q => normSq q)
    (fun e => nomatch e)

/-- A constant norm with the prime factor three would exclude every class. -/
private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law r :=
    ∀ {q : ℍ[ℤ]} (_ : Primitive q),
      cls q ∈ axisGroup ↔ ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ r.readout () () q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : Primitive ⟨1, 0, 0, 0⟩ := by norm_num [Primitive]
  have h2 : cls ⟨1, 0, 0, 0⟩ ∈ axisGroup := (cls_mem_axisGroup_iff h1).mpr fun p hp _ hd => by
    have hN : normSq (⟨1, 0, 0, 0⟩ : ℍ[ℤ]) = 1 := by norm_num [normSq_def']
    rw [hN] at hd
    exact hp.one_lt.ne' (Nat.dvd_one.mp (by exact_mod_cast hd))
  exact (h h1).mp h2 3 (by norm_num) (by norm_num) (dvd_refl _)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change normSq (0 : ℍ[ℤ]) ≠ normSq (1 : ℍ[ℤ])
  rw [map_zero, map_one]
  norm_num

def source : Registration arena (type_of% @cls_mem_axisGroup_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cls_mem_axisGroup_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cls_mem_axisGroup_iff) (Realization sig) Unit Unit where
  unitName := .str ``cls_mem_axisGroup_iff "__information_unit"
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
  readout := some (realize sig (fun _ _ q => normSq q)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end NormCriterion

end Reg.D5.S3.Geometry.Rotations.RationalAxisProducts.AxisGeneration
