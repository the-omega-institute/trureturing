import D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift

open _root_.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix

set_option autoImplicit false

private theorem not_isSquare_two : ¬ IsSquare (2 : ℚ) := fun h =>
  Nat.prime_two.not_isSquare (Rat.isSquare_ofNat_iff.mp h)

namespace Lift

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℚ × ℚ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ p => LiftsRotation (Fin p.1) p.2.1 p.2.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (c s : ℚ) (_ : c ^ 2 + s ^ 2 = 1),
    R.readout () () (k, c, s) ↔ Even k ∨ IsSquare (2 * (1 + c))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  rcases (h 1 0 1 (by norm_num)).mp trivial with h₁ | h₁
  · exact Nat.not_even_one h₁
  · exact not_isSquare_two (by simpa using h₁)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (1, 1, 0), (1, 0, 1), ?_⟩
  change LiftsRotation (Fin 1) 1 0 ≠ LiftsRotation (Fin 1) 0 1
  intro h
  have hl : LiftsRotation (Fin 1) 1 0 :=
    (liftsRotation_iff 1 1 0 (by norm_num)).mpr (Or.inr ⟨2, by norm_num⟩)
  rw [h] at hl
  rcases (liftsRotation_iff 1 0 1 (by norm_num)).mp hl with h₁ | h₁
  · exact Nat.not_even_one h₁
  · exact not_isSquare_two (by simpa using h₁)

def source : Registration arena (type_of% @liftsRotation_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨liftsRotation_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.liftsRotation_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.liftsRotation_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.Lift.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => LiftsRotation (Fin p.1) p.2.1 p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lift

namespace Similar

private abbrev Point := ℕ × ℚ × ℚ × ℚ × ℚ

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Point) (fun _ => Prop)

private def similar (p : Point) : Prop :=
  ∃ Q : SheetState (Fin p.1), Qᵀ * Q = 1 ∧
    Q * sheetOutput p.2.1 p.2.2.1 * Qᵀ = sheetOutput p.2.2.2.1 p.2.2.2.2

private def actual : Realization signature :=
  realize signature (fun _ _ p => similar p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => True) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ) (_ : 0 < k) (z x u y : ℚ),
    R.readout () () (k, z, x, u, y) ↔
      u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2 ∧
        (Even k ∨ IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2))) ∨
          IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2)) / (z ^ 2 + x ^ 2)))

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have h₁ := ((h 1 one_pos 1 0 0 0).mp trivial).1
  norm_num at h₁

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (1, 1, 0, 1, 0), (1, 1, 0, 0, 0), ?_⟩
  change similar (1, 1, 0, 1, 0) ≠ similar (1, 1, 0, 0, 0)
  intro h
  have hs : similar (1, 1, 0, 1, 0) := ⟨1, by simp, by simp⟩
  rw [h] at hs
  have h₁ := ((sheetOutput_similar_iff 1 one_pos 1 0 0 0).mp hs).1
  norm_num at h₁

def source : Registration arena (type_of% @sheetOutput_similar_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sheetOutput_similar_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.sheetOutput_similar_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.sheetOutput_similar_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.Similar.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => similar p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Similar

end Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
