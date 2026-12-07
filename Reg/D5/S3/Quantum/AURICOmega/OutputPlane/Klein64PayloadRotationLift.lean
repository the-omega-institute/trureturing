import D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift

open _root_.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix

set_option autoImplicit false

universe w

private theorem not_isSquare_two : ¬ IsSquare (2 : ℚ) := fun h =>
  Nat.prime_two.not_isSquare (Rat.isSquare_ofNat_iff.mp h)

namespace Lift

/-- The readout is the Gram scalar `2(1 + c)` of the half-angle matrix, as a function of `c`. -/
abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ c => 2 * (1 + c)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type w} [Fintype ι] [DecidableEq ι] (c s : ℚ),
    LiftsRotation ι c s ↔
      Fintype.card ι = 0 ∨
        (c ^ 2 + s ^ 2 = 1 ∧ (Even (Fintype.card ι) ∨ IsSquare (R.readout () () c)))

private theorem rejected_law : ¬ arena.{w}.Law rejected := by
  intro h
  have hl : LiftsRotation (ULift.{w} (Fin 1)) 0 1 :=
    (h (ι := ULift.{w} (Fin 1)) 0 1).mpr
      (Or.inr ⟨by norm_num, Or.inr ⟨0, by simp [rejected, realize]⟩⟩)
  rw [liftsRotation_iff] at hl
  rcases hl with h₁ | ⟨-, h₁ | h₁⟩
  · norm_num at h₁
  · norm_num at h₁
  · exact not_isSquare_two (by simpa using h₁)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change (2 * (1 + 0) : ℚ) ≠ 2 * (1 + 1)
  norm_num

def source : Registration arena.{w} (type_of% @liftsRotation_iff.{w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@liftsRotation_iff.{w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{w}.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@liftsRotation_iff.{w}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.liftsRotation_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.Lift.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{w}⟩
  objectArena := .source ⟨arena.{w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{w} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => 2 * (1 + c)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lift

namespace Similar

/-- The readout is `d = 2(1 + (z u + x y)/(z² + x²))` as a function of `y` at fixed
`(z, x, u)`. -/
abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℚ, Σ _ : ℚ, ℚ) (fun _ => ℚ) (fun _ => ℚ)

def observe (p : Σ _ : ℚ, Σ _ : ℚ, ℚ) (y : ℚ) : ℚ :=
  2 * (1 + (p.1 * p.2.2 + p.2.1 * y) / (p.1 ^ 2 + p.2.1 ^ 2))

def actual : Realization signature :=
  realize signature (fun _ => observe) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type w} [Fintype ι] [DecidableEq ι] (z x u y : ℚ),
    (∃ Q : SheetState ι, Qᵀ * Q = 1 ∧ Q * sheetOutput z x * Qᵀ = sheetOutput u y) ↔
      Fintype.card ι = 0 ∨
        (u ^ 2 + y ^ 2 = z ^ 2 + x ^ 2 ∧
          (Even (Fintype.card ι) ∨ IsSquare (R.readout () ⟨z, x, u⟩ y) ∨
            IsSquare (2 * (1 + (z * u + x * y) / (z ^ 2 + x ^ 2)) / (z ^ 2 + x ^ 2))))

private theorem rejected_law : ¬ arena.{w}.Law rejected := by
  intro h
  have hs := (h (ι := ULift.{w} (Fin 1)) 1 0 0 1).mpr
    (Or.inr ⟨by norm_num, Or.inr (Or.inl ⟨0, by simp [rejected, realize]⟩)⟩)
  rw [sheetOutput_similar_iff] at hs
  rcases hs with h₁ | ⟨-, h₁ | h₁ | h₁⟩
  · norm_num at h₁
  · norm_num at h₁
  · exact not_isSquare_two (by simpa using h₁)
  · exact not_isSquare_two (by simpa using h₁)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1, 1⟩, 0, 1, ?_⟩
  change observe ⟨1, 1, 1⟩ 0 ≠ observe ⟨1, 1, 1⟩ 1
  norm_num [observe]

def source : Registration arena.{w} (type_of% @sheetOutput_similar_iff.{w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sheetOutput_similar_iff.{w}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.{w}.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sheetOutput_similar_iff.{w}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.sheetOutput_similar_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift.Similar.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{w}⟩
  objectArena := .source ⟨arena.{w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{w} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
    definition := none
    coordinates := #[3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg",
        "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Similar

end Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64PayloadRotationLift
