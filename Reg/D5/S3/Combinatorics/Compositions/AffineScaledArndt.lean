import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.AffineScaledArndt

/-! # Source-bound registration for affine scaled Arndt enumeration -/

namespace Reg.D5.S3.Combinatorics.Compositions.AffineScaledArndt

open _root_.D5.S3.Combinatorics.Compositions.AffineScaledArndt
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (sensitivity)

noncomputable section

private abbrev Params := Σ _ : ℕ, Σ _ : ℕ, ℤ

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p n => count p.1 p.2.1 p.2.2 n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem count_two : count 1 1 (-1) 2 = 2 := by
  rw [count_recurrence (by decide) (by decide) (by decide)]
  norm_num [show Finset.Icc (2 : ℕ) 2 = {2} by simp, pairCount, count_zero]

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨1, 1, -1⟩, 0, 2, ?_⟩
  change count 1 1 (-1) 0 ≠ count 1 1 (-1) 2
  rw [count_zero, count_two]
  decide

def coefficientArena : Arena where
  signature := signature
  Law R := ∀ {s t : ℕ} {k : ℤ}, 0 < s → 0 < t → ∀ n : ℕ,
    (R.readout () ⟨s, t, k⟩ n : ℤ) =
      PowerSeries.coeff n ((1 - PowerSeries.X ^ (s + t)) *
        PowerSeries.invOfUnit (denominator s t k) 1)

private theorem coefficientRejected : ¬ coefficientArena.Law rejected := by
  intro h
  have he := h (s := 1) (t := 1) (k := -1) (by decide) (by decide) 0
  change (0 : ℤ) = _ at he
  rw [← count_eq_coefficient (by decide) (by decide), count_zero] at he
  exact Int.zero_ne_one he

def coefficientFamily : Registration coefficientArena (type_of% @count_eq_coefficient) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@count_eq_coefficient, rejected, coefficientRejected⟩
  sensitivity := sensitivity coefficientArena.Law actual rejected coefficientRejected
  dependence := dependence

def coefficientRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@count_eq_coefficient) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.AffineScaledArndt.count_eq_coefficient.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.AffineScaledArndt.coefficientFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coefficientArena⟩
  objectArena := .source ⟨coefficientArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coefficientArena ⟨coefficientFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p n => count p.1 p.2.1 p.2.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.AffineScaledArndt
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.AffineScaledArndt
