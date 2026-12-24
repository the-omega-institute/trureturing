import D5.S3.HilbertOperators.ReciprocalLaurentGreen
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Registration of exact local modal readouts from finite Hermitian Laurent Green edges. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators ComplexConjugate

namespace Reg.D5.S3.HilbertOperators.ReciprocalLaurentGreen

open _root_.D5.S3.HilbertOperators.ReciprocalLaurentGreen
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset

noncomputable section

private abbrev signature : Signature.{0,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem
    (fun _ => ℕ → ℂ) (fun p => Fin (2*p.m) → ℂ)

private def actual : Realization signature :=
  realize signature (fun _ p x => readout p x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena.{0,0,0,0,0} where
  signature := signature
  Law R :=
    ∀ p : Problem,
      let observe := R.readout () p
      p.a p.m ≠ 0 →
      (∀ j, characteristic p.m p.a p.a0 (p.roots j) = 0) →
      Function.Injective p.roots →
      (∀ j, conj (p.roots (p.pairing j)) * p.roots j = 1) →
      (∀ j, moment p.m p.a (p.roots j) ≠ 0) ∧
      (∀ x, (∀ y, edge p.m p.a y x = 0) →
        ∀ k, k < 2*p.m → x k = 0) ∧
      (∀ x, ∃! amps : Fin (2*p.m) → ℂ,
        (∀ k, k < 2*p.m → synthesis p.m p.roots amps k = x k) ∧
        (∀ j, amps j = observe x j)) ∧
      (∀ x y : ℕ → ℂ, ∀ M : ℝ, (∀ k, k < 2*p.m → ‖x k-y k‖ ≤ M) →
        ∀ j, ‖observe x j - observe y j‖ ≤
          ‖p.roots j^p.m‖ / ‖moment p.m p.a (p.roots j)‖ *
          (∑ l ∈ range p.m, ∑ r ∈ range (l+1),
            (‖p.roots (p.pairing j)^(p.m-(l+1)+r)‖ +
              ‖p.roots (p.pairing j)^(p.m+r)‖) * ‖p.a (l+1)‖) * M)

-- The characteristic polynomial is 2z² − 5z + 2. Both modes are nonunit,
-- with roots 2 and 1/2 paired by reciprocal conjugation.
private abbrev sample : Problem where
  m := 1
  a := fun _ => 2
  a0 := -5
  roots j := if j = 0 then 2 else (1:ℂ)/2
  pairing := Equiv.swap 0 1

private theorem sample_top : sample.a sample.m ≠ 0 := by
  norm_num [sample]

private theorem sample_roots : ∀ j, characteristic sample.m sample.a sample.a0 (sample.roots j) = 0 := by
  intro j
  fin_cases j <;> norm_num [sample, characteristic, Finset.sum_range_succ, map_ofNat]

private theorem sample_injective : Function.Injective sample.roots := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [sample] at *

private theorem sample_pair : ∀ j, conj (sample.roots (sample.pairing j)) * sample.roots j = 1 := by
  intro j
  fin_cases j <;> norm_num [sample, Equiv.swap_apply_def, map_ofNat]

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hbad := h sample sample_top sample_roots sample_injective sample_pair
  obtain ⟨amps, h⟩ := hbad.2.2.1 (fun _ => 1)
  have hzero (j : Fin (2*sample.m)) : amps j = 0 := h.1.2 j
  have hone := h.1.1 0 (by decide)
  simp [synthesis, hzero] at hone

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨sample, (fun _ => 0), (fun _ => 1), ?_⟩
  change readout sample (fun _ => 0) ≠ readout sample (fun _ => 1)
  intro h
  have hlaw := modal_extraction sample sample_top sample_roots sample_injective sample_pair
  obtain ⟨a, ha⟩ := hlaw.2.2.1 (fun _ => 0)
  obtain ⟨b, hb⟩ := hlaw.2.2.1 (fun _ => 1)
  have heq : a = b := by
    funext j
    rw [ha.1.2 j, hb.1.2 j, h]
  have h0 := ha.1.1 0 (by decide)
  have h1 := hb.1.1 0 (by decide)
  rw [heq, h1] at h0
  exact one_ne_zero h0

def source : Registration arena (type_of% @modal_extraction) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@modal_extraction, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@modal_extraction) (Realization signature) Unit Unit where
  unitName := `D5.S3.HilbertOperators.ReciprocalLaurentGreen.modal_extraction.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.ReciprocalLaurentGreen.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => readout p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.ReciprocalLaurentGreen
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.HilbertOperators.ReciprocalLaurentGreen
