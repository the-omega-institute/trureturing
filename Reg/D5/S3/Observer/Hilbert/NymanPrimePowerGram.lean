import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanPrimePowerGram
import Mathlib.Tactic.NormNum

/-! Audit of weighted coefficient energy on the single-prime support. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance
open _root_.D5.S3.Observer.Hilbert.NymanPrimePowerGram
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Observer.Hilbert.NymanPrimePowerGram

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun N => EuclideanSpace ℂ (Fin N)) (fun _ => ℝ)

private def coefficientEnergy (N : ℕ) (c : EuclideanSpace ℂ (Fin N)) : ℝ :=
  ∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2

def actual : Realization signature :=
  realize signature (fun _ N c => coefficientEnergy N c) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (N p : ℕ), p.Prime → ∀ c : EuclideanSpace ℂ (Fin N),
    (∀ i, c i ≠ 0 → ∃ a : ℕ, i.val + 1 = p ^ a) →
    R.readout () N c ≤ (5 * (1 + 1 / (p : ℝ)) ^ 2) * ‖synthesis N c‖ ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 1 2 (by decide) 0 (fun i hi => by simp at hi)
  change (1 : ℝ) ≤ (5 * (1 + 1 / (2 : ℝ)) ^ 2) *
    ‖synthesis 1 (0 : EuclideanSpace ℂ (Fin 1))‖ ^ 2 at hz
  norm_num at hz

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  let one : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  refine ⟨1, 0, one, ?_⟩
  change coefficientEnergy 1 0 ≠ coefficientEnergy 1 one
  norm_num [coefficientEnergy, Fin.sum_univ_one, one]

def family : Registration arena (type_of% @prime_power_weighted_gram_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fun N p hp c hs => prime_power_weighted_gram_lower (N := N) (p := p) hp c hs,
    rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_power_weighted_gram_lower) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanPrimePowerGram.prime_power_weighted_gram_lower.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanPrimePowerGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N c => coefficientEnergy N c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanPrimePowerGram
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanPrimePowerGram
