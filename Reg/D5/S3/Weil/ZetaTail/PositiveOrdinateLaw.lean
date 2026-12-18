import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The exponent in the reference-law moment is the observed quantity. -/

namespace Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw

open _root_.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped ENNReal

noncomputable section

@[reducible] def signature : Signature where
  Params := Unit
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law O := (RiemannHypothesis → IsProbabilityMeasure referenceLaw) ∧
    ∃ G : ℝ, 2 ≤ G ∧ ∀ g : ℝ, G ≤ g → ∀ s : ℝ, 0 ≤ s →
      let tail := ∫⁻ t in Ioi g, ENNReal.ofReal (t / Real.log t ^ (O.readout () () s))
        ∂referenceLaw
      (2 < s →
        let bound := Real.log g ^ (2 - s) / ((s - 2) * Real.log 2)
        ENNReal.ofReal (1 / firstLiMass) *
            ENNReal.ofReal (((1 / (4 * Real.pi)) / 2 ^ (s + 1)) * bound) ≤ tail ∧
          tail ≤ ENNReal.ofReal (2 / firstLiMass) *
            ENNReal.ofReal ((1 / Real.pi) * (Real.log g ^ (1 - s) + bound))) ∧
      (s ≤ 2 → tail = ∞)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, G, _, hG⟩ := h
  obtain ⟨_, K, _, hK⟩ := referenceLaw_logMomentTail
  let g := max G K
  have hfinite := ((hG g (le_max_left G K) 3 (by norm_num)).1 (by norm_num)).2
  have hinfinite := (hK g (le_max_right G K) 2 (by norm_num)).2 le_rfl
  dsimp [rejected, realize, signature] at hfinite
  rw [hinfinite] at hfinite
  exact not_lt_of_ge hfinite
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, zero_ne_one⟩

def sourceRegistration : Registration arena (type_of% (@referenceLaw_logMomentTail)) where
  actual := realize signature (fun _ _ s => s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨referenceLaw_logMomentTail, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def registration_1 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@referenceLaw_logMomentTail) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.referenceLaw_logMomentTail.audit
  realizationName := `Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "body", "body", "body", "body", "value",
        "arg", "body", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Weil.ZetaTail.PositiveOrdinateLaw
