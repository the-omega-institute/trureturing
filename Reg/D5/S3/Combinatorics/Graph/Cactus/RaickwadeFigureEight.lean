import D5.S3.Combinatorics.Graph.Cactus.RaickwadeFigureEight
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the parity of the first cycle in the complete figure-eight equivalence. -/

namespace Reg.D5.S3.Combinatorics.Graph.Cactus.RaickwadeFigureEight

open _root_.Raickwade
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => Bool)

private theorem odd_succ (n : ℕ) : Odd n.succ ↔ ¬ Odd n := by
  simp only [Nat.odd_iff]
  omega

private def oddDecision (n : ℕ) : Decidable (Odd n) :=
  Nat.rec (motive := fun k => Decidable (Odd k))
    (.isFalse (by decide))
    (fun k prior => match prior with
      | .isTrue h => .isFalse (fun hn => (odd_succ k).mp hn h)
      | .isFalse h => .isTrue ((odd_succ k).mpr h))
    n

private def actual : Realization sig :=
  realize sig (fun _ _ p => @decide (Odd p) (oddDecision p)) (fun e => nomatch e)

private def replaced : Realization sig :=
  realize sig (fun _ _ _ => false) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ (p q : ℕ), 3 ≤ p → 3 ≤ q →
    (HasPropertyP (figureEight p q) ↔ R.readout () () p = true ∨ Odd q)

private abbrev arena : Arena := ⟨sig, law⟩

private theorem bridge : (type_of% figureEight_hasPropertyP_iff) ↔ law actual := by
  simp only [law, actual, realize, decide_eq_true_eq]

private theorem replaced_fails : ¬ law replaced := by
  intro h
  have positive :=
    (figureEight_hasPropertyP_iff 3 4 (by decide) (by decide)).mpr (Or.inl ⟨1, by decide⟩)
  rcases (h 3 4 (by decide) (by decide)).mp positive with impossible | evenOdd
  · exact Bool.noConfusion impossible
  · obtain ⟨k, hk⟩ := evenOdd
    omega

private theorem dependence : ObservationalDependence sig actual := by
  intro role
  change ∃ p x y, actual.readout () p x ≠ actual.readout () p y
  exact ⟨(), 3, 4, by decide⟩

def sourceEvidence : Registration arena (type_of% figureEight_hasPropertyP_iff) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp figureEight_hasPropertyP_iff, replaced, replaced_fails⟩
  sensitivity := sensitivity law actual replaced replaced_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    figureEight_hasPropertyP_iff (Realization sig) Unit Unit where
  unitName := .str ``figureEight_hasPropertyP_iff "__information_unit"
  realizationName := ``sourceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => @decide (Odd p) (oddDecision p))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Cactus.RaickwadeFigureEight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Cactus.RaickwadeFigureEight
