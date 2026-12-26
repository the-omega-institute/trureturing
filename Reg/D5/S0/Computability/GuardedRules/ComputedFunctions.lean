import D5.S0.Computability.GuardedRules.ComputedFunctions
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observation of the computed function in the classification of commuting programs. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.GuardedRules.ComputedFunctions

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.D5.S0.Computability.GuardedRules.Commutation
open _root_.D5.S0.Computability.GuardedRules.FiringSequences
open _root_.D5.S0.Computability.GuardedRules.ReducedSchedules
open _root_.D5.S0.Computability.GuardedRules.ComputedFunctions

/-- The square of the only argument grows too fast to be computed by a commuting program. -/
private theorem square_not_computed :
    ¬ ∃ P : Program 1, P.Commuting ∧ P.Computes fun x => x 0 * x 0 := by
  intro h
  obtain ⟨c, B, hb⟩ := (computed_by_commuting_iff _).2 h
  have h1 := hb fun _ => c + B + 1
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  nlinarith

private theorem zero_floorSum : IsFloorSum fun _ : Fin 1 → ℕ => 0 :=
  ⟨0, fun j => j.elim0, fun j => j.elim0, fun _ => 1, fun j => j.elim0, fun _ => 0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun _ => le_rfl,
    Or.inl ⟨0, fun _ => rfl⟩, fun _ => by simp⟩

namespace ComputedByCommutingIff

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ p : ℕ, (Fin p → ℕ) → ℕ) (fun p => Fin p.1 → ℕ) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ p x => p.2 x) (fun e => nomatch e)

/-- In the first clause every function is replaced by the zero function. -/
private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {p : ℕ} (f : (Fin p → ℕ) → ℕ),
      ((∃ P : Program p, P.Commuting ∧ P.Computes (R.readout () ⟨p, f⟩)) ↔
      IsFloorSum f ∨ IsInputRemainder f ∨ IsConstantRemainder f) ∧
    ((∃ P : Program p, P.Commuting ∧ P.Computes f) →
      ∃ c B : ℕ, ∀ x, f x ≤ c + B * ∑ i, x i)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have h0 := (computed_by_commuting_iff _).1.2 (Or.inl zero_floorSum)
  exact square_not_computed
    ((computed_by_commuting_iff _).1.2 ((law fun x : Fin 1 → ℕ => x 0 * x 0).1.1 h0))

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨1, fun x => x 0⟩, fun _ => 0, fun _ => 1, fun h => absurd h zero_ne_one⟩

noncomputable def source :
    Registration arena (type_of% @computed_by_commuting_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@computed_by_commuting_iff, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_fails
  dependence := dependence

noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@computed_by_commuting_iff)
    (Realization signature) Unit Unit where
  unitName := .str ``computed_by_commuting_iff "__information_unit"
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
  readout := some
    (realize signature (fun _ p x => p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.GuardedRules.ComputedFunctions
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ComputedByCommutingIff

end Reg.D5.S0.Computability.GuardedRules.ComputedFunctions
