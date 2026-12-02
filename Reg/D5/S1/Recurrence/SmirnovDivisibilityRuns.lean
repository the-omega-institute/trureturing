import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Recurrence.SmirnovDivisibilityRuns

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S1.Recurrence.SmirnovDivisibilityRuns
open LeanInformationAudit

namespace Reg.D5.S1.Recurrence.SmirnovDivisibilityRuns

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ∞)

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ B => E B) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ r : ℕ, ∃ B₀ : ℕ, 1 ≤ B₀ ∧
    ∀ B : ℕ, B₀ ≤ B → (r : ℕ∞) ≤ R.readout () () B

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  obtain ⟨B, -, h⟩ := law 1
  have hbad : (1 : ℕ∞) ≤ 0 := h B le_rfl
  exact (by simp : ¬ (1 : ℕ∞) ≤ 0) hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨B, -, h⟩ := result 1
  have hpositive : (1 : ℕ∞) ≤ E B := by simpa using h B le_rfl
  refine ⟨(), 0, B, ?_⟩
  change E 0 ≠ E B
  have hzero : E 0 = 0 := by
    change (Finset.filter (fun s : Fin 5 → ℤ =>
      (s 0 ≠ 0 ∨ s 1 ≠ 0) ∧ (s 2 ≠ 0 ∨ s 3 ≠ 0 ∨ s 4 ≠ 0))
        (Fintype.piFinset (fun _ : Fin 5 => Finset.Icc (0 : ℤ) 0))).sup _ = 0
    rw [show (0 : ℕ∞) = ⊥ by rfl, Finset.sup_eq_bot_iff]
    intro s hs
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hs
    have hcoordinate (j : Fin 5) : s j = 0 := by simpa using hs.1 j
    exact (hs.2.1.elim (fun h => h (hcoordinate 0)) (fun h => h (hcoordinate 1))).elim
  intro hEq
  rw [← hEq, hzero] at hpositive
  simpa using hpositive

noncomputable def evidence : Registration arena (type_of% result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S1.Recurrence.SmirnovDivisibilityRuns.result)
      (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S1.Recurrence.SmirnovDivisibilityRuns.unit
  realizationName := `Reg.D5.S1.Recurrence.SmirnovDivisibilityRuns.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.SmirnovDivisibilityRuns
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S1.Recurrence.SmirnovDivisibilityRuns
