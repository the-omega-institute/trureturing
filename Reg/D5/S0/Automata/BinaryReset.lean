import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Automata.BinaryReset

/-! Both the upper bound and its attainment observe the same extremal length. -/

namespace Reg.D5.S0.Automata.BinaryReset

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Automata.BinaryReset

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ h n => longest n h) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ h n : ℕ, 3 ≤ h →
    R.readout () h n ≤ (h-2) * landau n + h*n - h + 1 ∧
      ((lengths n h).Nonempty → IsGreatest (lengths n h) (R.readout () h n))

private theorem witness : 3 ∈ lengths 4 3 := by
  obtain ⟨A, _, ht, _⟩ :=
    _root_.D5.S0.Automata.FernauRystsovIntermediateReset.result 3 0 3 (by decide) (by decide)
  obtain ⟨w, hw, hr, hm⟩ := ht
  exact ⟨A, w, ⟨w, hw, hr, hm⟩, ⟨hr, fun v _ hv => le_trans hw.le (hm v hv)⟩, hw⟩

private theorem singleton : longest 1 3 = 0 := by
  have he : lengths 1 3 = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨A, _, ⟨_, _, _, hm⟩, _⟩
    have hn := hm [] ⟨A.start, by
      ext x
      simp [Subsingleton.elim x A.start]⟩
    exact (by decide : ¬3 ≤ 0) hn
  simp [longest, he]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬3 ≤ 0) (((h 3 4 le_rfl).2 ⟨3, witness⟩).2 witness)

def evidence : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨3, 1, 4, ?_⟩
    change longest 1 3 ≠ longest 4 3
    have h : 3 ≤ longest 4 3 := ((result 3 4 le_rfl).2 ⟨3, witness⟩).2 witness
    rw [singleton]
    omega

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (Realization signature) Unit True where
  unitName := `D5.S0.Automata.BinaryReset.result.__information_unit
  realizationName := `Reg.D5.S0.Automata.BinaryReset.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ h n => longest n h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Automata.BinaryReset
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "body", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Automata.BinaryReset
