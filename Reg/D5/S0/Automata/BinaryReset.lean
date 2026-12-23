import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S0.Automata.BinaryReset

/-! Both the upper bound and its attainment observe the same extremal length. -/

namespace Reg.D5.S0.Automata.BinaryReset

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S0.Automata.BinaryReset

noncomputable section

abbrev signature : Signature where
  Params := ℕ
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ h n => longest n h) (fun e => nomatch e)

def rejected (i : Bool) : Realization signature :=
  realize signature (fun j h n => if j = i then
    (if j then 0 else ((h-2) * landau n + h*n - h + 1) + 1) else actual.readout j h n)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ h n : ℕ, 3 ≤ h →
    R.readout false h n ≤ (h-2) * landau n + h*n - h + 1 ∧
      ((lengths n h).Nonempty → IsGreatest (lengths n h) (R.readout true h n))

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

private theorem rejected_law (i : Bool) : ¬ arena.Law (rejected i) := by
  intro h
  cases i
  · exact (Nat.not_succ_le_self _) (h 3 4 le_rfl).1
  · exact (by decide : ¬3 ≤ 0) (((h 3 4 le_rfl).2 ⟨3, witness⟩).2 witness)

def evidence : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, rejected false, rejected_law false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected i, ?_, rfl, rejected_law i⟩
      intro j hj
      funext h n
      simp [rejected, realize, hj]
    · intro e
      exact nomatch e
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
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "body", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Automata.BinaryReset
