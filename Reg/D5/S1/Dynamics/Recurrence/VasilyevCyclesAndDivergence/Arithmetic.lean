import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic

namespace Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
open _root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence
open _root_.D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Function
noncomputable section

namespace down_le_self

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ y => D y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ y => y + 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (y : ℕ), R.readout () () y ≤ y

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (Nat.not_succ_le_self 0) (h 0)

def evidence : Registration arena (type_of% (@down_le_self)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@down_le_self, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@down_le_self) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_le_self.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.down_le_self.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => D y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end down_le_self

namespace down_lt_self

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ y => D y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {y : ℕ}, 1 < y → R.readout () () y < y

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (2 : ℕ)) (h (y := 2) (by decide))

def evidence : Registration arena (type_of% (@down_lt_self)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@down_lt_self, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@down_lt_self) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_lt_self.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.down_lt_self.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => D y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end down_lt_self

namespace up_strictMono

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ y => U y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := StrictMono (fun y => R.readout () () y)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℕ)) (h (show (0 : ℕ) < 1 by decide))

def evidence : Registration arena (type_of% (@up_strictMono)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@up_strictMono, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@up_strictMono) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.up_strictMono.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.up_strictMono.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ y => U y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end up_strictMono

namespace down_iterate_window

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ k y => D^[k] y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {y n : ℕ}, 0 < y → 0 < n → ∀ (k : ℕ),
    R.readout () k y = n ↔ 2 ^ k * (n - 1) < y ∧ y ≤ 2 ^ k * n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 1)
    ((h (y := 1) (n := 1) (by decide) (by decide) 0).mpr (by decide))

def evidence : Registration arena (type_of% (@down_iterate_window)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@down_iterate_window, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨0, 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@down_iterate_window) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.down_iterate_window.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.down_iterate_window.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k y => D^[k] y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end down_iterate_window

namespace mem_eligibleStarts

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℤ) (fun _ => Prop)

def actual : Realization signature :=
  realize signature (fun _ p z => z ∈ eligibleStarts p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {l h : ℝ} {z : ℤ},
    R.readout () ⟨l, h⟩ z ↔ l ≤ (z : ℝ) ∧ (z : ℝ) ≤ h ∧ ¬ (16 : ℤ) ∣ z

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (h (l := 1) (h := 1) (z := 1)).mpr (by norm_num)

def evidence : Registration arena (type_of% (@mem_eligibleStarts)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_eligibleStarts, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, 1⟩, 1, 0, ?_⟩
    change ((1 : ℤ) ∈ eligibleStarts 1 1) ≠ ((0 : ℤ) ∈ eligibleStarts 1 1)
    intro he
    have hin : (1 : ℤ) ∈ eligibleStarts 1 1 := mem_eligibleStarts.mpr (by norm_num)
    have hout : (0 : ℤ) ∉ eligibleStarts 1 1 := by
      intro h
      have hl := (mem_eligibleStarts.mp h).1
      norm_num at hl
    exact hout (he ▸ hin)

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@mem_eligibleStarts) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.mem_eligibleStarts.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.mem_eligibleStarts.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p z => z ∈ eligibleStarts p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end mem_eligibleStarts

namespace exists_upperConvergent

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => UpperConvergent) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ c => c.r) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ N : ℕ, ∃ c : UpperConvergent, N ≤ R.readout () () c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hle⟩ := h 1
  exact (by decide : ¬ ((1 : ℕ) ≤ 0)) hle

def evidence : Registration arena (type_of% (@exists_upperConvergent)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_upperConvergent, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    obtain ⟨c, _⟩ := exists_upperConvergent 0
    obtain ⟨d, hd⟩ := exists_upperConvergent (c.r + 1)
    refine ⟨(), c, d, ?_⟩
    change c.r ≠ d.r
    intro h
    exact (Nat.not_succ_le_self c.r) (h ▸ hd)

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@exists_upperConvergent) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.exists_upperConvergent.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.exists_upperConvergent.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c.r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end exists_upperConvergent

namespace log_two_pos

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => Real.log x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := 0 < R.readout () () 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) h

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_two_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_two_pos, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 2, ?_⟩
    change Real.log 0 ≠ Real.log 2
    rw [Real.log_zero]
    exact log_two_pos.ne

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_two_pos) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_two_pos.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.log_two_pos.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.log x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end log_two_pos

namespace log_up_pos

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ x => Real.log x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := 0 < R.readout () () upFactor

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (0 : ℝ)) h

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_up_pos)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_up_pos, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, upFactor, ?_⟩
    change Real.log 0 ≠ Real.log upFactor
    rw [Real.log_zero]
    exact log_up_pos.ne

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_up_pos) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.log_up_pos.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.log_up_pos.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.log x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end log_up_pos

namespace up_iterate_bounds

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ k x => U^[k] x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x k : ℕ), upFactor ^ k * (x : ℝ) ≤ (R.readout () k x : ℝ) ∧
    (U^[k] x : ℝ) + 1 ≤ upFactor ^ k * ((x : ℝ) + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 1 0).1
  norm_num [rejected, realize, Finset.card_empty] at hbad

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.up_iterate_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.up_iterate_bounds, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨0, 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.up_iterate_bounds) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.up_iterate_bounds.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.up_iterate_bounds.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k x => U^[k] x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end up_iterate_bounds

namespace card_eligible_starts_lower

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (ℝ) (fun _ => ℝ) (fun _ => Finset ℤ)

def actual : Realization signature :=
  realize signature (fun _ l h => eligibleStarts l h) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {l h : ℝ}, l ≤ h → (15 / 16 : ℝ) * (h - l) - 2 ≤ (R.readout () l h).card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (l := 0) (h := 16) (by norm_num)
  change (15 / 16 : ℝ) * (16 - 0) - 2 ≤ ((∅ : Finset ℤ).card : ℝ) at hbad
  simp only [Finset.card_empty] at hbad
  norm_num at hbad

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_eligible_starts_lower)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_eligible_starts_lower, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨1, 1, 2, ?_⟩
    change eligibleStarts 1 1 ≠ eligibleStarts 1 2
    intro heq
    have h₂ : (2 : ℤ) ∈ eligibleStarts 1 2 := mem_eligibleStarts.mpr (by norm_num [Int.reduceDvd])
    have h₁ : (2 : ℤ) ∈ eligibleStarts 1 1 := heq.symm ▸ h₂
    have hb := (mem_eligibleStarts.mp h₁).2.1
    norm_num at hb

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_eligible_starts_lower) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_eligible_starts_lower.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.card_eligible_starts_lower.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ l h => eligibleStarts l h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end card_eligible_starts_lower

namespace deficit_pos_le

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => UpperConvergent) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ c => c.deficit) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (c : UpperConvergent), 0 < R.readout () () c ∧ c.deficit ≤ Real.log 2 / (c.r : ℝ)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, _⟩ := exists_upperConvergent 0
  exact (lt_irrefl (0 : ℝ)) (h c).1

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.UpperConvergent.deficit_pos_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.UpperConvergent.deficit_pos_le, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    obtain ⟨c, _⟩ := exists_upperConvergent 0
    have hpos := c.deficit_pos_le.1
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / c.deficit)
    obtain ⟨d, hd⟩ := exists_upperConvergent N
    have hlt : Real.log 2 / c.deficit < (d.r : ℝ) := hN.trans_le (by exact_mod_cast hd)
    have hr : 0 < (d.r : ℝ) := by exact_mod_cast d.r_pos
    have hdef : d.deficit < c.deficit := by
      refine d.deficit_pos_le.2.trans_lt ((div_lt_iff₀ hr).2 ?_)
      simpa [mul_comm] using (div_lt_iff₀ hpos).1 hlt
    exact ⟨(), c, d, hdef.ne'⟩

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.UpperConvergent.deficit_pos_le) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.UpperConvergent.deficit_pos_le.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.deficit_pos_le.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c.deficit) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end deficit_pos_le

namespace card_translated_rotation_window

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℤ, Σ _ : ℝ, ℝ) (fun _ => ℝ) (fun _ => Finset ℤ)

def actual : Realization signature :=
  realize signature (fun _ p h => rotationHits p.1 p.2.1 p.2.2 h) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => {0, 1}) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s u v : ℤ} {θ l h : ℝ},
    0 < s → u * r + v * s = 1 → l ≤ h → 0 ≤ (s : ℝ) * θ - r →
    ((R.readout () ⟨s, θ, l⟩ h).card : ℝ) ≤
      (s : ℝ) * (h - l) + (s : ℝ) * ((s : ℝ) * θ - r) + 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h (r := 0) (s := 1) (u := 0) (v := 1) (θ := 0) (l := 0) (h := 0)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have hcard : ({0, 1} : Finset ℤ).card = 2 := by decide
  norm_num [rejected, realize, hcard] at hbad

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_translated_rotation_window)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_translated_rotation_window, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨1, 0, 1⟩, 1, 0, ?_⟩
    change rotationHits 1 0 1 1 ≠ rotationHits 1 0 1 0
    intro heq
    classical
    have hmem : (0 : ℤ) ∈ rotationHits 1 0 1 1 := by
      rw [rotationHits, Finset.mem_filter]
      exact ⟨by decide, ⟨1, by norm_num⟩⟩
    have hout : (0 : ℤ) ∈ rotationHits 1 0 1 0 := heq ▸ hmem
    rw [rotationHits, Finset.mem_filter] at hout
    obtain ⟨_, m, hm₁, hm₂⟩ := hout
    norm_num at hm₁ hm₂
    exact (not_lt_of_ge hm₂) (by exact_mod_cast (show (0 : ℝ) < m from lt_of_lt_of_le (by norm_num) hm₁))

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_translated_rotation_window) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.card_translated_rotation_window.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.card_translated_rotation_window.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p h => rotationHits p.1 p.2.1 p.2.2 h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[1,4,5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end card_translated_rotation_window

namespace derived_scale_estimates

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ L => (3 / 2 : ℝ) * (L - 1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {δ s θ r B L H : ℝ},
    0 < δ → δ ≤ 1 / 1000000 → s * δ ≤ (1001 / 1000) * Real.log (3 / 2) →
    s * (s * θ - r) ≤ 1001 / 1000 → 0 ≤ s * θ - r →
    L = 27 / (25 * δ) → H = 109 / (100 * δ) → B * δ < 27 / 25 →
    0 < δ ∧ δ ≤ 1 / 1000000 ∧ s * δ ≤ (1001 / 1000) * Real.log (3 / 2) ∧
    s * (s * θ - r) ≤ 1001 / 1000 ∧ 0 ≤ s * θ - r ∧
    L > max B 2 ∧ L ≤ H ∧ H < R.readout () () L

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hlog : 0 ≤ (1001 / 1000 : ℝ) * Real.log (3 / 2) := by
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hh := h (δ := 1 / 1000000) (s := 0) (θ := 0) (r := 0) (B := 0)
    (L := 1080000) (H := 1090000) (by norm_num) (by norm_num) (by simpa using hlog)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (by norm_num : ¬ ((1090000 : ℝ) < 0)) hh.2.2.2.2.2.2.2

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.VasilyevScale.derived_scale_estimates)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.VasilyevScale.derived_scale_estimates, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 1, 2, ?_⟩
    dsimp [actual, realize]
    norm_num

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.VasilyevScale.derived_scale_estimates) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.VasilyevScale.derived_scale_estimates.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.derived_scale_estimates.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ L => (3 / 2 : ℝ) * (L - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end derived_scale_estimates

namespace candidate_returns

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p n => D^[p.2] (U^[p.1] n)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s n : ℕ} {δ : ℝ}, 4 ≤ r → 0 < n → ¬ 16 ∣ n →
    0 < δ → δ ≤ 1 / 1000000 → δ = 1 - upFactor ^ r / (2 : ℝ) ^ s →
    startLower / δ ≤ (n : ℝ) → (n : ℝ) ≤ startUpper / δ →
    R.readout () ⟨r, s⟩ n = n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨c, hc⟩ := exists_upperConvergent 2000000
  let δ := c.deficit
  have hδ : 0 < δ := c.deficit_pos_le.1
  have hc' : (2000000 : ℝ) ≤ (c.r : ℝ) := by exact_mod_cast hc
  have hr : 0 < (c.r : ℝ) := by exact_mod_cast c.r_pos
  have hlog : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh ⊢
    exact hh
  have hδsmall : δ ≤ 1 / 1000000 := c.deficit_pos_le.2.trans
    ((div_le_iff₀ hr).mpr (hlog.trans (by linarith)))
  let l : ℝ := startLower / δ
  let u : ℝ := startUpper / δ
  have hl : 0 < l := div_pos (by norm_num [startLower]) hδ
  have hwidth : 3 < u - l := by
    change 3 < startUpper / δ - startLower / δ
    rw [← sub_div, lt_div_iff₀ hδ]
    norm_num [startUpper, startLower]
    linarith only [hδsmall]
  have hcard := card_eligible_starts_lower (l := l) (h := u) (by linarith)
  have hpositive : 0 < (eligibleStarts l u).card := by
    exact_mod_cast (show (0 : ℝ) < (eligibleStarts l u).card by linarith)
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpositive
  obtain ⟨hzl, hzu, hzd⟩ := mem_eligibleStarts.mp hz
  have hzpos : 0 < z := by exact_mod_cast hl.trans_le hzl
  let n := z.toNat
  have hzcast : (n : ℤ) = z := Int.toNat_of_nonneg hzpos.le
  have hn : 0 < n := by omega
  have hnreal : (n : ℝ) = (z : ℝ) := by exact_mod_cast hzcast
  have hnd : ¬ 16 ∣ n := by
    intro hd
    apply hzd
    rw [← hzcast]
    exact_mod_cast hd
  exact hn.ne' (h (r := c.r) (s := c.s) (n := n) (δ := δ) (by omega) hn hnd
    hδ hδsmall rfl (by rwa [hnreal]) (by rwa [hnreal])).symm

def evidence : Registration arena (type_of% (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.candidate_returns)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.candidate_returns, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨0, 0⟩, 0, 1, ?_⟩
    decide

def registration : LeanInformationAudit.Contract.Registration.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.candidate_returns) (Realization signature) Unit True where
  unitName := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.candidate_returns.__information_unit
  realizationName := `Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic.candidate_returns.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => D^[p.2] (U^[p.1] n)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end candidate_returns

end
end Reg.D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence.Arithmetic
