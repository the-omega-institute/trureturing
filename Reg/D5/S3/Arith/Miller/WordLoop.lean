import D5.S3.Arith.Miller.WordLoop
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.IntervalCases

/-! A candidate-count observation with the complete capped-execution law. -/

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Miller.WordLoop
open _root_.D5.S3.Arith.Miller.WordLoop
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Lax13.Ram

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ x => x) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (w n e k b : ℕ) (s : State),
    3 ≤ n → n < 2 ^ b → 2 * b ≤ w → e < 2 ^ w → k < 2 ^ w →
    Initialized n e k b s →
    let B := min n (16 * (b + 2) ^ 2) - 1
    let N := min n (16 * (b + 2) ^ 2) - 2
    let Q := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    ∃ T f, run w program T s = some f ∧ f.pc = 43 ∧ f.mem 2 = 0 ∧
      Outcome n e k 2 B f ∧ Frame s f ∧ T + 2 ≤ R.readout () () N * (Q + 10) + 11

private def seed : State where
  pc := 44
  mem := fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1
    else if i = 3 then 1 else if i = 4 then 2 else if i = 6 then 2
    else if i = 8 then 2 else if i = 9 then 1 else if i = 11 then 2
    else if i = 12 then 1 else if i = 13 then 1 else if i = 14 then 2 else 0
  inp := []
  out := []

set_option maxHeartbeats 1500000 in
-- Ten concrete prefixes rule out an exit before the cap block finishes.
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hs : Initialized 3 1 1 2 seed := by simp [Initialized, seed]
  obtain ⟨T, f, hf, hpc, _, _, _, hbound⟩ :=
    h 4 3 1 1 2 seed (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have hT : T ≤ 9 := by
    change T + 2 ≤ 0 * _ + 11 at hbound
    omega
  have hsmall : (run 4 program T seed).map State.pc ≠ some 43 := by
    interval_cases T <;> decide
  apply hsmall
  rw [hf]
  simpa using hpc

def family : Registration arena (type_of% @capped_loop_runs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@capped_loop_runs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@capped_loop_runs) (Realization signature) Type Unit where
  unitName := `D5.S3.Arith.Miller.WordLoop.capped_loop_runs.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordLoop.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := some ℕ
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Miller.WordLoop
