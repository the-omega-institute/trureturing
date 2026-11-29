import D5.S3.Arith.Miller.WordInput
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Miller.WordInput

open _root_.D5.S3.Arith.Miller.WordInput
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
  Law R := ∀ (w n : ℕ), 3 ≤ n → 2 * ((n - 1).size + 1) ≤ w →
    let e := (n - 1).divMaxPow 2
    let k := padicValNat 2 (n - 1)
    let b := (n - 1).size + 1
    let B := min n (16 * (b + 2) ^ 2) - 1
    let N := min n (16 * (b + 2) ^ 2) - 2
    let Q := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    ∃ U f, run w program U (initState [n]) = some f ∧
      step w program f = none ∧ f.inp = [] ∧ f.out = [f.mem 10] ∧
      f.mem 12 = e ∧ f.mem 13 = k ∧
      _root_.D5.S3.Arith.Miller.WordLoop.Outcome n e k 2 B f ∧
      U ≤ R.readout () () (N * (Q + 10) + 4 * b + 19)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨U, f, hrun, hhalt, _, _, _, _, _, hbound⟩ := h 6 3 (by decide) (by decide)
  change U ≤ 0 at hbound
  have hU : U = 0 := by omega
  subst U
  have hf : initState [3] = f := Option.some.inj hrun
  subst f
  have hsome : (step 6 program (initState [3])).isSome = true := rfl
  rw [hhalt] at hsome
  contradiction

def family : Registration arena (type_of% @single_input_runs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@single_input_runs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@single_input_runs) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordInput.single_input_runs.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordInput.family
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
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Miller.WordInput
