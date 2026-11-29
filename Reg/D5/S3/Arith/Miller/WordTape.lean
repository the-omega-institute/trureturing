import D5.S3.Arith.Miller.WordTape
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Miller.WordTape

open _root_.D5.S3.Arith.Miller.WordTape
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
  Law R := ∀ (w n e k b : ℕ),
    3 ≤ n → n < 2 ^ b → 2 * b ≤ w → e < 2 ^ w → k < 2 ^ w →
    let B := min n (16 * (b + 2) ^ 2) - 1
    let N := min n (16 * (b + 2) ^ 2) - 2
    let Q := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    ∃ U f, run w program U (initState [n, e, k, b]) = some f ∧
      step w program f = none ∧ f.inp = [] ∧ f.out = [f.mem 10] ∧
      _root_.D5.S3.Arith.Miller.WordLoop.Outcome n e k 2 B f ∧
      U ≤ R.readout () () (N * (Q + 10) + 24)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨U, f, hrun, hhalt, _, _, _, hbound⟩ := h 4 3 1 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change U ≤ 0 at hbound
  have hU : U = 0 := by omega
  subst U
  have hf : initState [3, 1, 1, 2] = f := Option.some.inj hrun
  subst f
  have hsome : (step 4 program (initState [3, 1, 1, 2])).isSome = true := rfl
  rw [hhalt] at hsome
  contradiction

def family : Registration arena (type_of% @tape_runs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tape_runs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@tape_runs) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordTape.tape_runs.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordTape.family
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

end Reg.D5.S3.Arith.Miller.WordTape

namespace Reg.D5.S3.Arith.Miller.WordTape.Relocation

open _root_.D5.S3.Arith.Miller.WordTape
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
  Law R := ∀ (w c exitPc t : ℕ) (front p tail : Program)
    (_hc : front.length = c) (s f : State), run w p t s = some f →
      run w (front ++ p.map (relocate c exitPc) ++ tail) t (lift c s) =
        some (lift (R.readout () () c) f)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 1 1 0 0 [.halt] [] [] rfl (initState []) (initState []) rfl
  change some (lift 1 (initState [])) = some (lift 0 (initState [])) at hz
  have hpc := congrArg State.pc (Option.some.inj hz)
  norm_num [lift, initState] at hpc

def family : Registration arena (type_of% @run_relocate_success) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_relocate_success, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_relocate_success) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordTape.run_relocate_success.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordTape.Relocation.family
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

end Reg.D5.S3.Arith.Miller.WordTape.Relocation
