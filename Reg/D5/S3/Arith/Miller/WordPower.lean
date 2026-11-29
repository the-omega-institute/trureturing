import D5.S3.Arith.Miller.WordPower
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Miller.WordPower
open _root_.D5.S3.Arith.Miller.WordPower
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
  Law R := ∀ (front tail : Program) (_hp : front.length = 7)
    (w n e y x : ℕ) (s : State),
    2 ≤ n → e < 2 ^ w → y < n → x < n → 2 * n.size ≤ w → Ready n e y x s →
      ∃ f, run w (front ++ code ++ tail) (9 * e.size + 4 * e.bits.count true + 1) s = some f ∧
        f.pc = 20 ∧ f.mem 2 = 0 ∧ f.mem 3 = y * (R.readout () () x) ^ e % n ∧ Frame s f

private def seed : State where
  pc := 7
  mem := fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1
    else if i = 3 then 1 else if i = 4 then 2 else if i = 6 then 2 else 0
  inp := []
  out := []

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let front : Program := List.replicate 7 .halt
  have hp : front.length = 7 := by simp [front]
  have hs : Ready 3 1 1 2 seed := by simp [Ready, seed]
  obtain ⟨f, hf, _, _, hval, _⟩ := h front [] hp 4 3 1 1 2 seed
    (by decide) (by decide) (by decide) (by decide) (by decide) hs
  obtain ⟨g, hg, _, _, hgood, _⟩ := block_runs front [] hp 4 3 1 1 2 seed
    (by decide) (by decide) (by decide) (by decide) (by decide) hs
  have hfg : f = g := Option.some.inj (hf.symm.trans hg)
  subst g
  change f.mem 3 = 0 at hval
  change f.mem 3 = 2 at hgood
  omega

def family : Registration arena (type_of% @block_runs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@block_runs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_runs) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordPower.block_runs.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordPower.family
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

end Reg.D5.S3.Arith.Miller.WordPower


noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Miller.WordPower.RunAdd
open _root_.D5.S3.Arith.Miller.WordPower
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
  Law R := ∀ (w : ℕ) (p : Program) (a b : ℕ) (s : State),
    run w p (a + b) s = (run w p a s).bind (run w p (R.readout () () b))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 1 [.jump 1] 0 1 (initState [])
  change run 1 [.jump 1] 1 (initState []) = some (initState []) at hz
  have hpc := congrArg (fun o => o.map State.pc) hz
  norm_num [run, step, Instr.effect, initState] at hpc

def family : Registration arena (type_of% @run_add) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_add, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_add) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordPower.run_add.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordPower.RunAdd.family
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

end Reg.D5.S3.Arith.Miller.WordPower.RunAdd
