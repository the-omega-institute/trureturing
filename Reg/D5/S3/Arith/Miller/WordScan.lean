import D5.S3.Arith.Miller.WordScan
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Arith.Miller.WordScan
open _root_.D5.S3.Arith.Miller.WordScan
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
    (w n e y x t k : ℕ) (s : State),
    2 ≤ n → e < 2 ^ w → y < n → x < n → 2 * n.size ≤ w →
    _root_.D5.S3.Arith.Miller.WordPower.Ready n e y x s →
    t < 2 ^ w → k ≤ 2 ^ w → s.mem 8 = t → s.mem 9 = k →
    let v := y * (R.readout () () x) ^ e % n
    let h := firstHit n t k v
    let d := h.getD (k - 1)
    ∃ f, run w (front ++ _root_.D5.S3.Arith.Miller.WordPower.code ++ code ++ tail)
        (9 * e.size + 4 * e.bits.count true + 1 + scanCost k h) s = some f ∧
      f.pc = 35 ∧ f.mem 2 = 0 ∧ f.mem 10 = h.isSome.toNat ∧
      (f.mem 10 = 1 ↔ ∃ j < k, v ^ (2 ^ j) % n = t) ∧
      f.mem 3 = v ^ (2 ^ d) % n ∧
      f.mem 9 = (if h.isSome then k - d else 0) ∧ Frame s f ∧
      (∀ j, h = some j ↔ j < k ∧ v ^ (2 ^ j) % n = t ∧
        ∀ i < j, v ^ (2 ^ i) % n ≠ t)

private def seed : State where
  pc := 7
  mem := fun i => if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 1
    else if i = 3 then 1 else if i = 4 then 2 else if i = 6 then 2
    else if i = 8 then 2 else if i = 9 then 1 else 0
  inp := []
  out := []

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let front : Program := List.replicate 7 .halt
  have hp : front.length = 7 := by simp [front]
  have hs : _root_.D5.S3.Arith.Miller.WordPower.Ready 3 1 1 2 seed := by
    simp [_root_.D5.S3.Arith.Miller.WordPower.Ready, seed]
  have h8 : seed.mem 8 = 2 := by simp [seed]
  have h9 : seed.mem 9 = 1 := by simp [seed]
  obtain ⟨f, hf, _, _, hfalse, _⟩ := h front [] hp 4 3 1 1 2 2 1 seed
    (by decide) (by decide) (by decide) (by decide) (by decide) hs
    (by decide) (by decide) h8 h9
  obtain ⟨g, hg, _, _, htrue, _⟩ := power_scan_runs front [] hp 4 3 1 1 2 2 1 seed
    (by decide) (by decide) (by decide) (by decide) (by decide) hs
    (by decide) (by decide) h8 h9
  change run 4 (front ++ _root_.D5.S3.Arith.Miller.WordPower.code ++ code ++ []) 22 seed = some f at hf
  change run 4 (front ++ _root_.D5.S3.Arith.Miller.WordPower.code ++ code ++ []) 22 seed = some g at hg
  have hfg : f = g := Option.some.inj (hf.symm.trans hg)
  subst g
  change f.mem 10 = 0 at hfalse
  change f.mem 10 = 1 at htrue
  omega

def family : Registration arena (type_of% @power_scan_runs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_scan_runs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_scan_runs) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordScan.power_scan_runs.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordScan.family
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

namespace Test

def arena : Arena where
  signature := signature
  Law R := ∀ (front tail : Program) (_hp : front.length = 7)
    (w n e x k : ℕ) (s : State),
    2 ≤ n → e < 2 ^ w → x < n → 2 * n.size ≤ w →
    _root_.D5.S3.Arith.Miller.WordPower.Ready n e 1 x s →
    k ≤ 2 ^ w → s.mem 8 = n - 1 → s.mem 9 = k →
    let v := (R.readout () () x) ^ e % n
    let h := firstHit n (n - 1) k v
    let T := 9 * e.size + 4 * e.bits.count true + 1 +
      (if v = 1 then 4 else 2 + scanCost k h)
    ∃ f, run w (front ++ testCode ++ tail) T s = some f ∧
      f.pc = 39 ∧ f.mem 2 = 0 ∧
      f.mem 10 = (if v = 1 then 1 else h.isSome.toNat) ∧
      (f.mem 10 = 1 ↔ v = 1 ∨ ∃ j < k, v ^ (2 ^ j) % n = n - 1) ∧
      Frame s f ∧ T ≤ 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let front : Program := List.replicate 7 .halt
  have hp : front.length = 7 := by simp [front]
  have hs : _root_.D5.S3.Arith.Miller.WordPower.Ready 3 1 1 2 seed := by
    simp [_root_.D5.S3.Arith.Miller.WordPower.Ready, seed]
  have h8 : seed.mem 8 = 3 - 1 := by simp [seed]
  have h9 : seed.mem 9 = 1 := by simp [seed]
  obtain ⟨f, hf, _, _, hfalse, _⟩ := h front [] hp 4 3 1 2 1 seed
    (by decide) (by decide) (by decide) (by decide) hs (by decide) h8 h9
  obtain ⟨g, hg, _, _, htrue, _⟩ := power_test_runs front [] hp 4 3 1 2 1 seed
    (by decide) (by decide) (by decide) (by decide) hs (by decide) h8 h9
  change run 4 (front ++ testCode ++ []) 24 seed = some f at hf
  change run 4 (front ++ testCode ++ []) 24 seed = some g at hg
  have hfg : f = g := Option.some.inj (hf.symm.trans hg)
  subst g
  change f.mem 10 = 0 at hfalse
  change f.mem 10 = 1 at htrue
  omega

def family : Registration arena (type_of% @power_test_runs) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_test_runs, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), (0 : ℕ), (1 : ℕ), ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_test_runs) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Miller.WordScan.power_test_runs.__information_unit
  realizationName := `Reg.D5.S3.Arith.Miller.WordScan.Test.family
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

end Test

end Reg.D5.S3.Arith.Miller.WordScan
