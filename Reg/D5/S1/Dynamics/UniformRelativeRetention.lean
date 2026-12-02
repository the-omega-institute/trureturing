import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.NormNum
import D5.S1.Dynamics.UniformRelativeRetention

/-! The full source telescope is retained in the law. The observed scalar is the
actual terminal height. Raw occurrence selection requires compiled source evidence. -/

noncomputable section

namespace Reg.D5.S1.Dynamics.UniformRelativeRetention

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S1.Dynamics.UniformRelativeRetention

def signature : DependentFamily.Signature where
  Params := Unit
  State := fun _ => ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ x => x) (fun a => Empty.elim a)

def arena : DependentFamily.Arena where
  signature := signature
  Law r := ∀  {a q tau K : ℝ} {H t : ℕ → ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hq1 : q < 1) (htau : tau ≤ 1) (hK : 0 ≤ K)
    (hH : ∀ n, 0 < H n) (hlower : ∀ n, a * H n ≤ H (n + 1))
    (hcontract : ∀ n, tau ≤ t n → 1 - t (n + 1) ≤ q * (1 - t n))
    (hloss : ∀ n, tau ≤ t n → H n - H (n + 1) ≤ K * Real.sqrt (1 - t n) * H n)
    (ht0 : tau ≤ t 0) (n : ℕ),
    H 0 * Real.exp (-K * Real.sqrt (1 - tau) / (a * (1 - Real.sqrt q))) ≤ r.readout () () (H n)

abbrev sourceScope := type_of% (@tail_lower)

private theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def rejected : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => (-1 : ℝ)) (fun a => Empty.elim a)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hend := h (a := 1) (q := 0) (tau := 1) (K := 0)
    (H := fun _ => 1) (t := fun _ => 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro n; norm_num) (by intro n; norm_num)
    (by intro n ht; norm_num) (by intro n ht; norm_num) (by norm_num) 0
  norm_num [rejected, DependentFamily.realize] at hend

def familyRegistration : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@tail_lower), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hji
      exact False.elim (hji (@Subsingleton.elim Unit _ j i))
    · intro a
      exact Empty.elim a
  dependence := by
    intro i
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    change (0 : ℝ) ≠ 1
    norm_num

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@tail_lower) (DependentFamily.Realization signature) Unit Unit where
  unitName := .str `D5.S1.Dynamics.UniformRelativeRetention.tail_lower "__information_unit"
  realizationName := `Reg.D5.S1.Dynamics.UniformRelativeRetention.familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .evidence ⟨(show True from trivial)⟩ trivial
  readout := some (DependentFamily.realize signature
    (fun _ _ x => x) (fun a => Empty.elim a))
  variation := .evidence ⟨(show True from trivial)⟩ trivial
  sensitivity := .evidence ⟨(show True from trivial)⟩ trivial
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms familyRegistration

end Reg.D5.S1.Dynamics.UniformRelativeRetention
