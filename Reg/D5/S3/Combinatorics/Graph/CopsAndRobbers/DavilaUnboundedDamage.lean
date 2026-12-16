import D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ordinary-damage observation at the positivity condition in Davila's ratio theorem. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage

open _root_.D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage (result)
open _root_.D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaClawFreeRefutation (ClawFree)
open _root_.D5.S3.Combinatorics.Graph.Chordal.DavilaDamageRefutation
  (dmg zdmg CopStrategy ordinary damageNumber damaged mem_damaged play)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => SimpleGraph (Fin (n + 1))) (fun _ => ℕ)

local notation "damageReadout" =>
  realize signature (fun _ _ G => dmg G) (fun e => Empty.elim e)

private noncomputable def actual : Realization signature := damageReadout

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ B : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (hG : G.Connected),
    ClawFree G ∧ 0 < R.readout () n G ∧ B * dmg G < zdmg G hG ∧
      dmg G ≤ 3 ∧ zdmg G hG = n + 1 ∧ n + 1 = 5 * (B + 2)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, hpos, _⟩ := h 0
  exact (Nat.lt_irrefl 0) hpos

private theorem dmg_complete (n : ℕ) : dmg (⊤ : SimpleGraph (Fin (n + 1))) = 0 := by
  classical
  let G : SimpleGraph (Fin (n + 1)) := ⊤
  let C : CopStrategy (ordinary G) := ⟨0, fun _ p => ⟨p.robber, by
    by_cases h : p.pursuer = p.robber
    · exact Or.inl h
    · exact Or.inr ((SimpleGraph.top_adj _ _).mpr h)⟩⟩
  apply Nat.eq_zero_of_le_zero
  unfold dmg damageNumber
  refine Nat.find_min' _ ⟨C, fun R => ?_⟩
  have hdamaged : damaged C R = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨n, p, q, hp, hq, _⟩ := mem_damaged.mp hv
    obtain ⟨pos, past⟩ := p
    simp [play, hp, C] at hq
  rw [hdamaged, Finset.card_empty]

noncomputable def damageFamily : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro _
    obtain ⟨n, G, _, _, hpos, _⟩ := result 0
    refine ⟨n, G, (⊤ : SimpleGraph (Fin (n + 1))), fun he => ?_⟩
    change dmg G = dmg (⊤ : SimpleGraph (Fin (n + 1))) at he
    rw [he, dmg_complete] at hpos
    exact (Nat.lt_irrefl 0) hpos

noncomputable def damageRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@result) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``result "__information_unit"
  realizationName := ``damageFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨damageFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some damageReadout
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CopsAndRobbers.DavilaUnboundedDamage
