import D5.S3.FiniteGroups.Partitions.MuhieOteraRussoBreadth
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.Fintype.Perm

/-! The group-order observation in the breadth bound. -/

set_option autoImplicit false

namespace Reg.D5.S3.FiniteGroups.Partitions.MuhieOteraRussoBreadth

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.FiniteGroups.MuhieOteraRussoBreadth

universe u

private abbrev Points := ULift.{u} (Fin 3)
private abbrev PointPerms := Equiv.Perm Points.{u}
private abbrev a : Points.{u} := ULift.up 0
private abbrev b : Points.{u} := ULift.up 1
private abbrev c : Points.{u} := ULift.up 2
private abbrev H : Subgroup PointPerms.{u} := MulAction.stabilizer PointPerms.{u} a

private theorem pointStabilizer : IsFrobeniusWithComplement PointPerms.{u} H := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hs : Equiv.swap b c ∈ H := by
      change Equiv.swap (b : Points.{u}) c a = a
      decide
    have hone := Subgroup.mem_bot.mp (heq ▸ hs)
    have h : Equiv.swap b c b = b := congrArg (fun g => g b) hone
    exact (by decide : Equiv.swap b c b ≠ b) h
  · intro heq
    have hs : Equiv.swap a b ∈ H := heq ▸ Subgroup.mem_top _
    change Equiv.swap a b a = a at hs
    exact (by decide : Equiv.swap a b a ≠ a) hs
  · have htwo : ∀ (x : PointPerms.{u}) (z : Points.{u}),
        z ≠ a → x a = a → x z = z → x = 1 := by decide
    intro g hg
    apply le_antisymm _ bot_le
    intro x hx
    rcases hx with ⟨hx, hxg⟩
    change x a = a at hx
    change ¬ g a = a at hg
    have hfix : x (g a) = g a := by
      change x ∈ H.map (MulAut.conj g) at hxg
      have hconj : MulAction.stabilizer PointPerms.{u} (g • a) = H.map (MulAut.conj g) :=
        MulAction.stabilizer_smul_eq_stabilizer_map_conj g a
      rw [← hconj] at hxg
      exact MulAction.mem_stabilizer_iff.mp hxg
    exact Subgroup.mem_bot.mpr (htwo x (g a) hg hx hfix)

noncomputable section

abbrev signature : Signature.{0, u + 1, 0, 0, 0} where
  Params := Unit
  State _ := Type u
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev arena : Arena.{0, u + 1, 0, 0, 0} where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [Group G] [Finite G],
    ((Nonempty (NontrivialSubgroupPartition G) ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p G) ∨
      (∃ p : ℕ, p.Prime ∧ ¬ IsPGroup p G ∧ hughesSubgroup G p ≠ ⊤) ∨
      (∃ H : Subgroup G, IsFrobeniusWithComplement G H)) →
      R.readout () () G ≤ globalBreadth G * (globalBreadth G + 1)

def actual : Realization signature.{u} :=
  realize signature.{u} (fun _ _ G => Nat.card G) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature.{u}
    (fun _ _ _ => globalBreadth PointPerms.{u} * (globalBreadth PointPerms.{u} + 1) + 1)
    (fun e => nomatch e)

private theorem rejectedLaw : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact Nat.not_succ_le_self _ (h (G := PointPerms.{u})
    (Or.inr (Or.inr ⟨H, pointStabilizer⟩)))

def cardinalFamily : Registration arena.{u}
    (type_of% (@card_le_globalBreadth_of_three_families.{u})) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation :=
    ⟨@card_le_globalBreadth_of_three_families.{u},
      rejected.{u}, rejectedLaw.{u}⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected.{u}, ?_, rfl, rejectedLaw.{u}⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), PUnit.{u + 1}, PointPerms.{u}, ?_⟩
    change Nat.card (PUnit.{u + 1}) ≠ Nat.card PointPerms.{u}
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

def cardinalSelection : Contract.SourceSelection where
  owner := `D5.S3.FiniteGroups.Partitions.MuhieOteraRussoBreadth
  definition := none
  coordinates := #[]
  readouts := #[
    { path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_le_globalBreadth_of_three_families.{u})
    (Realization signature.{u}) (Type (u + 1)) Unit := {
  unitName :=
    Lean.Name.str
      `D5.S3.FiniteGroups.MuhieOteraRussoBreadth.card_le_globalBreadth_of_three_families
      "__information_unit"
  realizationName := `Reg.D5.S3.FiniteGroups.Partitions.MuhieOteraRussoBreadth.cardinalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨cardinalFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ G => Nat.card G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some cardinalSelection
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.FiniteGroups.Partitions.MuhieOteraRussoBreadth
