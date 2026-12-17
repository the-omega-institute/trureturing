import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions

open _root_.EqualIndegreeParity _root_.EqualIndegreeParity.OddComposition
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private def oddCompositionOfBlocks {m : ℕ} (blocks : List ℕ) (hsum : blocks.sum = m)
    (hodd : ∀ a ∈ blocks, a % 2 = 1) : OddComposition m :=
  ⟨⟨blocks, fun ha => by have := hodd _ ha; omega, hsum⟩, hodd⟩

private def comp1 : OddComposition 1 := oddCompositionOfBlocks [1] rfl (by simp)
private def comp13 : OddComposition 4 := oddCompositionOfBlocks [1, 3] rfl (by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> decide)
private def comp1111 : OddComposition 4 := oddCompositionOfBlocks [1, 1, 1, 1] rfl (by simp)

namespace fib_le_card_of_mem

private def fullFamily : Finset (Finset (Fin 2)) := Finset.univ

private def smallFamily : Finset (Finset (Fin 2)) := fullFamily.erase ∅

private theorem mem_smallFamily (c : OddComposition 1) : c.boundaries ∈ smallFamily := by
  have hz : (0 : Fin 2) ∈ c.boundaries := c.val.toCompositionAsSet.zero_mem
  have hn : c.boundaries ≠ ∅ := Finset.ne_empty_of_mem hz
  exact Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun m => Finset (Finset (Fin (m + 1)))) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ family => family.card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (family : Finset (Finset (Fin (m + 1))))
      (_hmem : ∀ c : OddComposition m, c.boundaries ∈ family),
    Nat.fib m ≤ R.readout () m family

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h (m := 1) smallFamily mem_smallFamily
  change Nat.fib 1 ≤ 0 at impossible
  exact (by decide : ¬ Nat.fib 1 ≤ 0) impossible

def registration : Registration arena (type_of% (@_root_.EqualIndegreeParity.OddComposition.fib_le_card_of_mem)) := by
  refine {
    actual := actual
    bridge := Iff.rfl
    variation := ⟨@_root_.EqualIndegreeParity.OddComposition.fib_le_card_of_mem, rejected, rejected_fails⟩
    sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
    dependence := ?_ }
  intro i
  cases i
  refine ⟨(1 : ℕ), smallFamily, fullFamily, ?_⟩
  change smallFamily.card ≠ fullFamily.card
  decide

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.EqualIndegreeParity.OddComposition.fib_le_card_of_mem)
      (type_of% (realize signature (fun _ _ family => family.card) (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str `EqualIndegreeParity.OddComposition.fib_le_card_of_mem "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions.fib_le_card_of_mem.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ family => family.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `relaxedAutoImplicit, value := .bool false }] }

end fib_le_card_of_mem

namespace boundaries_card_odd

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ OddComposition (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ c => c.boundaries.card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (c : OddComposition m) (_hm : m % 2 = 0),
    R.readout () m c % 2 = 1

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h comp13 (by decide)
  change 0 = 1 at impossible
  exact Nat.zero_ne_one impossible

def registration : Registration arena (type_of% (@_root_.EqualIndegreeParity.OddComposition.boundaries_card_odd)) := by
  refine {
    actual := actual
    bridge := Iff.rfl
    variation := ⟨@_root_.EqualIndegreeParity.OddComposition.boundaries_card_odd, rejected, rejected_fails⟩
    sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
    dependence := ?_ }
  intro i
  cases i
  refine ⟨(4 : ℕ), comp13, comp1111, ?_⟩
  change comp13.boundaries.card ≠ comp1111.boundaries.card
  decide

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.EqualIndegreeParity.OddComposition.boundaries_card_odd)
      (type_of% (realize signature (fun _ _ c => c.boundaries.card) (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str `EqualIndegreeParity.OddComposition.boundaries_card_odd "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions.boundaries_card_odd.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => c.boundaries.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `relaxedAutoImplicit, value := .bool false }] }

end boundaries_card_odd

namespace orderEmbOfFin_mod_two

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ((m : ℕ) × OddComposition m) (fun p => Fin p.2.boundaries.card) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p i => (p.2.boundaries.orderEmbOfFin rfl i).val) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {m : ℕ} (c : OddComposition m) (i : Fin c.boundaries.card),
    R.readout () ⟨m, c⟩ i % 2 = i.val % 2

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h comp1 (⟨1, by decide⟩ : Fin comp1.boundaries.card)
  change 0 = 1 at impossible
  exact Nat.zero_ne_one impossible

def registration : Registration arena (type_of% (@_root_.EqualIndegreeParity.OddComposition.orderEmbOfFin_mod_two)) := by
  refine {
    actual := actual
    bridge := Iff.rfl
    variation := ⟨@_root_.EqualIndegreeParity.OddComposition.orderEmbOfFin_mod_two, rejected, rejected_fails⟩
    sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
    dependence := ?_ }
  intro i
  cases i
  let x : Fin comp1.boundaries.card := ⟨0, by decide⟩
  let y : Fin comp1.boundaries.card := ⟨1, by decide⟩
  let emb := comp1.boundaries.orderEmbOfFin rfl
  refine ⟨⟨1, comp1⟩, x, y, ?_⟩
  change (emb x).val ≠ (emb y).val
  intro heq
  have hxy := emb.injective (Fin.ext heq)
  exact (by decide : x ≠ y) hxy

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.EqualIndegreeParity.OddComposition.orderEmbOfFin_mod_two)
      (type_of% (realize signature (fun _ p i => (p.2.boundaries.orderEmbOfFin rfl i).val) (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str `EqualIndegreeParity.OddComposition.orderEmbOfFin_mod_two "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions.orderEmbOfFin_mod_two.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => (p.2.boundaries.orderEmbOfFin rfl i).val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `relaxedAutoImplicit, value := .bool false }] }

end orderEmbOfFin_mod_two

end
end Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.OddCompositions
