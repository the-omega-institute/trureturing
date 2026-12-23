import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Data.List.Permutation
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence

/-! The left avoidance count is the observation in the Wilf equality. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence

noncomputable section

private theorem finiteAvoiders (n : Nat) (b : Bool) : Finite (Avoiders n b) := by
  let toPermutations (p : Avoiders n b) :
      {q : List Nat // q ∈ (List.range' 1 n).permutations} :=
    ⟨p.val, List.mem_permutations.mpr p.property.1⟩
  apply Finite.of_injective toPermutations
  intro p q h
  have hval := congrArg (fun a => a.val) h
  exact Subtype.ext hval

private theorem card_empty (b : Bool) : Nat.card (Avoiders 0 b) = 1 := by
  let : Nonempty (Avoiders 0 b) := ⟨⟨[], List.Perm.nil, by
    intro i j hij hj
    simp at hj⟩⟩
  let : Subsingleton (Avoiders 0 b) := ⟨fun p q => Subtype.ext <|
    (List.perm_nil.mp p.property.1).trans (List.perm_nil.mp q.property.1).symm⟩
  exact Nat.card_unique

private theorem one_lt_card_two : 1 < Nat.card (Avoiders 2 false) := by
  let := finiteAvoiders 2 false
  let p : Avoiders 2 false := ⟨[1, 2], List.Perm.refl _, by
    intro i j hij hj
    change j + 1 < 2 at hj
    omega⟩
  let q : Avoiders 2 false := ⟨[2, 1], List.Perm.swap 1 2 [], by
    intro i j hij hj
    change j + 1 < 2 at hj
    omega⟩
  let f : Bool → Avoiders 2 false := fun b => if b then p else q
  have hpq : p ≠ q := fun h =>
    (by decide : [1, 2] ≠ [2, 1]).elim (congrArg Subtype.val h)
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f, Ne.symm hpq]
  have hle : 2 ≤ Nat.card (Avoiders 2 false) := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f hf
  exact hle

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ _ n => Nat.card (Avoiders n false)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : Nat, r.readout () () n = Nat.card (Avoiders n true)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 : 0 = Nat.card (Avoiders 0 true) := h 0
  rw [card_empty] at h0
  exact Nat.zero_ne_one h0

def family : Registration arena (type_of% @result) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), 0, 2, ?_⟩
    change Nat.card (Avoiders 0 false) ≠ Nat.card (Avoiders 2 false)
    rw [card_empty]
    exact Nat.ne_of_lt one_lt_card_two

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@result) (Realization signature) Type Unit where
  unitName :=
    `D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ n => Nat.card (Avoiders n false)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence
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

end

end Reg.D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence
