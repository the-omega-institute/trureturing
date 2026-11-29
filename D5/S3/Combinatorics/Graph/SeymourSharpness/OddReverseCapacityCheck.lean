module
public import D5.S3.Combinatorics.Graph.SeymourSharpness.OddReverseCapacity

open Omega.Combinatorics.Graph.SeymourSharpness
open D5.S3.Combinatorics.Graph.SeymourSharpness

example (N h : ℕ) (hh : 1 ≤ h) (R : Fin N → Fin N → Prop)
    (ha : ∀ ⦃x y⦄, R x y → ¬ R y x)
    (hout : ∀ x, Nat.card {z // R x z} = 2 * h + 1)
    (hin : ∀ x, Nat.card {z // R z x} = 2 * h + 1)
    (v : Fin N)
    (hv : Nat.card {z // z ≠ v ∧ ¬ R z v ∧ ∃ y, R y v ∧ R z y} = h + 1) :
    ∃ s, R s v ∧ 2 * h + 1 <
      Nat.card {z // z ≠ s ∧ ¬ R s z ∧ ∃ y, R s y ∧ R y z} :=
  odd_reverse_capacity R ha h hh hout hin v hv

example : ∀ v : Fin 0, ∃ s : Fin 0, False := fun v => Fin.elim0 v

namespace OddReverseCapacityControls

example : Nonempty (Fin 10) := ⟨0⟩

def block (x : Fin 10) : ℕ :=
  if x.val < 3 then 0 else if x.val < 5 then 1 else if x.val < 8 then 2 else 3

def R (x y : Fin 10) : Prop :=
  block y = (block x + 1) % 4 ∨
  (block x = block y ∧ (block x = 0 ∨ block x = 2) ∧
    y.val % 5 = (x.val % 5 + 1) % 3)

instance : DecidableRel R := fun x y => by unfold R; infer_instance
instance : DecidableRel (Function.swap R) := fun x y => inferInstanceAs (Decidable (R y x))
instance : DecidableRel (ExactSecond R) := fun x z => by unfold ExactSecond; infer_instance
instance : DecidableRel (ExactSecond (Function.swap R)) :=
  fun x z => by unfold ExactSecond; infer_instance

example : ∀ x y, R x y → ¬ R y x := by decide
example : ∀ x, outDegree R x = 3 := by
  simp only [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
example : ∀ x, outDegree (Function.swap R) x = 3 := by
  simp only [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
example : secondDegree (Function.swap R) 3 = 2 := by
  simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
example : secondDegree R 0 = 4 ∧ secondDegree R 3 = 2 := by
  simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
example : R 0 3 ∧ 3 < secondDegree R 0 := by
  simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
example : ∀ s, R s 3 → secondDegree R s = 4 := by
  simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide
example : ∃ s, R s 3 ∧ 3 < secondDegree R s := by
  apply odd_reverse_capacity R (by decide) 1 (by decide) ?_ ?_ 3 ?_
  · simp only [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  · simp only [outDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  · simp only [secondDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
end OddReverseCapacityControls

#print axioms D5.S3.Combinatorics.Graph.SeymourSharpness.odd_reverse_capacity
#check @D5.S3.Combinatorics.Graph.SeymourSharpness.odd_reverse_capacity
