/- GID: D5/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges
   generality: G
   mirror-B: D5/B/S3/Combinatorics/RotationAvoidance/ArcherExactCountRanges
   mirror-E: none(waiver:exact-count-ranges)
   anchors: [mathlib/module/Mathlib.Order.Preorder.Finite]
   utility: none
   digest: Exact circular 1432 counts at decreasing pattern lengths 1, 2, and at least 5. -/

import D5.S3.Combinatorics.RotationAvoidance.ArcherCyclicTotalCount
import D5.S3.Combinatorics.RotationAvoidance.ArcherDecreasingCutoff
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ArcherCircular1432

/-- From length five onward, the decreasing condition leaves the circular count unchanged. -/
theorem count_eq_formula_ge_five (n k : ℕ) (hn : 0 < n) (hk : 5 ≤ k) :
    count n k = formula n k := by
  let e : {π : Equiv.Perm (Fin n) //
      IsSingleCycle π ∧ AvoidsDecreasing π k ∧ Avoids1432InEveryRotation π} ≃
      {π : Equiv.Perm (Fin n) // IsSingleCycle π ∧ Avoids1432InEveryRotation π} :=
    Equiv.subtypeEquivRight fun π => by
      constructor
      · rintro ⟨hcycle, _, havoid⟩
        exact ⟨hcycle, havoid⟩
      · rintro ⟨hcycle, havoid⟩
        exact ⟨hcycle, avoidsDecreasing_ge_five hcycle havoid hk, havoid⟩
  calc
    count n k = Nat.card {π : Equiv.Perm (Fin n) //
        IsSingleCycle π ∧ Avoids1432InEveryRotation π} := Nat.card_congr e
    _ = 2 ^ n + 1 - (2 * n + n.choose 3) := card_singleCycle_avoids1432 n hn
    _ = formula n k := by
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 5 := ⟨k - 5, (Nat.sub_add_cancel hk).symm⟩
      rfl

/-- Every permutation of positive size contains a decreasing pattern of length one. -/
theorem count_eq_formula_one (n : ℕ) (hn : 0 < n) : count n 1 = formula n 1 := by
  change Nat.card {π : Equiv.Perm (Fin n) //
    IsSingleCycle π ∧ AvoidsDecreasing π 1 ∧ Avoids1432InEveryRotation π} = 0
  refine @Nat.card_of_isEmpty _ ⟨?_⟩
  intro p
  have impossible {i j : Fin 1} (hij : i < j) : False :=
    hij.ne (Subsingleton.elim i j)
  exact p.property.2.1
    ⟨fun _ => ⟨0, hn⟩, fun _ _ hij => (impossible hij).elim,
      fun _ _ hij => (impossible hij).elim⟩

private theorem avoidsDecreasing_two_iff_eq_refl {n : ℕ} {π : Equiv.Perm (Fin n)} :
    AvoidsDecreasing π 2 ↔ π = Equiv.refl (Fin n) := by
  constructor
  · intro h
    have increasing : StrictMono (π : Fin n → Fin n) := by
      intro a b hab
      refine lt_of_le_of_ne ?_ (fun he => hab.ne (π.injective he))
      apply le_of_not_gt
      intro hba
      let positions : Fin 2 → Fin n := Fin.cons a (fun _ : Fin 1 => b)
      refine h ⟨positions, Fin.strictMono_iff_lt_succ.mpr ?_,
        Fin.strictAnti_iff_succ_lt.mpr ?_⟩
      · intro i
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact hab
      · intro i
        rw [Subsingleton.elim i (0 : Fin 1)]
        exact hba
    exact Equiv.ext fun i => increasing.apply_eq (x := i)
  · rintro rfl ⟨positions, hmono, hanti⟩
    have h01 : (0 : Fin 2) < 1 := by decide
    exact (hmono h01).not_gt (hanti h01)

private theorem isSingleCycle_refl_iff {n : ℕ} (hn : 0 < n) :
    IsSingleCycle (Equiv.refl (Fin n)) ↔ n = 1 := by
  constructor
  · intro hcycle
    by_contra hne
    have hn1 : 1 < n := by omega
    let a : Fin n := ⟨0, hn⟩
    let b : Fin n := ⟨1, hn1⟩
    obtain ⟨i, hi⟩ := hcycle a b
    change (id : Fin n → Fin n)^[i.val] a = b at hi
    rw [Function.iterate_id] at hi
    exact Nat.zero_ne_one (congrArg Fin.val hi)
  · rintro rfl
    intro x y
    exact ⟨0, Subsingleton.elim _ _⟩

/-- A decreasing-pair avoider contributes exactly when the identity has one label. -/
theorem count_eq_formula_two (n : ℕ) (hn : 0 < n) : count n 2 = formula n 2 := by
  change Nat.card {π : Equiv.Perm (Fin n) //
    IsSingleCycle π ∧ AvoidsDecreasing π 2 ∧ Avoids1432InEveryRotation π} =
      (if n = 1 then 1 else 0)
  by_cases h : n = 1
  · subst n
    rw [if_pos rfl]
    apply Nat.card_eq_one_iff_exists.mpr
    let identity := Equiv.refl (Fin 1)
    have hcycle : IsSingleCycle identity :=
      (isSingleCycle_refl_iff (n := 1) (by decide)).mpr rfl
    have hrotation : Avoids1432InEveryRotation identity := by
      intro _ a b _ _ hab _ _
      exact (hab.ne (Subsingleton.elim a b)).elim
    refine ⟨⟨identity, hcycle, avoidsDecreasing_two_iff_eq_refl.mpr rfl, hrotation⟩, ?_⟩
    intro p
    exact Subtype.ext (avoidsDecreasing_two_iff_eq_refl.mp p.property.2.1)
  · rw [if_neg h]
    refine @Nat.card_of_isEmpty _ ⟨?_⟩
    intro p
    have hπ : p.val = Equiv.refl (Fin n) :=
      avoidsDecreasing_two_iff_eq_refl.mp p.property.2.1
    have hcycle := p.property.1
    rw [hπ] at hcycle
    exact h ((isSingleCycle_refl_iff hn).mp hcycle)

end ArcherCircular1432
