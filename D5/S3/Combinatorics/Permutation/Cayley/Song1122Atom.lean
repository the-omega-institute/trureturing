/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122Atom
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122Atom
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The all-distinct stratum consists of permutations. -/

module

import D5.S3.Combinatorics.Permutation.Cayley.Song1122
public import Mathlib.Data.Nat.Factorial.Basic
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122
import Mathlib.Data.Fintype.Perm

namespace Song1122.Threshold

open D5.S3.Combinatorics.Permutation.Cayley.Song1122
open D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation

private theorem all_distinct_iff {n k : ℕ} (w : Fin n → Fin k) :
    distinctPrefix w = n ↔ Function.Injective w := by
  constructor
  · intro hp i j h
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (by
        have hlt := (repeat_iff w (le_refl n)).mp ⟨i, j, hij, j.isLt, h⟩
        omega)
    · rfl
    · exact (by
        have hlt := (repeat_iff w (le_refl n)).mp ⟨j, i, hji, i.isLt, h.symm⟩
        omega)
  · intro h
    apply le_antisymm (distinctPrefix_le w)
    apply Nat.le_of_not_gt
    intro hlt
    obtain ⟨i, j, hij, _, he⟩ := (repeat_iff w (le_refl n)).mpr hlt
    exact (ne_of_lt hij) (h he)

private theorem no_occurrence_of_injective {n k : ℕ} {w : Fin n → Fin k}
    (h : Function.Injective w) : ¬ Contains p1122.2.1 w := by
  rw [contains_iff]
  rintro ⟨a, b, c, d, hab, _, _, he, _, _⟩
  exact (ne_of_lt hab) (h he)

private def ofPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : WithPrefix n n :=
  ⟨⟨n, e, e.surjective, no_occurrence_of_injective e.injective⟩,
    (all_distinct_iff e).mpr e.injective⟩

private theorem rank_eq_length {n : ℕ} (w : WithPrefix n n) : w.1.1 = n := by
  apply le_antisymm
  · simpa using Fintype.card_le_of_surjective w.1.2.1 w.1.2.2.1
  · simpa using Fintype.card_le_of_injective w.1.2.1 ((all_distinct_iff _).mp w.2)

theorem all_distinct_count (n : ℕ) : count n n = n.factorial := by
  let e : Equiv.Perm (Fin n) ≃ WithPrefix n n := Equiv.ofBijective ofPerm (by
    constructor
    · intro u v he
      apply Equiv.ext
      intro i
      have eq := congrArg (fun x : WithPrefix n n => x.1) he
      have hw := eq_of_heq ((Sigma.ext_iff.mp eq).2)
      exact congrArg (fun f : AvoidRank n n => f.1 i) hw
    · rintro ⟨⟨k, w, hw, ha⟩, hd⟩
      have hk : k = n := rank_eq_length ⟨⟨k, w, hw, ha⟩, hd⟩
      subst k
      exact ⟨Equiv.ofBijective w ⟨(all_distinct_iff _).mp hd, hw⟩, rfl⟩)
  rw [count, Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]


end Song1122.Threshold
