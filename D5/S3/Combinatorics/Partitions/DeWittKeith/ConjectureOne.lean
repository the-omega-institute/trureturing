/- GID: D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Both parities of the proposed rank and Dyson rank satisfy the exact numbered conjecture. -/

import D5.S3.Combinatorics.Partitions.DeWittKeith.NormParity
import D5.S3.Combinatorics.Partitions.DeWittKeith.DysonTransfer
import D5.S3.Combinatorics.Partitions.DeWittKeith.EvenRank

/-!
# DeWitt–Keith Conjecture 1

The unrefined total is checked on the four progressions of Keith (2017),
Theorem 1, and on the progression in his Theorem 5. The odd rank classes
then follow by subtracting the corresponding even classes from the total.
-/

namespace D5.S3.Combinatorics.Partitions.DeWittKeith

private theorem normRep_empty_of_mod_eight {M : ℕ} (hM : M % 8 = 7) :
    IsEmpty (NormRep M) := by
  refine ⟨fun x => ?_⟩
  let a := x.val.1
  let b := x.val.2
  have hw : a ^ 2 + 2 * b ^ 2 = M := x.property.2.2
  have test : ∀ i j : Fin 8,
      ((i.val * i.val) % 8 + 2 * ((j.val * j.val) % 8)) % 8 ≠ 7 := by decide
  apply test ⟨a % 8, Nat.mod_lt _ (by decide)⟩ ⟨b % 8, Nat.mod_lt _ (by decide)⟩
  change (((a % 8 * (a % 8)) % 8) + 2 * ((b % 8 * (b % 8)) % 8)) % 8 = 7
  rw [← Nat.mul_mod, ← Nat.mul_mod, ← pow_two, ← pow_two]
  calc
    _ = (a ^ 2 + 2 * b ^ 2) % 8 := by
      rw [Nat.add_mod (a ^ 2) (2 * b ^ 2), Nat.mul_mod 2 (b ^ 2)]
      omega
    _ = 7 := by rw [hw, hM]

private theorem normRep_empty_of_seven_mul {q : ℕ} (hq : q % 7 ≠ 0) :
    IsEmpty (NormRep (7 * q)) := by
  refine ⟨fun x => ?_⟩
  let a := x.val.1
  let b := x.val.2
  have hw : a ^ 2 + 2 * b ^ 2 = 7 * q := x.property.2.2
  have test : ∀ i j : Fin 7,
      ((i.val * i.val) % 7 + 2 * ((j.val * j.val) % 7)) % 7 = 0 →
        i.val = 0 ∧ j.val = 0 := by decide
  have hz : a % 7 = 0 ∧ b % 7 = 0 := by
    apply test ⟨a % 7, Nat.mod_lt _ (by decide)⟩ ⟨b % 7, Nat.mod_lt _ (by decide)⟩
    change (((a % 7 * (a % 7)) % 7) + 2 * ((b % 7 * (b % 7)) % 7)) % 7 = 0
    rw [← Nat.mul_mod, ← Nat.mul_mod, ← pow_two, ← pow_two]
    calc
      _ = (a ^ 2 + 2 * b ^ 2) % 7 := by
        rw [Nat.add_mod (a ^ 2) (2 * b ^ 2), Nat.mul_mod 2 (b ^ 2)]
        omega
      _ = 0 := by rw [hw, Nat.mul_mod_right]
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hz.1
  obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero hz.2
  have hfac : 7 * (7 * (u ^ 2 + 2 * v ^ 2)) = 7 * q := by
    calc
      _ = (7 * u) ^ 2 + 2 * (7 * v) ^ 2 := by ring
      _ = _ := by rw [← hu, ← hv, hw]
  exact hq (Nat.mod_eq_zero_of_dvd ⟨_, (Nat.eq_of_mul_eq_mul_left (by decide) hfac).symm⟩)

private theorem not_square_of_mod {q d r : ℕ} (hd : 0 < d) (hq : q % d = r)
    (hr : ∀ a : Fin d, a.val * a.val % d ≠ r) (a : ℕ) : a ^ 2 ≠ q := by
  intro he
  apply hr ⟨a % d, Nat.mod_lt _ hd⟩
  change (a % d * (a % d)) % d = r
  rw [← Nat.mul_mod, ← pow_two, he, hq]

private theorem normRep_even_of_three_mul {q : ℕ}
    (hq : q % 2 = 1) (h3 : q % 3 ≠ 0) (hns : ∀ a : ℕ, a ^ 2 ≠ q) :
    Nat.card (NormRep (3 * q)) % 2 = 0 := by
  rw [normRep_card_three_mul hq h3 hns, Nat.mul_mod_right]

private theorem normRep_card_halfWeight_even (p : Progression) (n : ℕ) :
    Nat.card (NormRep (p.halfWeight n)) % 2 = 0 := by
  cases p with
  | mod16 =>
    have : IsEmpty (NormRep (Progression.mod16.halfWeight n)) :=
      normRep_empty_of_mod_eight (by simp [Progression.halfWeight])
    rw [Nat.card_of_isEmpty, Nat.zero_mod]
  | mod36 =>
    apply normRep_even_of_three_mul (by omega) (by omega)
    exact not_square_of_mod (d := 3) (r := 2) (by decide) (by omega) (by decide)
  | mod72 =>
    apply normRep_even_of_three_mul (by omega) (by omega)
    exact not_square_of_mod (d := 4) (r := 3) (by decide) (by omega) (by decide)
  | mod196 =>
    have : IsEmpty (NormRep (Progression.mod196.halfWeight n)) :=
      normRep_empty_of_seven_mul (q := 14 * n + 5) (by omega)
    rw [Nat.card_of_isEmpty, Nat.zero_mod]
  | mod252 =>
    apply normRep_even_of_three_mul (by omega) (by omega)
    exact not_square_of_mod (d := 7) (r := 5) (by decide) (by omega) (by decide)

/-- Keith's five total congruences, uniformly for every natural parameter. -/
theorem Progression.total_mod_four (p : Progression) (n : ℕ) :
    Fintype.card (AtWeight (p.weight n)) % 4 = 0 := by
  rw [p.weight_eq_twice_halfWeight]
  apply total_mod_four_of_normRep (p.halfWeight_odd n) (normRep_card_halfWeight_even p n)
  exact p.weight_eq_twice_halfWeight n ▸ p.rankTwo_even_mod_four n

/-- The unrefined total congruences suffice for the full numbered conjecture. -/
theorem conjectureOne_of_total
    (hTotal : ∀ (p : Progression) (n : ℕ), Fintype.card (AtWeight (p.weight n)) % 4 = 0) :
    ConjectureOne :=
  conjectureOne_of_counts (fun p n => by
    have hodd := p.halfWeight_odd n
    apply rankTwo_even_count_mod_four
    rw [p.weight_eq_twice_halfWeight]
    omega) (fun p n _ => p.dyson_even_transfer n) hTotal


/-- The full numbered conjecture in DeWitt–Keith, arXiv:2507.13566v1. -/
theorem conjectureOne : ConjectureOne :=
  conjectureOne_of_total Progression.total_mod_four

end D5.S3.Combinatorics.Partitions.DeWittKeith
