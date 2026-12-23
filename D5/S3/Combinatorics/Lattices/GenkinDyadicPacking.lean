/- GID: D5/S3/Combinatorics/Lattices/GenkinDyadicPacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Lattices/GenkinDyadicPacking
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: Uniform dyadic packing in an integer zero-sum lattice. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Explicit finite packing for the dyadic difference set in Genkin, §6. -/

namespace GenkinPacking

open scoped BigOperators

abbrev Coord (n : ℕ) := Fin n → ℤ

/-- The paper's zero-sum lattice. -/
def InA {n : ℕ} (x : Coord n) : Prop := ∑ i, x i = 0

/-- The one-sided coordinate criterion for the paper's difference set. -/
def InD {n : ℕ} (x : Coord n) : Prop :=
  InA x ∧ ((∀ i, -1 ≤ x i) ∨ (∀ i, x i ≤ 1))

/-- Membership in the union of the dyadic dilates of the difference set. -/
def InDyadicD {n : ℕ} (x : Coord n) : Prop :=
  ∃ (j : ℕ) (z : Coord n), InD z ∧ x = (2 : ℤ)^j • z

/-- Prepend the negative coordinate sum. -/
def lift {d : ℕ} (v : Coord d) : Coord (d + 1) :=
  Fin.cons (-(∑ i, v i)) v

private theorem lift_inA {d : ℕ} (v : Coord d) : InA (lift v) := by
  simp [InA, lift, Fin.sum_univ_succ]

private theorem lift_injective {d : ℕ} : Function.Injective (lift (d := d)) := by
  intro v w h
  funext i
  exact congrFun h i.succ

private theorem lift_sub_of_scale {d : ℕ} (v w z : Coord d) (a : ℤ)
    (h : ∀ i, v i - w i = a * z i) : lift v - lift w = a • lift z := by
  funext i
  refine Fin.cases ?_ (fun k => h k) i
  change -(∑ k, v k) - -(∑ k, w k) = a * -(∑ k, z k)
  have hs : (∑ k, v k) - (∑ k, w k) = a * (∑ k, z k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => h k)
  rw [mul_neg]
  omega

/-- It suffices to exhibit a scaled tail difference with a valid lift. -/
private theorem pair_of_scale {d : ℕ} (v w z : Coord d) (j : ℕ)
    (hz : InD (lift z)) (h : ∀ i, v i - w i = (2 : ℤ)^j * z i) :
    InDyadicD (lift v - lift w) :=
  ⟨j, lift z, hz, lift_sub_of_scale v w z _ h⟩

private theorem lift_inD_of_lower {d : ℕ} (z : Coord d)
    (ht : ∀ i, -1 ≤ z i) (hs : (∑ i, z i) ≤ 1) : InD (lift z) := by
  refine ⟨lift_inA z, Or.inl ?_⟩
  exact Fin.cases (by change -1 ≤ -(∑ i, z i); omega) ht

private theorem lift_inD_of_unit {d : ℕ} (z : Coord d)
    (ht : ∀ i, -1 ≤ z i ∧ z i ≤ 1) : InD (lift z) := by
  by_cases hs : (∑ i, z i) ≤ 1
  · exact lift_inD_of_lower z (fun i => (ht i).1) hs
  · refine ⟨lift_inA z, Or.inr ?_⟩
    exact Fin.cases (by change -(∑ i, z i) ≤ 1; omega) (fun i => (ht i).2)

private theorem neg_inD {n : ℕ} {z : Coord n} (hz : InD z) : InD (-z) := by
  refine ⟨?_, ?_⟩
  · simpa [InA, Finset.sum_neg_distrib] using hz.1
  · rcases hz.2 with h | h
    · exact Or.inr (fun i => by simpa using neg_le_neg (h i))
    · exact Or.inl (fun i => by simpa using neg_le_neg (h i))

private theorem flip_pair {n : ℕ} {x y : Coord n}
    (h : InDyadicD (x - y)) : InDyadicD (y - x) := by
  obtain ⟨j, z, hz, heq⟩ := h
  exact ⟨j, -z, neg_inD hz, by rw [← neg_sub, heq, smul_neg]⟩

private theorem zero_pair (d : ℕ) :
    InDyadicD (lift (0 : Coord d) - lift 0) :=
  pair_of_scale _ _ 0 0 (lift_inD_of_unit _ (by simp)) (by simp)

private theorem neg_pair {d : ℕ} {v w : Coord d}
    (h : InDyadicD (lift v - lift w)) : InDyadicD (lift (-v) - lift (-w)) := by
  obtain ⟨j, z, hz, heq⟩ := h
  refine ⟨j, -z, neg_inD hz, ?_⟩
  have hl (x : Coord d) : lift (-x) = -lift x := by
    funext i
    exact Fin.cases (by simp [lift, Finset.sum_neg_distrib]) (fun k => rfl) i
  rw [hl, hl, neg_sub_neg, ← neg_sub, heq, smul_neg]

private def bit (b : Bool) : ℤ := if b then 1 else 0

private def basis {d : ℕ} (i : Fin d) : Coord d := fun k => if k = i then 1 else 0

private def cube {d : ℕ} (s : Fin d → Bool) : Coord d := fun k => 2 * bit (s k) - 1

private def spike {d : ℕ} (i : Fin d) : Coord d := fun k => 4 * basis i k - 1

private theorem sum_basis {d : ℕ} (i : Fin d) : ∑ k, basis i k = 1 := by
  simp [basis]

private theorem cube_pair {d : ℕ} (s t : Fin d → Bool) :
    InDyadicD (lift (cube s) - lift (cube t)) := by
  refine pair_of_scale _ _ (fun k => bit (s k) - bit (t k)) 1
    (lift_inD_of_unit _ (fun k => ?_)) (fun k => by simp [cube]; ring)
  cases s k <;> cases t k <;> decide

private theorem cube_zero {d : ℕ} (s : Fin d → Bool) :
    InDyadicD (lift (cube s) - lift 0) := by
  refine pair_of_scale _ _ (cube s) 0 (lift_inD_of_unit _ (fun k => ?_))
    (fun k => by simp)
  cases hk : s k <;> norm_num [cube, bit, hk]

private theorem spike_zero {d : ℕ} (hd : 3 ≤ d) (i : Fin d) :
    InDyadicD (lift (spike i) - lift 0) := by
  refine pair_of_scale _ _ (spike i) 0 (lift_inD_of_lower _ (fun k => ?_) ?_)
    (fun k => by simp)
  · by_cases h : k = i <;> simp [spike, basis, h]
  · simp [spike, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_basis]
    omega

private theorem spike_pair {d : ℕ} (i j : Fin d) :
    InDyadicD (lift (spike i) - lift (spike j)) := by
  refine pair_of_scale _ _ (basis i - basis j) 2
    (lift_inD_of_unit _ (fun k => ?_)) (fun k => by simp [spike]; ring)
  simp only [Pi.sub_apply, basis]
  split <;> split <;> decide

private theorem spike_opposite {d : ℕ} (hd : 3 ≤ d) (i j : Fin d) :
    InDyadicD (lift (spike i) - lift (-spike j)) := by
  refine pair_of_scale _ _ (fun k => 2 * basis i k + 2 * basis j k - 1) 1
    (lift_inD_of_lower _ (fun k => ?_) ?_) (fun k => by simp [spike]; ring)
  · simp only [basis]
    split <;> split <;> decide
  · simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_basis]
    omega

private theorem spike_cube {d : ℕ} (i : Fin d) (s : Fin d → Bool) :
    InDyadicD (lift (spike i) - lift (cube s)) := by
  by_cases hs : ∃ k, s k = true
  · refine pair_of_scale _ _ (fun k => 2 * basis i k - bit (s k)) 1
      (lift_inD_of_lower _ (fun k => ?_) ?_) (fun k => by simp [spike, cube]; ring)
    · by_cases hi : k = i <;> cases s k <;> simp [basis, bit, hi]
    · obtain ⟨k, hk⟩ := hs
      have hsum : 1 ≤ ∑ l, bit (s l) := by
        have hle := Finset.single_le_sum (f := fun l => bit (s l))
          (fun l _ => by cases s l <;> simp [bit]) (Finset.mem_univ k)
        simpa [bit, hk] using hle
      simp [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_basis]
      omega
  · refine pair_of_scale _ _ (basis i) 2 (lift_inD_of_unit _ (fun k => ?_))
      (fun k => ?_)
    · by_cases hi : k = i <;> simp [basis, hi]
    · have hk : s k = false := by
        cases hk : s k
        · rfl
        · exact (hs ⟨k, hk⟩).elim
      simp [spike, cube, bit, hk]

private theorem cube_complement {d : ℕ} (s : Fin d → Bool) :
    cube (fun k => !(s k)) = -cube s := by
  funext k
  cases hk : s k <;> simp [cube, bit, hk]

private theorem neg_spike_cube {d : ℕ} (i : Fin d) (s : Fin d → Bool) :
    InDyadicD (lift (-spike i) - lift (cube s)) := by
  have h := neg_pair (spike_cube i (fun k => !(s k)))
  simpa only [cube_complement, neg_neg] using h

/-- A label for the origin, a cube corner, or a signed exceptional point. -/
abbrev Label (d : ℕ) := Option ((Fin d → Bool) ⊕ (Bool × Fin d))

private def tail {d : ℕ} : Label d → Coord d
  | none => 0
  | some (.inl s) => cube s
  | some (.inr (false, i)) => -spike i
  | some (.inr (true, i)) => spike i

/-- The explicit point at a given label. -/
def point {d : ℕ} (p : Label d) : Coord (d + 1) := lift (tail p)

private theorem point_inA {d : ℕ} (p : Label d) : InA (point p) := lift_inA _

private theorem point_difference {d : ℕ} (hd : 3 ≤ d) (p q : Label d) :
    InDyadicD (point p - point q) := by
  rcases p with _ | (s | ⟨_ | _, i⟩)
    <;> rcases q with _ | (t | ⟨_ | _, j⟩)
    <;> simp only [point, tail]
  · exact zero_pair d
  · exact flip_pair (cube_zero t)
  · exact flip_pair (show InDyadicD (lift (-spike j) - lift 0) by
      simpa only [neg_zero] using neg_pair (spike_zero hd j))
  · exact flip_pair (spike_zero hd j)
  · exact cube_zero s
  · exact cube_pair s t
  · exact flip_pair (neg_spike_cube j s)
  · exact flip_pair (spike_cube j s)
  · simpa only [neg_zero] using neg_pair (spike_zero hd i)
  · exact neg_spike_cube i t
  · exact neg_pair (spike_pair i j)
  · exact flip_pair (spike_opposite hd j i)
  · exact spike_zero hd i
  · exact spike_cube i t
  · exact spike_opposite hd i j
  · exact spike_pair i j

private theorem cube_injective {d : ℕ} : Function.Injective (cube (d := d)) := by
  intro s t h
  funext k
  have hk := congrFun h k
  cases hs : s k <;> cases ht : t k <;> simp_all [cube, bit]

private theorem tail_injective {d : ℕ} (hd : 3 ≤ d) : Function.Injective (tail (d := d)) := by
  let k : Fin d := ⟨0, by omega⟩
  intro p q h
  rcases p with _ | (s | ⟨_ | _, i⟩)
    <;> rcases q with _ | (t | ⟨_ | _, j⟩)
    <;> simp only [tail] at h
  · rfl
  · have hk := congrFun h k
    cases hb : t k <;> norm_num [cube, bit, hb] at hk
  · have hj := congrFun h j
    norm_num [spike, basis] at hj
  · have hj := congrFun h j
    norm_num [spike, basis] at hj
  · have hk := congrFun h k
    cases hb : s k <;> norm_num [cube, bit, hb] at hk
  · exact congrArg (fun f : Fin d → Bool => some (Sum.inl f)) (cube_injective h)
  · have hj := congrFun h j
    cases hb : s j <;> norm_num [spike, basis, cube, bit, hb] at hj
  · have hj := congrFun h j
    cases hb : s j <;> norm_num [spike, basis, cube, bit, hb] at hj
  · have hi := congrFun h i
    norm_num [spike, basis] at hi
  · have hi := congrFun h i
    cases hb : t i <;> norm_num [spike, basis, cube, bit, hb] at hi
  · have hi := congrFun h i
    by_cases hij : i = j
    · subst j
      rfl
    · norm_num [spike, basis, hij] at hi
  · have hi := congrFun h i
    by_cases hij : i = j <;> norm_num [spike, basis, hij] at hi
  · have hi := congrFun h i
    norm_num [spike, basis] at hi
  · have hi := congrFun h i
    cases hb : t i <;> norm_num [spike, basis, cube, bit, hb] at hi
  · have hi := congrFun h i
    by_cases hij : i = j <;> norm_num [spike, basis, hij] at hi
  · have hi := congrFun h i
    by_cases hij : i = j
    · subst j
      rfl
    · norm_num [spike, basis, hij] at hi

/-- Distinct labels give distinct points. -/
private theorem point_injective {d : ℕ} (hd : 3 ≤ d) : Function.Injective (point (d := d)) :=
  (lift_injective (d := d)).comp (tail_injective hd)

/-- The packing as a finite set of lattice vectors. -/
def packing (d : ℕ) (hd : 3 ≤ d) : Finset (Coord (d + 1)) :=
  Finset.univ.map ⟨point, point_injective hd⟩

private theorem mem_packing {d : ℕ} {hd : 3 ≤ d} {x : Coord (d + 1)} :
    x ∈ packing d hd ↔ ∃ p : Label d, point p = x := by
  simp [packing]

private theorem packing_difference {d : ℕ} {hd : 3 ≤ d} {x y : Coord (d + 1)}
    (hx : x ∈ packing d hd) (hy : y ∈ packing d hd) : InDyadicD (x - y) := by
  obtain ⟨p, rfl⟩ := mem_packing.mp hx
  obtain ⟨q, rfl⟩ := mem_packing.mp hy
  exact point_difference hd p q

private theorem packing_card {d : ℕ} (hd : 3 ≤ d) :
    (packing d hd).card = 1 + 2^d + 2*d := by
  simp [packing, Nat.add_left_comm, Nat.add_comm]

private theorem zero_mem_packing (d : ℕ) (hd : 3 ≤ d) : 0 ∈ packing d hd := by
  apply mem_packing.mpr
  refine ⟨none, ?_⟩
  funext i
  exact Fin.cases (by simp [point, tail, lift]) (fun k => rfl) i

private theorem point_box {d : ℕ} (hd : 3 ≤ d) (p : Label d) (i : Fin (d + 1)) :
    -(d : ℤ) ≤ point p i ∧ point p i ≤ (d : ℤ) := by
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast hd
  have lift_box (v : Coord d) (hv : ∀ k, -(d : ℤ) ≤ v k ∧ v k ≤ (d : ℤ))
      (hs : -(d : ℤ) ≤ ∑ k, v k) (ht : ∑ k, v k ≤ (d : ℤ)) :
      ∀ k, -(d : ℤ) ≤ lift v k ∧ lift v k ≤ (d : ℤ) :=
    Fin.cases (by change -(d : ℤ) ≤ -(∑ k, v k) ∧ -(∑ k, v k) ≤ (d : ℤ); omega) hv
  have cube_bounds (s : Fin d → Bool) (k : Fin d) :
      -1 ≤ cube s k ∧ cube s k ≤ 1 := by
    cases h : s k <;> norm_num [cube, bit, h]
  have spike_bounds (j k : Fin d) : -1 ≤ spike j k ∧ spike j k ≤ 3 := by
    by_cases h : k = j <;> norm_num [spike, basis, h]
  have spike_sum (j : Fin d) : ∑ k, spike j k = 4 - (d : ℤ) := by
    simp [spike, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_basis]
  rcases p with _ | (s | ⟨_ | _, j⟩)
  · exact lift_box 0 (by intro k; simp) (by simp) (by simp) i
  · apply lift_box (cube s) (fun k => by have := cube_bounds s k; omega) _ _ i
    · simpa using
        (Finset.sum_le_sum (s := Finset.univ) (fun k _ => (cube_bounds s k).1))
    · simpa using
        (Finset.sum_le_sum (s := Finset.univ) (fun k _ => (cube_bounds s k).2))
  · have hsum : (∑ k, (-spike j) k) = -(4 - (d : ℤ)) := by
      simp [Finset.sum_neg_distrib, spike_sum]
    apply lift_box (-spike j) _ (by rw [hsum]; omega) (by rw [hsum]; omega) i
    intro k
    change -(d : ℤ) ≤ -spike j k ∧ -spike j k ≤ (d : ℤ)
    have := spike_bounds j k
    omega
  · exact lift_box (spike j) (fun k => by have := spike_bounds j k; omega)
      (by rw [spike_sum]; omega) (by rw [spike_sum]; omega) i

/-- The explicit family in every ambient dimension at least four. -/
theorem packing_spec (d : ℕ) (hd : 3 ≤ d) :
    0 ∈ packing d hd ∧ (packing d hd).card = 1 + 2^d + 2*d ∧
      (∀ x ∈ packing d hd, InA x ∧ ∀ i, -(d : ℤ) ≤ x i ∧ x i ≤ (d : ℤ)) ∧
      (∀ x ∈ packing d hd, ∀ y ∈ packing d hd, InDyadicD (x - y)) := by
  refine ⟨zero_mem_packing d hd, packing_card hd, ?_, fun _ hx _ hy => packing_difference hx hy⟩
  intro x hx
  obtain ⟨p, rfl⟩ := mem_packing.mp hx
  exact ⟨point_inA p, point_box hd p⟩

/-- The six-coordinate witness answers the larger-box question in §6. -/
theorem larger_box_six :
    ∃ P : Finset (Coord 6), 0 ∈ P ∧ P.card = 43 ∧
      (∀ x ∈ P, InA x ∧ ∀ i, -5 ≤ x i ∧ x i ≤ 5) ∧
      (∀ x ∈ P, ∀ y ∈ P, InDyadicD (x - y)) := by
  refine ⟨packing 5 (by decide), ?_⟩
  simpa using packing_spec 5 (by decide)

end GenkinPacking
