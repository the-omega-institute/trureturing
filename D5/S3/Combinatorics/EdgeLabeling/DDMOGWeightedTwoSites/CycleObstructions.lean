/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites/CycleObstructions
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   digest: Neither seven-vertex cycle support realizes the forced two-site sign profile. -/

import Mathlib.Data.List.Permutation
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.LowArcs
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum

/-! Use integer coefficients for the weights, with a single signed nonzero scale.
The finite certificates concern only the order of these coefficients. The label
equations and the two-site obstruction hold over unrestricted integer labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions

open Finset Equiv.Perm

/-- The multiset of normalized coefficients forced by the two occupied sites. -/
private def profile : List ℤ := [2, 2, -2, 1, -1, -1, -1]

/-- Successor coordinates for the seven-cycle and the triangle with a square. -/
private def next (split : Bool) : Fin 7 → Fin 7 :=
  if split then ![1, 2, 0, 4, 5, 6, 3] else ![1, 2, 3, 4, 5, 6, 0]

/-- Predecessor coordinates for the same two supports. -/
private def prev (split : Bool) : Fin 7 → Fin 7 :=
  if split then ![2, 0, 1, 6, 3, 4, 5] else ![6, 0, 1, 2, 3, 4, 5]

private def triangle (i : Fin 3) : Fin 7 := i.castLE (by decide)

private def square (j : Fin 4) : Fin 7 := j.natAdd 3

private def walk : Fin 7 → Fin 7 := ![0, 2, 4, 6, 1, 3, 5]

private theorem walk_injective : Function.Injective walk := by decide +kernel

-- The weights on the intermediate vertices along the walk telescope.
private def offsets (r : Fin 7 → ℤ) : Fin 7 → ℤ :=
  let a := r 1
  let b := a + r 3
  let c := b + r 5
  let d := c + r 0
  let e := d + r 2
  ![0, a, b, c, d, e, e + r 4]

private def coefficients (xs : List ℤ) (i : Fin 7) : ℤ := xs[i.val]?.getD 0

private theorem coefficients_ofFn (r : Fin 7 → ℤ) : coefficients (List.ofFn r) = r := by
  funext i
  fin_cases i <;> rfl

-- Each cyclic ordering has a repeated prefix sum in step-two order.
private theorem repeated_offset :
    profile.permutations'.all (fun xs =>
      !(decide (List.ofFn (offsets (coefficients xs))).Nodup)) = true := by
  decide +kernel

private theorem seven_cycle_false (f r : Fin 7 → ℤ) (d : ℤ)
    (hperm : (List.ofFn r).Perm profile) (hinj : Function.Injective f)
    (hw : ∀ i, f (prev false i) - f (next false i) = d * r i) : False := by
  have hno := List.all_eq_true.mp repeated_offset _
    (List.mem_permutations'.mpr hperm)
  rw [coefficients_ofFn] at hno
  have hoff (i : Fin 7) : f (walk i) = f 0 - d * offsets r i := by
    have h1 := hw 1
    have h3 := hw 3
    have h5 := hw 5
    have h0 := hw 0
    have h2 := hw 2
    have h4 := hw 4
    simp [next, prev] at h1 h3 h5 h0 h2 h4
    fin_cases i <;>
      simp [walk, offsets, mul_add] <;> omega
  have hi : Function.Injective (offsets r) := by
    intro i j hij
    apply walk_injective
    apply hinj
    rw [hoff, hoff, hij]
  rw [decide_eq_true (List.nodup_ofFn.mpr hi)] at hno
  contradiction

private def squarePattern (r : Fin 7 → ℤ) : Prop :=
  ∃ (i : Fin 3) (j : Fin 4), r (triangle i) = 2 ∧ r (square j) = 2 ∧
    r (square (j + 2)) = -2 ∧ |r (square (j + 1))| = 1

private instance (r : Fin 7 → ℤ) : Decidable (squarePattern r) :=
  inferInstanceAs (Decidable (∃ (i : Fin 3) (j : Fin 4),
    r (triangle i) = 2 ∧ r (square j) = 2 ∧ r (square (j + 2)) = -2 ∧
      |r (square (j + 1))| = 1))

-- The triangle weights sum to zero, and opposite square weights cancel.
private theorem triangle_square_pattern :
    profile.permutations'.all (fun xs =>
      let r := coefficients xs
      decide ((r 0 + r 1 + r 2 = 0 ∧ r 3 + r 5 = 0 ∧ r 4 + r 6 = 0) →
        squarePattern r)) = true := by
  decide +kernel

private theorem count_ofFn (r : Fin 7 → ℤ) (c : ℤ) :
    (univ.filter (fun i => r i = c)).card = (List.ofFn r).count c := by
  rw [← List.toFinset_finRange 7, (List.nodup_finRange 7).card_eq_countP,
    List.ofFn_eq_map, List.count, List.countP_map]
  congr 1

private theorem profile_count (r : Fin 7 → ℤ) (c : ℤ)
    (hperm : (List.ofFn r).Perm profile) :
    (univ.filter (fun i => r i = c)).card = profile.count c := by
  rw [count_ofFn, hperm.count_eq c]

private theorem triangle_square_false (f r : Fin 7 → ℤ) (d : ℤ) (hd : d ≠ 0)
    (hperm : (List.ofFn r).Perm profile) (hhigh : ∀ i, |d| < f i)
    (hw : ∀ i, f (prev true i) - f (next true i) = d * r i)
    (hbal : (∑ i with r i = 2, f i) = ∑ i with r i = -2, f i) : False := by
  have hno := List.all_eq_true.mp triangle_square_pattern _
    (List.mem_permutations'.mpr hperm)
  rw [coefficients_ofFn] at hno
  have hc : r 0 + r 1 + r 2 = 0 ∧ r 3 + r 5 = 0 ∧ r 4 + r 6 = 0 := by
    have h0 := hw 0
    have h1 := hw 1
    have h2 := hw 2
    have h3 := hw 3
    have h4 := hw 4
    have h5 := hw 5
    have h6 := hw 6
    change f 2 - f 1 = _ at h0
    change f 0 - f 2 = _ at h1
    change f 1 - f 0 = _ at h2
    change f 6 - f 4 = _ at h3
    change f 3 - f 5 = _ at h4
    change f 4 - f 6 = _ at h5
    change f 5 - f 3 = _ at h6
    have cancel (x : ℤ) (h : d * x = 0) : x = 0 := (mul_eq_zero.mp h).resolve_left hd
    refine ⟨cancel _ ?_, cancel _ ?_, cancel _ ?_⟩
    · rw [mul_add, mul_add]; omega
    · rw [mul_add]; omega
    · rw [mul_add]; omega
  obtain ⟨i, j, htri, hsq, hopp, hmid⟩ := of_decide_eq_true hno hc
  have hdisj : triangle i ≠ square j := by
    intro he
    have he' := congrArg Fin.val he
    simp [triangle, square] at he'
    have := i.isLt
    omega
  have hp : univ.filter (fun v => r v = 2) = {triangle i, square j} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, htri, hsq]
    · rw [profile_count _ _ hperm, card_pair hdisj]
      decide
  have hm : univ.filter (fun v => r v = -2) = {square (j + 2)} := by
    symm
    apply eq_of_subset_of_card_le
    · simp [hopp]
    · rw [profile_count _ _ hperm, card_singleton]
      decide
  rw [hp, hm, sum_pair hdisj, sum_singleton] at hbal
  have he : d * r (square (j + 1)) = -f (triangle i) := by
    rw [← hw (square (j + 1))]
    have hprev : prev true (square (j + 1)) = square j := by
      fin_cases j <;> decide +kernel
    have hnext : next true (square (j + 1)) = square (j + 2) := by
      fin_cases j <;> decide +kernel
    rw [hprev, hnext, ← hbal]
    omega
  have hbound := hhigh (triangle i)
  have habs := congrArg abs he
  rw [abs_mul, hmid, mul_one, abs_neg, abs_of_pos ((abs_nonneg d).trans_lt hbound)] at habs
  omega

#print axioms seven_cycle_false
#print axioms triangle_square_false

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites.CycleObstructions
