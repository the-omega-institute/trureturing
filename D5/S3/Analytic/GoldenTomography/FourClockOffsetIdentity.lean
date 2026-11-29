import OmegaBuild.Commands
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.Analytic.GoldenTomography.FourClockOffsetIdentity

open scoped BigOperators

/--
For the signed difference of two pole families, reweight each residue by the product of its
four clock distances. Four matching exterior readings are equivalent to vanishing moments
of degrees zero through two and equality of the offset difference with the cubic moment.
-/
theorem four_clock_offset_iff {ι : Type*} [Fintype ι]
    (node weight : ι → ℝ) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hnode : ∀ i, node i < a) (offset : ℝ) :
    let reading (x : ℝ) :=
      offset + ∑ i, weight i * ((a - node i) * (b - node i) * (c - node i) *
        (d - node i)) / (x - node i)
    let moment (k : ℕ) := ∑ i, weight i * node i ^ k
    (reading a = 0 ∧ reading b = 0 ∧ reading c = 0 ∧ reading d = 0) ↔
      moment 0 = 0 ∧ moment 1 = 0 ∧ moment 2 = 0 ∧ moment 3 = offset := by
  intro reading moment
  let cubic (x y z : ℝ) :=
    offset + (x * y * z * moment 0 - (x * y + x * z + y * z) * moment 1 +
      (x + y + z) * moment 2 - moment 3)
  have expand (x y z : ℝ) :
      offset + (∑ i, weight i * ((x - node i) * (y - node i) * (z - node i))) =
        cubic x y z := by
    unfold cubic
    congr 1
    calc
      _ = ∑ i, ((x * y * z) * (weight i * node i ^ 0) -
          (x * y + x * z + y * z) * (weight i * node i ^ 1) +
          (x + y + z) * (weight i * node i ^ 2) - weight i * node i ^ 3) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [moment, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
  have evaluate (clock x y z : ℝ) (hclock : ∀ i, node i < clock)
      (hproduct : ∀ t, (a - t) * (b - t) * (c - t) * (d - t) =
        (clock - t) * ((x - t) * (y - t) * (z - t))) :
      reading clock = cubic x y z := by
    rw [← expand]
    unfold reading
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hproduct]
    apply (div_eq_iff (ne_of_gt (sub_pos.mpr (hclock i)))).mpr
    ring
  have h_a := evaluate a b c d hnode (by intro t; ring)
  have h_b := evaluate b a c d (fun i => (hnode i).trans hab) (by intro t; ring)
  have h_c := evaluate c a b d (fun i => (hnode i).trans (hab.trans hbc)) (by intro t; ring)
  have h_d := evaluate d a b c (fun i => (hnode i).trans (hab.trans (hbc.trans hcd)))
    (by intro t; ring)
  rw [h_a, h_b, h_c, h_d]
  dsimp only [cubic]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    have cancel {gap value : ℝ} (hne : gap ≠ 0) (hprod : gap * value = 0) :
        value = 0 := (mul_eq_zero.mp hprod).resolve_left hne
    have h_cd : c * d * moment 0 - (c + d) * moment 1 + moment 2 = 0 := by
      apply cancel (ne_of_gt (sub_pos.mpr hab))
      linear_combination ha - hb
    have h_bd : b * d * moment 0 - (b + d) * moment 1 + moment 2 = 0 := by
      apply cancel (ne_of_gt (sub_pos.mpr (hab.trans hbc)))
      linear_combination ha - hc
    have h_bc : b * c * moment 0 - (b + c) * moment 1 + moment 2 = 0 := by
      apply cancel (ne_of_gt (sub_pos.mpr (hab.trans (hbc.trans hcd))))
      linear_combination ha - hd
    have h_d1 : d * moment 0 - moment 1 = 0 := by
      apply cancel (ne_of_gt (sub_pos.mpr hbc))
      linear_combination h_cd - h_bd
    have h_c1 : c * moment 0 - moment 1 = 0 := by
      apply cancel (ne_of_gt (sub_pos.mpr (hbc.trans hcd)))
      linear_combination h_cd - h_bc
    have h0 : moment 0 = 0 := by
      apply cancel (ne_of_gt (sub_pos.mpr hcd))
      linear_combination h_d1 - h_c1
    have h1 : moment 1 = 0 := by linear_combination d * h0 - h_d1
    have h2 : moment 2 = 0 := by linear_combination h_cd - c * d * h0 + (c + d) * h1
    have h3 : moment 3 = offset := by
      linear_combination -ha + b * c * d * h0 - (b * c + b * d + c * d) * h1 + (b + c + d) * h2
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    simp [h0, h1, h2, h3]

end D5.S3.Analytic.GoldenTomography.FourClockOffsetIdentity
