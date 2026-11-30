/- GID: D5/S3/Analytic/GapCapContacts
   generality: G
   mirror-B: D5/B/S3/Analytic/GapCapContacts
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: characterize active support and concentration at a gap-polynomial cap -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.GapCapContacts

open scoped BigOperators

/-- Lower contact factors and factors associated with the endpoints of finite empty gaps. -/
noncomputable def factor (a : Finset ℝ) (g : Finset (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (∏ z ∈ a, (x-z)) * ∏ t ∈ g, ((x-t.1)*(x-t.2))

/-- A lower contact or one of the two endpoints of a gap. -/
def Contact (a : Finset ℝ) (g : Finset (ℝ × ℝ)) (x : ℝ) : Prop :=
  x ∈ a ∨ ∃ t ∈ g, x = t.1 ∨ x = t.2

/-- The factor vanishes exactly on the explicitly listed contacts. -/
theorem factor_eq_zero_iff (a : Finset ℝ) (g : Finset (ℝ × ℝ)) (x : ℝ) :
    factor a g x = 0 ↔ Contact a g x := by
  classical
  simp [factor, Contact, Finset.prod_eq_zero_iff, mul_eq_zero, sub_eq_zero]

/-- A node above the lower contacts and outside every open gap has nonnegative factor. -/
theorem factor_nonneg {a : Finset ℝ} {g : Finset (ℝ × ℝ)} {x : ℝ}
    (ha : ∀ z ∈ a, z ≤ x) (hg : ∀ t ∈ g, t.1 ≤ t.2 ∧ (x ≤ t.1 ∨ t.2 ≤ x)) :
    0 ≤ factor a g x := by
  apply mul_nonneg (Finset.prod_nonneg fun z hz => sub_nonneg.mpr (ha _ hz))
  apply Finset.prod_nonneg
  intro t ht
  obtain ⟨h, hl|hr⟩ := hg t ht
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl) (sub_nonpos.mpr (hl.trans h))
  · exact mul_nonneg (sub_nonneg.mpr (h.trans hr)) (sub_nonneg.mpr hr)

/-- The cap slack is the difference between the capped factor moment and the next moment. -/
theorem slack_identity {I : Type*} [Fintype I] (w x : I → ℝ) (h : ℝ → ℝ) (L : ℝ) :
    L * (∑ i, w i * h (x i)) - ∑ i, w i * x i * h (x i) =
      ∑ i, w i * ((L-x i)*h (x i)) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The next moment has the cap as an upper multiplier. Equality describes the complete
positive-weight support, including laws whose factor moment itself is zero. -/
theorem cap_and_equality {I : Type*} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : Finset ℝ) (g : Finset (ℝ × ℝ)) (L : ℝ)
    (nodes : ∀ i, 0 < w i → x i ≤ L ∧ (∀ z ∈ a, z ≤ x i) ∧
      ∀ t ∈ g, t.1 ≤ t.2 ∧ (x i ≤ t.1 ∨ t.2 ≤ x i)) :
    (∑ i, w i * x i * factor a g (x i)) ≤ L * ∑ i, w i * factor a g (x i) ∧
    ((∑ i, w i * x i * factor a g (x i)) = L * ∑ i, w i * factor a g (x i) ↔
      ∀ i, 0 < w i → x i = L ∨ Contact a g (x i)) := by
  classical
  have hi (i : I) : 0 ≤ w i * ((L-x i)*factor a g (x i)) := by
    by_cases h : 0 < w i
    · obtain ⟨hL,ha,hg⟩ := nodes i h
      exact mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr hL) (factor_nonneg ha hg))
    · simp [le_antisymm (le_of_not_gt h) (hw i)]
  have hs := Finset.sum_nonneg (s := (Finset.univ : Finset I)) fun i _ => hi i
  have hid := slack_identity w x (factor a g) L
  refine ⟨by linarith, ?_⟩
  constructor
  · intro eqm i hpos
    have hz : ∑ j, w j * ((L-x j)*factor a g (x j)) = 0 := by linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hi j)).1 hz i (Finset.mem_univ i)
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ne_of_gt hpos)) with h|h
    · exact Or.inl (sub_eq_zero.mp h).symm
    · exact Or.inr ((factor_eq_zero_iff _ _ _).1 h)
  · intro hits
    have hz : ∑ j, w j * ((L-x j)*factor a g (x j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hpos : 0 < w i
      · rcases hits i hpos with h|h
        · simp [h]
        · simp [(factor_eq_zero_iff _ _ _).2 h]
      · simp [le_antisymm (le_of_not_gt hpos) (hw i)]
    linarith

/-- If the product slack per unit mass is at least eta on a selected set, its mass times eta
is bounded by the observed moment slack. -/
theorem selected_mass_bound {I : Type*} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ℝ → ℝ) (L η : ℝ) (s : Finset I)
    (hn : ∀ i, 0 < w i → 0 ≤ (L-x i)*h (x i))
    (hs : ∀ i ∈ s, 0 < w i → η ≤ (L-x i)*h (x i)) :
    (∑ i ∈ s, w i) * η ≤
      L*(∑ i, w i*h (x i)) - ∑ i, w i*x i*h (x i) := by
  rw [slack_identity, Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ s, w i*((L-x i)*h (x i)) := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases hp : 0 < w i
      · exact mul_le_mul_of_nonneg_left (hs i hi hp) (hw i)
      · simp [le_antisymm (le_of_not_gt hp) (hw i)]
    _ ≤ _ := by
      apply Finset.sum_le_univ_sum_of_nonneg
      intro i
      by_cases hp : 0 < w i
      · exact mul_nonneg (hw i) (hn i hp)
      · simp [le_antisymm (le_of_not_gt hp) (hw i)]

end D5.S3.Analytic.GapCapContacts
