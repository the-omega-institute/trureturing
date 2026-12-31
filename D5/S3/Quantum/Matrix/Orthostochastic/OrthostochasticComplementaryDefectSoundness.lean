/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticComplementaryDefectSoundness
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Complementary signed-defect zero constraints force actual local witness multiplicity, justifying the support-graph filter. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticComplementaryDefectSoundness

/-- A K4 edge weighting whose four vertex sums vanish has equal values on
opposite edges, and the three complementary matching values sum to zero. -/
theorem complementary_edge_values_of_vertex_zero
    (a b c d e f : ℝ)
    (h0 : a+b+c = 0) (h1 : a+d+e = 0)
    (h2 : b+d+f = 0) (h3 : c+e+f = 0) :
    a = f ∧ b = e ∧ c = d ∧ a+b+c = 0 := by
  exact ⟨by linarith only [h0,h1,h2,h3],
    by linarith only [h0,h1,h2,h3],
    by linarith only [h0,h1,h2,h3],h0⟩

/-- If the signed defect weighted by an actual positive reference product
has zero sum, the column-derived normalized row signs themselves satisfy
the original finite signed balance. -/
theorem anchor_defect_zero_implies_balance
    (p r c : Fin 4 → ℝ) (j : Fin 4)
    (hp : 0 < p j)
    (hr : ∑ l, r l * p l = 0)
    (hS : ∑ l, 2 * (c l-r l) * p j * p l = 0) :
    ∑ l, c l * p l = 0 := by
  have hfactor : (∑ l, 2 * (c l-r l) * p j * p l) =
      2 * p j * ((∑ l, c l * p l) - (∑ l, r l * p l)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hS,hr,sub_zero] at hfactor
  have hn : 2 * p j ≠ 0 := ne_of_gt (mul_pos (by norm_num) hp)
  exact (mul_eq_zero.mp hfactor.symm).resolve_left hn

/-- For actual positive matrix magnitudes, zero signed row-pair anchored
defect sum and uniqueness of the local normalized witness imply that every
column-derived relative sign agrees with the row witness. -/
theorem unique_row_witness_zero_defect_agreement
    (X : Matrix (Fin 4) (Fin 4) ℝ) (i k j : Fin 4)
    (hp : ∀ a b, 0 < X a b)
    (r c : Fin 4 → ℝ)
    (hc : ∀ l, c l = 1 ∨ c l = -1)
    (hcj : c j = 1)
    (hr : ∑ l, r l * (X i l * X k l) = 0)
    (hunique : ∀ w : Fin 4 → ℝ, w j = 1 →
      (∀ l, w l = 1 ∨ w l = -1) →
      (∑ l, w l * (X i l * X k l) = 0) → w = r)
    (hS : ∑ l, 2 * (c l-r l) * (X i j * X k j) * (X i l * X k l) = 0) :
    c = r := by
  have hz := anchor_defect_zero_implies_balance
    (fun l => X i l * X k l) r c j (mul_pos (hp i j) (hp k j)) hr hS
  exact hunique c hcj hc hz

/-- This actual-magnitude endpoint justifies the forced multi-edge graph
filter. If a complementary row pair has no incident defect at the anchor,
its matching S value is zero. Equality of matching S values then turns a
distinct column-derived sign choice for the other row pair into a genuine
second normalized row witness. The equality premise is the actual signed
matching identity; no uniqueness or alternate balance is assumed. -/
theorem complementary_support_mismatch_forces_second_witness
    (X : Matrix (Fin 4) (Fin 4) ℝ) (i k i' k' j : Fin 4)
    (hp : ∀ a b, 0 < X a b)
    (r c r' c' : Fin 4 → ℝ)
    (hrs : ∀ l, r l = 1 ∨ r l = -1) (hcs : ∀ l, c l = 1 ∨ c l = -1)
    (hrj : r j = 1) (hcj : c j = 1)
    (hr : ∑ l, r l * (X i l * X k l) = 0)
    (hopp : ∀ l, r' l = c' l)
    (hmatch :
      (∑ l, 2 * (c l-r l) * (X i j * X k j) * (X i l * X k l)) =
      (∑ l, 2 * (c' l-r' l) * (X i' j * X k' j) * (X i' l * X k' l)))
    (hbad : ∃ l, c l ≠ r l) :
    ∃ s t : Fin 4 → ℝ, s ≠ t ∧
      s j = 1 ∧ t j = 1 ∧
      (∀ l, s l = 1 ∨ s l = -1) ∧
      (∀ l, t l = 1 ∨ t l = -1) ∧
      (∑ l, s l * (X i l * X k l) = 0) ∧
      (∑ l, t l * (X i l * X k l) = 0) := by
  have hS : ∑ l, 2 * (c l-r l) * (X i j * X k j) * (X i l * X k l) = 0 := by
    rw [hmatch]
    simp [hopp]
  have hz := anchor_defect_zero_implies_balance
    (fun l => X i l * X k l) r c j (mul_pos (hp i j) (hp k j)) hr hS
  refine ⟨r,c,?_,hrj,hcj,hrs,hcs,hr,hz⟩
  intro h
  obtain ⟨l,hl⟩ := hbad
  exact hl (congrFun h.symm l)

#print axioms complementary_edge_values_of_vertex_zero
#print axioms anchor_defect_zero_implies_balance
#print axioms unique_row_witness_zero_defect_agreement
#print axioms complementary_support_mismatch_forces_second_witness

end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticComplementaryDefectSoundness
