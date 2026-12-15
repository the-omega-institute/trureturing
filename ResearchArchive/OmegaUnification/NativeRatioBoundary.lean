import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace NativeRatioBoundary
noncomputable section

def valid (x g E η : ℝ) :=
  ∀ n h : ℝ, |n-g*x| ≤ E*|g| → |h-g| ≤ η*|g| → h ≠ 0 ∧ 0 < n/h

theorem boundary (x g E η : ℝ) (hx : 0 < x) (hg : g ≠ 0) (he : 0 ≤ E) (ht : 0 ≤ η) :
    valid x g E η ↔ E < x ∧ η < 1 := by
  constructor
  · intro v
    constructor
    · by_contra! a
      have u : |0-g*x| ≤ E*|g| := by
        rw [zero_sub,abs_neg,abs_mul,abs_of_pos hx,mul_comm]
        exact mul_le_mul_of_nonneg_right a (abs_nonneg _)
      have h := (v 0 g u (by rw [sub_self,abs_zero]; positivity)).2
      simp at h
    · by_contra! a
      have u : |0-g| ≤ η*|g| := by
        rw [zero_sub,abs_neg]
        exact le_mul_of_one_le_left (abs_nonneg _) a
      exact (v (g*x) 0 (by rw [sub_self,abs_zero]; positivity) u).1 rfl
  · rintro ⟨a,b⟩ n h u w
    have l : |n/g-x| ≤ E := by
      rw [div_sub' hg,abs_div,div_le_iff₀ (abs_pos.mpr hg)]
      exact u
    have r : |h/g-1| ≤ η := by
      rw [div_sub' hg,mul_one,abs_div,div_le_iff₀ (abs_pos.mpr hg)]
      exact w
    have m : 0 < n/g := by linarith [(abs_le.mp l).1]
    have p : 0 < h/g := by linarith [(abs_le.mp r).1]
    refine ⟨fun z => ?_,?_⟩
    · simp [z] at p
    · rw [← div_div_div_cancel_right₀ hg n h]
      exact div_pos m p

theorem endpoints (x g E η : ℝ) (hg : g ≠ 0) (he : 0 ≤ E) (ht : 0 ≤ η)
    (a : E < x) (b : η < 1) :
    (∀ n h : ℝ, |n-g*x| ≤ E*|g| → |h-g| ≤ η*|g| →
      (x-E)/(1+η) ≤ n/h ∧ n/h ≤ (x+E)/(1-η)) ∧
    (∀ t ∈ ({(x-E)/(1+η),(x+E)/(1-η)} : Set ℝ),
      ∃ n h : ℝ, |n-g*x| ≤ E*|g| ∧ |h-g| ≤ η*|g| ∧ n/h = t) := by
  constructor
  · intro n h u w
    have l : |n/g-x| ≤ E := by
      rw [div_sub' hg,abs_div,div_le_iff₀ (abs_pos.mpr hg)]
      exact u
    have r : |h/g-1| ≤ η := by
      rw [div_sub' hg,mul_one,abs_div,div_le_iff₀ (abs_pos.mpr hg)]
      exact w
    rw [abs_le] at l r
    have p : 0 < h/g := by linarith
    rw [← div_div_div_cancel_right₀ hg n h]
    constructor
    · exact div_le_div₀ (by linarith) (by linarith) p (by linarith)
    · exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  · intro t h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl
    · refine ⟨(x-E)*g,(1+η)*g,?_,?_,mul_div_mul_right _ _ hg⟩
      · rw [show (x-E)*g-g*x = -(E*g) by ring,abs_neg,abs_mul,abs_of_nonneg he]
      · rw [show (1+η)*g-g = η*g by ring,abs_mul,abs_of_nonneg ht]
    · refine ⟨(x+E)*g,(1-η)*g,?_,?_,mul_div_mul_right _ _ hg⟩
      · rw [show (x+E)*g-g*x = E*g by ring,abs_mul,abs_of_nonneg he]
      · rw [show (1-η)*g-g = -(η*g) by ring,abs_neg,abs_mul,abs_of_nonneg ht]

#print axioms endpoints
#print axioms boundary
end
end NativeRatioBoundary
