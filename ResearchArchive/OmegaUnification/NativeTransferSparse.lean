import NativeTransferStationary
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace NativeTransferSparse
open NativeTransferRoot NativeTransferBounds NativeTransferClear NativeTransferBox
open NativeTransferDiff NativeTransferSystem Metric
noncomputable section

def shift (z : E) (j : I) (t : ℝ) := z + t • axis j

theorem along (z : E) (hz : z ∈ closedBall center radius) (i j : I) :
    HasDerivAt (fun t => cleared (shift z j t) i) (jac z i j) 0 := by
  have h : HasDerivAt (shift z j) (axis j) 0 := by
    unfold shift
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add z)
  have e : z = shift z j 0 := by simp [shift]
  exact hasDerivAt_pi.mp ((df z hz).hasFDerivAt.comp_hasDerivAt_of_eq 0 h e) i

theorem pattern : ∀ i j : I, V i j = 0 →
    j ≠ 0 ∧ j ≠ 1 ∧
    (i.val < 4 → j ≠ 2 ∧ (j.val = 3 ∨ 7 ≤ j.val)) ∧
    (4 ≤ i.val → i.val < 9 → j ≠ 2 ∧ 3 ≤ j.val ∧ j.val < 7) ∧
    (9 ≤ i.val → j = 2) := by decide +kernel

theorem fixed (z : E) (i j : I) (h : V i j = 0) (t : ℝ) :
    cleared (shift z j t) i = cleared z i := by
  obtain ⟨h0,h1,h4,h5,h9⟩ := pattern i j h
  have eq (k : I) (hk : j ≠ k) : shift z j t k = z k := by
    simp [shift,axis,Ne.symm hk]
  have v4 (hj : j.val < 4 ∨ 7 ≤ j.val) : vec4 (shift z j t) = vec4 z := by
    funext n
    unfold vec4
    split
    · exact eq ⟨4+n,by omega⟩ (by intro e; have := congrArg Fin.val e; simp only at this; omega)
    · rfl
  have v5 (hj : j.val < 7) : vec5 (shift z j t) = vec5 z := by
    funext n
    unfold vec5
    split
    · exact eq ⟨7+n,by omega⟩ (by intro e; have := congrArg Fin.val e; simp only at this; omega)
    · rfl
  simp only [cleared,denominator,NativeTransferSystem.residual,eq 0 h0,eq 1 h1]
  by_cases a : i.val < 4
  · obtain ⟨b,c⟩ := h4 a
    simp only [a,ite_true,eq 2 b,v4 (by omega)]
  by_cases b : i.val < 9
  · obtain ⟨c,_,d⟩ := h5 (by omega) b
    simp only [a,b,ite_false,ite_true,eq 2 c,v5 d]
  have c := h9 (by omega)
  subst j
  simp only [a,b,ite_false,eq 3 (by decide),v4 (by decide),v5 (by decide)]

theorem zero (z : E) (hz : z ∈ closedBall center radius) (i j : I) (h : V i j = 0) :
    jac z i j = 0 := by
  have d := along z hz i j
  simp only [fixed z i j h] at d
  exact d.unique (hasDerivAt_const _ _)

theorem remaining
    (near : ∀ z ∈ closedBall center radius, ∀ i j, V i j ≠ 0 → |jac z i j - J i j| ≤ 1/5000) :
    ∃! z, z ∈ closedBall center radius ∧ NativeTransferSystem.residual z = 0 ∧ optimal z := by
  apply NativeTransferStationary.finish
  intro z hz i j
  by_cases h : V i j = 0
  · norm_num [zero z hz i j h,J,h]
  exact near z hz i j h

#print axioms zero
#print axioms remaining
end
end NativeTransferSparse
