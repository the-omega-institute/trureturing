/- GID: D5/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/StateField/C48MixedPrimaryCyclicJacobi
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: The cyclic bracket vanishes on the kernel of the weight-five lift. -/

import D5.S3.VertexAlgebra.StateField.C48MixedPrimaryShiftedJacobi
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-! Cyclic summation of the projected shifted Borcherds identity and its
consequence for arbitrary finite linear combinations of triples. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open BorcherdsPermutations (modesOfStateField)
open scoped BigOperators TensorProduct

noncomputable section

variable {V P Q R : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
  {F : StateFieldVertexAlgebra V} {s : LinearMap.BilinForm ℂ P}
  {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}

variable (H : LocalOPE (Q := Q) F s B D) (π₄ : V →ₗ[ℂ] Q)
  (translate : F.translation = modesOfStateField F.stateField 0 H.conformal)
  (highest : ∀ (a : P) (m : ℤ), 0 < m →
    modesOfStateField F.stateField (m + 1) H.conformal (H.iP a) = 0)
  (project_primary : ∀ q, π₄ (H.iQ q) = q)
  (project_negative : ∀ (n : ℤ), n ≤ 0 →
    ∀ v, π₄ (modesOfStateField F.stateField n H.conformal v) = 0)

include translate highest project_primary project_negative in
/-- The cyclic bracket sum is determined by the actual projected weight-five modes. -/
theorem cyclic_jacobi (hs : s.IsSymm) (hC : ∀ a b, H.C a b = H.C b a) (a b c : P) :
    (131 / 75 : ℂ) • (H.C (B (wedge a b)) c + H.C (B (wedge b c)) a +
      H.C (B (wedge c a)) b) =
      H.shiftedWeightFiveAction π₄ (D (wedge a b)) c +
      H.shiftedWeightFiveAction π₄ (D (wedge b c)) a +
      H.shiftedWeightFiveAction π₄ (D (wedge c a)) b := by
  have habc := H.shifted_jacobi π₄ translate highest project_primary project_negative hs hC a b c
  have hbca := H.shifted_jacobi π₄ translate highest project_primary project_negative hs hC b c a
  have hcab := H.shifted_jacobi π₄ translate highest project_primary project_negative hs hC c a b
  simp only [wedge_swap c a, map_neg, hC a (B (wedge b c)), hC b (B (wedge c a))] at habc
  simp only [wedge_swap a b, map_neg, hC c a, hC b a, hC b (B (wedge c a)),
    hC c (B (wedge a b))] at hbca
  simp only [wedge_swap b c, map_neg, hC c b, hC c (B (wedge a b)),
    hC a (B (wedge b c))] at hcab
  change _ = π₄ (modesOfStateField F.stateField 3 (H.iR (D (wedge a b))) (H.iP c)) +
    π₄ (modesOfStateField F.stateField 3 (H.iR (D (wedge b c))) (H.iP a)) +
    π₄ (modesOfStateField F.stateField 3 (H.iR (D (wedge c a))) (H.iP b))
  linear_combination (norm := module) -habc - hbca - hcab

include translate highest project_primary project_negative in
/-- Every finite combination of cyclic lifts killed in the tensor product also
kills the corresponding combination of cyclic bracket values. -/
theorem cyclic_bracket_sum_eq_zero (hs : s.IsSymm) (hC : ∀ a b, H.C a b = H.C b a)
    {ι : Type*} (t : Finset ι) (k : ι → ℂ) (a b c : ι → P)
    (h : (∑ i ∈ t, k i • ((D (wedge (a i) (b i)) ⊗ₜ[ℂ] c i) +
      (D (wedge (b i) (c i)) ⊗ₜ[ℂ] a i) + (D (wedge (c i) (a i)) ⊗ₜ[ℂ] b i))) = 0) :
    (∑ i ∈ t, k i • (H.C (B (wedge (a i) (b i))) (c i) +
      H.C (B (wedge (b i) (c i))) (a i) + H.C (B (wedge (c i) (a i))) (b i))) = 0 := by
  have lifted := congrArg (TensorProduct.lift (H.shiftedWeightFiveAction π₄)) h
  simp only [map_sum, map_smul, map_add, TensorProduct.lift.tmul, map_zero] at lifted
  have scaled :
      (131 / 75 : ℂ) • (∑ i ∈ t, k i • (H.C (B (wedge (a i) (b i))) (c i) +
        H.C (B (wedge (b i) (c i))) (a i) + H.C (B (wedge (c i) (a i))) (b i))) = 0 := by
    rw [Finset.smul_sum, ← lifted]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm (131 / 75 : ℂ) (k i),
      H.cyclic_jacobi π₄ translate highest project_primary project_negative hs hC]
  exact (smul_eq_zero.mp scaled).resolve_left (by norm_num)

#print axioms cyclic_jacobi
#print axioms cyclic_bracket_sum_eq_zero

end

end D5.S3.VertexAlgebra.StateField.C48MixedPrimaryOPE.LocalOPE
