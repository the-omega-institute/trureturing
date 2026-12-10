/- GID: D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_quadratic_variance_eleven; premises=D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_second_coordinate_tensor,D5/S3/LinearAlgebra/RootSystem/ExceptionalEightMoments.root_fourth_coordinate_tensor
   digest: Polarized E8 root moments and exact quadratic-form trace identities. -/

import D5.S3.LinearAlgebra.RootSystem.ExceptionalEight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-! The E8 root tensors give polarized moments for arbitrary real vectors and matrices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix
open WithLp

namespace OmegaMath.ExceptionalEight

/-! The only certificates are integer coordinate coefficients.  Sorting
reduces the checks to 36 pairs and 330 quadruples, each over 240 roots.
All subsequent statements quantify over arbitrary real vectors/matrices. -/

private def delta (i j : Fin 8) : ℤ := if i = j then 1 else 0

private theorem delta_symm (i j : Fin 8) : delta i j = delta j i := by
  simp only [delta, eq_comm]

private def wick4 (i j k l : Fin 8) : ℤ :=
  delta i j * delta k l + delta i k * delta j l + delta i l * delta j k

-- List sums make the closed integer certificates transparent to the kernel.
private def tensor2 (i j : Fin 8) : ℤ :=
  ((List.finRange 240).map fun a => code a i * code a j).sum

private def tensor4 (i j k l : Fin 8) : ℤ :=
  ((List.finRange 240).map fun a =>
    code a i * code a j * code a k * code a l).sum

private theorem tensor2_eq_sum (i j : Fin 8) :
    tensor2 i j = ∑ a : Fin 240, code a i * code a j := by
  rw [tensor2, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem tensor4_eq_sum (i j k l : Fin 8) :
    tensor4 i j k l =
      ∑ a : Fin 240, code a i * code a j * code a k * code a l := by
  rw [tensor4, ← List.ofFn_eq_map, List.sum_ofFn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- Evaluate all 36 sorted coordinate combinations against the existing root enumeration.
private theorem tensor2_sorted (i : Fin 8) :
    ∀ j : Fin 8, i ≤ j → tensor2 i j = 240 * delta i j := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
-- Evaluate the 330 sorted quartic coefficients, each over the 240 roots.
private theorem tensor4_sorted (i : Fin 8) :
    ∀ j k l : Fin 8, i ≤ j → j ≤ k → k ≤ l →
      tensor4 i j k l = 192 * wick4 i j k l := by
  fin_cases i <;> decide +kernel

private theorem code_second_tensor (i j : Fin 8) :
    (∑ a : Fin 240, code a i * code a j) = 240 * delta i j := by
  rcases le_total i j with h | h
  · exact (tensor2_eq_sum i j).symm.trans (tensor2_sorted i j h)
  · calc
      (∑ a : Fin 240, code a i * code a j) =
          ∑ a : Fin 240, code a j * code a i := by
            apply Finset.sum_congr rfl
            intro a _
            ring
      _ = 240 * delta j i :=
        (tensor2_eq_sum j i).symm.trans (tensor2_sorted j i h)
      _ = 240 * delta i j := by rw [delta_symm j i]

-- A five-comparator sorting network: no enumeration of the 8^4 unsorted cases.
private theorem zero_of_sorted_four
    (F : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℤ)
    (h12 : ∀ a b c d, F a b c d = F b a c d)
    (h34 : ∀ a b c d, F a b c d = F a b d c)
    (h13 : ∀ a b c d, F a b c d = F c b a d)
    (h24 : ∀ a b c d, F a b c d = F a d c b)
    (h23 : ∀ a b c d, F a b c d = F a c b d)
    (hs : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → F a b c d = 0)
    (i j k l : Fin 8) : F i j k l = 0 := by
  have s12 (a b c d : Fin 8) :
      F a b c d = F (min a b) (max a b) c d := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact h12 a b c d
  have s34 (a b c d : Fin 8) :
      F a b c d = F a b (min c d) (max c d) := by
    rcases le_total c d with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact h34 a b c d
  have s13 (a b c d : Fin 8) :
      F a b c d = F (min a c) b (max a c) d := by
    rcases le_total a c with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact h13 a b c d
  have s24 (a b c d : Fin 8) :
      F a b c d = F a (min b d) c (max b d) := by
    rcases le_total b d with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact h24 a b c d
  have s23 (a b c d : Fin 8) :
      F a b c d = F a (min b c) (max b c) d := by
    rcases le_total b c with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      exact h23 a b c d
  let a := min i j
  let b := max i j
  let c := min k l
  let d := max k l
  let e := min a c
  let f := max a c
  let g := min b d
  let h := max b d
  have hab : a ≤ b := min_le_max
  have hcd : c ≤ d := min_le_max
  have hef : e ≤ f := min_le_max
  have heg : e ≤ g :=
    le_min ((min_le_left a c).trans hab) ((min_le_right a c).trans hcd)
  have hfh : f ≤ h :=
    max_le (hab.trans (le_max_left b d)) (hcd.trans (le_max_right b d))
  have hgh : g ≤ h := min_le_max
  calc
    F i j k l = F a b k l := s12 i j k l
    _ = F a b c d := s34 a b k l
    _ = F e b f d := s13 a b c d
    _ = F e g f h := s24 e b f d
    _ = F e (min g f) (max g f) h := s23 e g f h
    _ = 0 := hs _ _ _ _ (le_min heg hef) (min_le_max) (max_le hgh hfh)

private def defect4 (i j k l : Fin 8) : ℤ :=
  tensor4 i j k l - 192 * wick4 i j k l

private theorem defect4_swap12 (a b c d : Fin 8) :
    defect4 a b c d = defect4 b a c d := by
  have ht : tensor4 a b c d = tensor4 b a c d := by
    simp only [tensor4_eq_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hw : wick4 a b c d = wick4 b a c d := by
    unfold wick4
    rw [delta_symm b a]
    ring
  simp only [defect4, ht, hw]

private theorem defect4_swap34 (a b c d : Fin 8) :
    defect4 a b c d = defect4 a b d c := by
  have ht : tensor4 a b c d = tensor4 a b d c := by
    simp only [tensor4_eq_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hw : wick4 a b c d = wick4 a b d c := by
    unfold wick4
    rw [delta_symm d c]
    ring
  simp only [defect4, ht, hw]

private theorem defect4_swap13 (a b c d : Fin 8) :
    defect4 a b c d = defect4 c b a d := by
  have ht : tensor4 a b c d = tensor4 c b a d := by
    simp only [tensor4_eq_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hw : wick4 a b c d = wick4 c b a d := by
    unfold wick4
    rw [delta_symm c b, delta_symm c a, delta_symm b a]
    ring
  simp only [defect4, ht, hw]

private theorem defect4_swap24 (a b c d : Fin 8) :
    defect4 a b c d = defect4 a d c b := by
  have ht : tensor4 a b c d = tensor4 a d c b := by
    simp only [tensor4_eq_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hw : wick4 a b c d = wick4 a d c b := by
    unfold wick4
    rw [delta_symm c b, delta_symm d b, delta_symm d c]
    ring
  simp only [defect4, ht, hw]

private theorem defect4_swap23 (a b c d : Fin 8) :
    defect4 a b c d = defect4 a c b d := by
  have ht : tensor4 a b c d = tensor4 a c b d := by
    simp only [tensor4_eq_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hw : wick4 a b c d = wick4 a c b d := by
    unfold wick4
    rw [delta_symm c b]
    ring
  simp only [defect4, ht, hw]

private theorem code_fourth_tensor (i j k l : Fin 8) :
    (∑ a : Fin 240, code a i * code a j * code a k * code a l) =
      192 * wick4 i j k l := by
  have hz := zero_of_sorted_four defect4 defect4_swap12 defect4_swap34
    defect4_swap13 defect4_swap24 defect4_swap23
    (fun a b c d hab hbc hcd => by
      dsimp only [defect4]
      rw [tensor4_sorted a b c d hab hbc hcd, sub_self]) i j k l
  rw [defect4, sub_eq_zero, tensor4_eq_sum] at hz
  exact hz

private theorem cast_delta (i j : Fin 8) :
    ((delta i j : ℤ) : ℝ) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [delta, h]

/-- Coordinate tensor of the actual norm-two E8 roots. -/
theorem root_second_coordinate_tensor (i j : Fin 8) :
    (∑ a : Fin 240, root a i * root a j) =
      60 * (if i = j then 1 else 0) := by
  have hc := congrArg (fun z : ℤ => (z : ℝ)) (code_second_tensor i j)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, cast_delta] at hc
  calc
    (∑ a : Fin 240, root a i * root a j) =
        (∑ a : Fin 240, (code a i : ℝ) * (code a j : ℝ)) / 4 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      change ((code a i : ℝ) / 2) * ((code a j : ℝ) / 2) = _
      ring
    _ = _ := by rw [hc]; ring

/-- The full fourth tensor, including every mixed coordinate coefficient. -/
theorem root_fourth_coordinate_tensor (i j k l : Fin 8) :
    (∑ a : Fin 240, root a i * root a j * root a k * root a l) =
      12 * ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) := by
  have hc := congrArg (fun z : ℤ => (z : ℝ)) (code_fourth_tensor i j k l)
  simp only [wick4, Int.cast_sum, Int.cast_mul, Int.cast_add,
    Int.cast_ofNat, cast_delta] at hc
  calc
    (∑ a : Fin 240, root a i * root a j * root a k * root a l) =
        (∑ a : Fin 240,
          (code a i : ℝ) * (code a j : ℝ) * (code a k : ℝ) * (code a l : ℝ)) / 16 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      change ((code a i : ℝ) / 2) * ((code a j : ℝ) / 2) *
        ((code a k : ℝ) / 2) * ((code a l : ℝ) / 2) = _
      ring
    _ = _ := by rw [hc]; ring

private theorem sum_roots_index (f : Ambient → ℝ) :
    (∑ r ∈ roots, f r) = ∑ a : Fin 240, f (root a) := by
  classical
  have hr : roots = Finset.univ.image root := by
    ext r
    simp only [mem_roots, Finset.mem_image, Finset.mem_univ, true_and]
  rw [hr, Finset.sum_image root_injective.injOn]

private theorem inner_eq_coordinates (x y : Ambient) :
    ⟪x, y⟫_ℝ = ∑ i : Fin 8, x i * y i := by
  simp only [PiLp.inner_apply, Real.inner_apply]

private theorem contract_two (u v : Fin 8 → ℝ) :
    (∑ a : Fin 240, (∑ i : Fin 8, root a i * u i) *
      (∑ j : Fin 8, root a j * v j)) =
      ∑ i : Fin 8, ∑ j : Fin 8,
        (∑ a : Fin 240, root a i * root a j) * (u i * v j) := by
  calc
    _ = ∑ a : Fin 240, ∑ i : Fin 8, ∑ j : Fin 8,
        (root a i * u i) * (root a j * v j) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_mul_sum _ _ _ _
    _ = _ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      ring

private theorem contract_four (u v w z : Fin 8 → ℝ) :
    (∑ a : Fin 240,
      (∑ i : Fin 8, root a i * u i) * (∑ j : Fin 8, root a j * v j) *
      (∑ k : Fin 8, root a k * w k) * (∑ l : Fin 8, root a l * z l)) =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        (∑ a : Fin 240, root a i * root a j * root a k * root a l) *
          (u i * v j * w k * z l) := by
  calc
    _ = ∑ a : Fin 240, ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        (root a i * u i) * (root a j * v j) *
          (root a k * w k) * (root a l * z l) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul_sum]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum Finset.univ (fun k : Fin 8 => root a k * w k)]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro a _
      ring

private theorem contract_wick_four (u v w z : Fin 8 → ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0)) *
        (u i * v j * w k * z l)) =
      (∑ i : Fin 8, u i * v i) * (∑ k : Fin 8, w k * z k) +
      (∑ i : Fin 8, u i * w i) * (∑ j : Fin 8, v j * z j) +
      (∑ i : Fin 8, u i * z i) * (∑ j : Fin 8, v j * w j) := by
  have h1 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = j then 1 else 0) * (if k = l then 1 else 0)) *
          (u i * v j * w k * z l)) =
        (∑ i : Fin 8, u i * v i) * (∑ k : Fin 8, w k * z k) := by
    calc
      _ = ∑ i : Fin 8, ∑ k : Fin 8, u i * v i * w k * z k := by
        simp [mul_ite, ite_mul]
      _ = _ := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        ring
  have h2 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = k then 1 else 0) * (if j = l then 1 else 0)) *
          (u i * v j * w k * z l)) =
        (∑ i : Fin 8, u i * w i) * (∑ j : Fin 8, v j * z j) := by
    calc
      _ = ∑ i : Fin 8, ∑ j : Fin 8, u i * v j * w i * z j := by
        simp [mul_ite, ite_mul]
      _ = _ := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  have h3 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = l then 1 else 0) * (if j = k then 1 else 0)) *
          (u i * v j * w k * z l)) =
        (∑ i : Fin 8, u i * z i) * (∑ j : Fin 8, v j * w j) := by
    calc
      _ = ∑ i : Fin 8, ∑ j : Fin 8, u i * v j * w j * z i := by
        simp [mul_ite, ite_mul]
      _ = _ := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, h3]

/-- Polarized second moment for arbitrary ambient vectors. -/
theorem root_second_moment_polarized (u v : Ambient) :
    (∑ r ∈ roots, ⟪r, u⟫_ℝ * ⟪r, v⟫_ℝ) = 60 * ⟪u, v⟫_ℝ := by
  rw [sum_roots_index]
  simp_rw [inner_eq_coordinates]
  rw [contract_two]
  simp_rw [root_second_coordinate_tensor]
  simp [mul_ite, ite_mul, ← Finset.mul_sum]

/-- Fully polarized fourth moment; this is stronger than a diagonal quartic identity. -/
theorem root_fourth_moment_polarized (u v w z : Ambient) :
    (∑ r ∈ roots, ⟪r, u⟫_ℝ * ⟪r, v⟫_ℝ * ⟪r, w⟫_ℝ * ⟪r, z⟫_ℝ) =
      12 * (⟪u, v⟫_ℝ * ⟪w, z⟫_ℝ + ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ +
        ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ) := by
  rw [sum_roots_index]
  simp_rw [inner_eq_coordinates]
  rw [contract_four]
  simp_rw [root_fourth_coordinate_tensor]
  calc
    _ = 12 * (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0)) *
          (u i * v j * w k * z l)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [contract_wick_four]

/-! Matrix consequences: these do not assume a spectral decomposition or a
particular contraction operator.  Any real matrix can be substituted. -/

/-- The quadratic value in the existing eight orthonormal coordinates. -/
noncomputable def quadraticValue (M : Matrix (Fin 8) (Fin 8) ℝ) (x : Ambient) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, M i j * x i * x j

private theorem contract_quadratic (M N : Matrix (Fin 8) (Fin 8) ℝ) :
    (∑ a : Fin 240, quadraticValue M (root a) * quadraticValue N (root a)) =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        (∑ a : Fin 240, root a i * root a j * root a k * root a l) *
          (M i j * N k l) := by
  calc
    _ = ∑ a : Fin 240, ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        (M i j * root a i * root a j) * (N k l * root a k * root a l) := by
      simp only [quadraticValue, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro a _
      ring

private theorem contract_wick_quadratic (M N : Matrix (Fin 8) (Fin 8) ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
       (if i = k then 1 else 0) * (if j = l then 1 else 0) +
       (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (M i j * N k l)) =
      Matrix.trace M * Matrix.trace N +
        (∑ i : Fin 8, ∑ j : Fin 8, M i j * N i j) + Matrix.trace (M * N) := by
  have h1 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = j then 1 else 0) * (if k = l then 1 else 0)) * (M i j * N k l)) =
        Matrix.trace M * Matrix.trace N := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Finset.sum_mul_sum]
    simp [mul_ite, ite_mul]
  have h2 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = k then 1 else 0) * (if j = l then 1 else 0)) * (M i j * N k l)) =
        ∑ i : Fin 8, ∑ j : Fin 8, M i j * N i j := by
    simp [mul_ite, ite_mul]
  have h3 :
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = l then 1 else 0) * (if j = k then 1 else 0)) * (M i j * N k l)) =
        Matrix.trace (M * N) := by
    simp [mul_ite, ite_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1, h2, h3]

/-- Root average of an arbitrary quadratic form. -/
theorem root_quadratic_mean (M : Matrix (Fin 8) (Fin 8) ℝ) :
    (∑ r ∈ roots, quadraticValue M r) = 60 * Matrix.trace M := by
  rw [sum_roots_index]
  calc
    _ = ∑ i : Fin 8, ∑ j : Fin 8,
        M i j * (∑ a : Fin 240, root a i * root a j) := by
      simp only [quadraticValue, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      simp_rw [root_second_coordinate_tensor]
      calc
        _ = ∑ i : Fin 8, M i i * 60 := by simp [mul_ite, ite_mul]
        _ = 60 * Matrix.trace M := by
          rw [← Finset.sum_mul]
          change (∑ i : Fin 8, M i i) * 60 = 60 * (∑ i : Fin 8, M i i)
          ring

/-- Bilinear quadratic-form identity; neither matrix needs to be symmetric. -/
theorem root_quadratic_moment (M N : Matrix (Fin 8) (Fin 8) ℝ) :
    (∑ r ∈ roots, quadraticValue M r * quadraticValue N r) =
      12 * (Matrix.trace M * Matrix.trace N +
        (∑ i : Fin 8, ∑ j : Fin 8, M i j * N i j) + Matrix.trace (M * N)) := by
  rw [sum_roots_index, contract_quadratic]
  simp_rw [root_fourth_coordinate_tensor]
  calc
    _ = 12 * (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, ∑ l : Fin 8,
        ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0)) * (M i j * N k l)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [contract_wick_quadratic]

/-- Section 212's Gram identity for every symmetric real 8 by 8 matrix. -/
theorem root_quadratic_square_moment (M : Matrix (Fin 8) (Fin 8) ℝ)
    (hM : M.IsSymm) :
    (∑ r ∈ roots, quadraticValue M r ^ 2) =
      12 * (Matrix.trace M ^ 2 + 2 * Matrix.trace (M * M)) := by
  have hs : (∑ i : Fin 8, ∑ j : Fin 8, M i j * M i j) = Matrix.trace (M * M) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hM.apply i j]
  calc
    _ = ∑ r ∈ roots, quadraticValue M r * quadraticValue M r := by
      simp only [pow_two]
    _ = _ := by rw [root_quadratic_moment, hs]; ring

/-- Exact centered variance used in Section 212; no arithmetic assumptions on `M`. -/
theorem root_quadratic_variance_eleven (M : Matrix (Fin 8) (Fin 8) ℝ)
    (hM : M.IsSymm) (htrace : Matrix.trace M = 44) :
    (∑ r ∈ roots, (quadraticValue M r - 11) ^ 2) =
      24 * (Matrix.trace (M * M) - 242) := by
  have hexpand :
      (∑ r ∈ roots, (quadraticValue M r - 11) ^ 2) =
        (∑ r ∈ roots, quadraticValue M r ^ 2) -
          22 * (∑ r ∈ roots, quadraticValue M r) + 121 * (roots.card : ℝ) := by
    calc
      _ = ∑ r ∈ roots, (quadraticValue M r ^ 2 - 22 * quadraticValue M r + 121) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul]
        ring
  rw [hexpand, root_quadratic_square_moment M hM, root_quadratic_mean, htrace, card_roots]
  norm_num
  ring

end OmegaMath.ExceptionalEight
