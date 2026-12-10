/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/WeightedEightCycleTensor
   generality: G
   mirror-B: none(waiver:explicit-weighted-cube-construction)
   mirror-E: none(waiver:explicit-weighted-cube-construction)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Kronecker]
   utility: none
   digest: A signed four-cube eight-cycle and positive Gram saturation under incidence products. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The second weighted order-72 construction's four-axis factor and the
product-incidence mechanism. Cube coordinates are listed least significant first. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.WeightedEightCycleTensor

open scoped BigOperators Kronecker Matrix
open BalancedCriticalSpectrum (Q)
open Q9IsotropicHuang (flipSign)

variable {R H K M N : Type*}

/-- Incidence of the two kinds of product edges, with their common high shore. -/
def productIncidence [CommSemiring R] [DecidableEq H] [DecidableEq K]
    (A : Matrix H M R) (B : Matrix K N R) :
    Matrix (H × K) ((M × K) ⊕ (H × N)) R :=
  fun x => Sum.elim ((A ⊗ₖ (1 : Matrix K K R)) x)
    (((1 : Matrix H H R) ⊗ₖ B) x)

/-- The two disjoint column classes give a Kronecker sum, without cross terms. -/
theorem product_incidence_gram [CommSemiring R]
    [Fintype H] [Fintype K] [Fintype M] [Fintype N]
    [DecidableEq H] [DecidableEq K] (A : Matrix H M R) (B : Matrix K N R) :
    productIncidence A B * (productIncidence A B)ᵀ =
      (A * Aᵀ) ⊗ₖ (1 : Matrix K K R) + (1 : Matrix H H R) ⊗ₖ (B * Bᵀ) := by
  have split : productIncidence A B * (productIncidence A B)ᵀ =
      (A ⊗ₖ (1 : Matrix K K R)) * (A ⊗ₖ (1 : Matrix K K R))ᵀ +
      ((1 : Matrix H H R) ⊗ₖ B) * ((1 : Matrix H H R) ⊗ₖ B)ᵀ := by
    ext x y
    exact Fintype.sum_sum_type _
  rw [split, ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

private theorem kronecker_mul_tensor [CommSemiring R]
    [Fintype M] [Fintype N] (A : Matrix H M R) (B : Matrix K N R)
    (u : M → R) (v : N → R) :
    (A ⊗ₖ B).mulVec (fun x => u x.1 * v x.2) =
      fun x => A.mulVec u x.1 * B.mulVec v x.2 := by
  funext x
  rcases x with ⟨h, k⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Gram eigenvalues add under incidence products. No positivity or
nonvanishing assumption is needed for the algebraic identity. -/
theorem product_gram_eigenvector [CommSemiring R]
    [Fintype H] [Fintype K] [Fintype M] [Fintype N]
    [DecidableEq H] [DecidableEq K] (A : Matrix H M R) (B : Matrix K N R)
    (u : H → R) (v : K → R) (s t : R)
    (hu : (A * Aᵀ).mulVec u = s • u) (hv : (B * Bᵀ).mulVec v = t • v) :
    (productIncidence A B * (productIncidence A B)ᵀ).mulVec
        (fun x => u x.1 * v x.2) =
      (s + t) • (fun x => u x.1 * v x.2) := by
  rw [product_incidence_gram, Matrix.add_mulVec, kronecker_mul_tensor,
    kronecker_mul_tensor, hu, hv, Matrix.one_mulVec, Matrix.one_mulVec]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A tensor of strictly positive Gram eigenvectors is strictly positive
and attains the sum eigenvalue. -/
theorem product_positive_gram_eigenvector
    [Fintype H] [Fintype K] [Fintype M] [Fintype N]
    [DecidableEq H] [DecidableEq K] (A : Matrix H M ℝ) (B : Matrix K N ℝ)
    (u : H → ℝ) (v : K → ℝ) (s t : ℝ)
    (hu : (A * Aᵀ).mulVec u = s • u) (hv : (B * Bᵀ).mulVec v = t • v)
    (hup : ∀ i, 0 < u i) (hvp : ∀ j, 0 < v j) :
    (∀ x : H × K, 0 < u x.1 * v x.2) ∧
    (productIncidence A B * (productIncidence A B)ᵀ).mulVec
        (fun x => u x.1 * v x.2) =
      (s + t) • (fun x => u x.1 * v x.2) :=
  ⟨fun x => mul_pos (hup _) (hvp _), product_gram_eigenvector A B u v s t hu hv⟩

/-- The high shore, with binary masks 0, 9, 10, 12. -/
def high4 : Fin 4 → Q 4 :=
  ![![false, false, false, false], ![true, false, false, true],
    ![false, true, false, true], ![false, false, true, true]]

/-- The middle shore, with binary masks 1, 2, 13, 14. -/
def mid4 : Fin 4 → Q 4 :=
  ![![true, false, false, false], ![false, true, false, false],
    ![true, false, true, true], ![false, true, true, true]]

/-- Vertices in cyclic order, with no implicit graph embedding. -/
def cycle4 : Fin 8 → Q 4 :=
  ![high4 0, mid4 0, high4 1, mid4 2, high4 3, mid4 3, high4 2, mid4 1]

/-- The listed vertices induce exactly an eight-cycle in the actual cube. -/
theorem induced_eight_cycle : Function.Injective cycle4 ∧
    ∀ i j : Fin 8, (∃ k : Fin 4, BalancedCriticalSpectrum.flip (cycle4 i) k = cycle4 j) ↔
      j = i + 1 ∨ i = j + 1 := by
  decide

/-- Weighted signed incidence on actual cube vertices, in arbitrary dimension. -/
def signedIncidence [CommRing R] {n : ℕ} {I J : Type*}
    (w : Fin n → R) (h : I → Q n) (m : J → Q n) : Matrix I J R :=
  fun i j => ∑ k, if BalancedCriticalSpectrum.flip (h i) k = m j then w k * (flipSign k (h i) : R) else 0

/-- The switched matrix in the binary-mask orders of the two shores. -/
def eightMatrix [CommSemiring R] (w : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![w 0, w 1, 0, 0; w 3, 0, w 2, 0; 0, w 3, 0, w 2; 0, 0, w 0, w 1]

/-- Switching signs for the repository's false-prefix Huang convention. -/
def highSwitch : Fin 4 → ℤ := ![1, 1, -1, -1]

def midSwitch : Fin 4 → ℤ := ![1, -1, -1, 1]

/-- Every weighted signed cube edge becomes its positive coordinate weight
under these fixed signs; the equality is universal over commutative rings. -/
theorem switched_cube_incidence [CommRing R] (w : Fin 4 → R) :
    (fun i j => (highSwitch i : R) * signedIncidence w high4 mid4 i j *
      (midSwitch j : R)) = eightMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [signedIncidence, highSwitch, midSwitch, high4, mid4, eightMatrix,
      Fin.sum_univ_succ, BalancedCriticalSpectrum.flip, flipSign, Sensitivity.π, Function.update,
      funext_iff, Fin.forall_fin_succ]

/-- The explicit polynomial eigenvector, without divisions or square roots. -/
def eightVector [CommSemiring R] (w : Fin 4 → R) : Fin 4 → R :=
  ![(w 0 ^ 2 + w 1 ^ 2) * w 3, (w 2 ^ 2 + w 3 ^ 2) * w 0,
    (w 2 ^ 2 + w 3 ^ 2) * w 1, (w 0 ^ 2 + w 1 ^ 2) * w 2]

/-- The actual switched four-axis incidence saturates the sum of squares. -/
theorem eight_cycle_gram [CommSemiring R] (w : Fin 4 → R) :
    (eightMatrix w * (eightMatrix w)ᵀ).mulVec (eightVector w) =
      (∑ i, w i ^ 2) • eightVector w := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.transpose_apply,
      eightMatrix, eightVector, Fin.sum_univ_succ] <;> ring

/-- All four entries are strictly positive at every positive weighting. -/
theorem eight_vector_positive (w : Fin 4 → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ i, 0 < eightVector w i := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have h3 := hw 3
  intro i
  fin_cases i <;> simp [eightVector] <;> positivity

/-- The two-axis factor in the orders H2=(0,3), M2=(1). -/
def twoMatrix [CommSemiring R] (p q : R) : Matrix (Fin 2) (Fin 1) R := !![p; q]

/-- The two even vertices of the two-cube. -/
def high2 : Fin 2 → Q 2 := ![![false, false], ![true, true]]

/-- Product shores embedded in the actual six-cube. -/
def high6 (x : Fin 2 × Fin 4) : Q 6 := Fin.append (high2 x.1) (high4 x.2)

def mid6 : ((Fin 1 × Fin 4) ⊕ (Fin 2 × Fin 4)) → Q 6 :=
  Sum.elim (fun x => Fin.append ![true, false] (high4 x.2))
    (fun x => Fin.append (high2 x.1) (mid4 x.2))

set_option maxHeartbeats 2000000 in
-- Exhaustive finite cube incidence computation.
/-- The actual product shores are disjoint, have sizes eight and twelve,
and their induced bipartite incidence has degrees three and two. -/
theorem six_cube_geometry : Function.Injective high6 ∧ Function.Injective mid6 ∧
    (∀ x y, high6 x ≠ mid6 y) ∧
    (∀ x, (Finset.univ.filter (fun y => ∃ k : Fin 6, BalancedCriticalSpectrum.flip (high6 x) k = mid6 y)).card = 3) ∧
    (∀ y, (Finset.univ.filter (fun x => ∃ k : Fin 6, BalancedCriticalSpectrum.flip (high6 x) k = mid6 y)).card = 2) := by
  decide

/-- The six-axis product has eight high rows and twelve middle columns. -/
def sixMatrix [CommSemiring R] (p q : R) (w : Fin 4 → R) :=
  productIncidence (twoMatrix p q) (eightMatrix w)

def highSwitch6 (x : Fin 2 × Fin 4) : ℤ := highSwitch x.2

def midSwitch6 : ((Fin 1 × Fin 4) ⊕ (Fin 2 × Fin 4)) → ℤ :=
  Sum.elim (fun x => highSwitch x.2) (fun x => midSwitch x.2)

set_option maxHeartbeats 4000000 in
-- The finite entrywise signed incidence calculation has 96 entries.
/-- The Kronecker incidence is the switched signed incidence on the actual
six-cube, with no assertion about a nine-cube extension. -/
theorem switched_six_cube_incidence [CommRing R] (p q : R) (w : Fin 4 → R) :
    (fun x y => (highSwitch6 x : R) *
      signedIncidence (Fin.append ![p, q] w) high6 mid6 x y * (midSwitch6 y : R)) =
      sixMatrix p q w := by
  ext x y
  rcases x with ⟨i, j⟩
  rcases y with ⟨i', j'⟩ | ⟨i', j'⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
    norm_num [signedIncidence, highSwitch6, midSwitch6, high6, mid6, high2,
      highSwitch, midSwitch, high4, mid4, sixMatrix, productIncidence, twoMatrix,
      eightMatrix, Matrix.kroneckerMap_apply, Matrix.kronecker, Matrix.one_apply,
      Fin.sum_univ_succ, BalancedCriticalSpectrum.flip, flipSign, Sensitivity.π, Function.update, Fin.append, Fin.addCases, Fin.castLT, Fin.subNat,
      funext_iff, Fin.forall_fin_succ]

private theorem two_gram [CommSemiring R] (p q : R) :
    (twoMatrix p q * (twoMatrix p q)ᵀ).mulVec ![p, q] = (p ^ 2 + q ^ 2) • ![p, q] := by
  ext i
  fin_cases i <;> simp [twoMatrix, Matrix.mulVec, Matrix.mul_apply, dotProduct,
    Fin.sum_univ_succ] <;> ring

/-- The explicit tensor is positive and saturates the six-axis weighted norm. -/
theorem six_axis_positive_saturation (p q : ℝ) (w : Fin 4 → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hw : ∀ i, 0 < w i) :
    let A : Matrix (Fin 2 × Fin 4) ((Fin 1 × Fin 4) ⊕ (Fin 2 × Fin 4)) ℝ :=
      fun x y => (highSwitch6 x : ℝ) *
        signedIncidence (Fin.append ![p, q] w) high6 mid6 x y * (midSwitch6 y : ℝ)
    Fintype.card (Fin 2 × Fin 4) = 8 ∧
    Fintype.card ((Fin 1 × Fin 4) ⊕ (Fin 2 × Fin 4)) = 12 ∧
    (∀ x : Fin 2 × Fin 4, 0 < ![p, q] x.1 * eightVector w x.2) ∧
    (A * Aᵀ).mulVec
        (fun x => ![p, q] x.1 * eightVector w x.2) =
      (p ^ 2 + q ^ 2 + ∑ i, w i ^ 2) •
        (fun x => ![p, q] x.1 * eightVector w x.2) := by
  dsimp only
  rw [switched_six_cube_incidence]
  refine ⟨by decide, by decide, ?_⟩
  apply product_positive_gram_eigenvector _ _ _ _ _ _ (two_gram p q) (eight_cycle_gram w)
  · intro i
    fin_cases i <;> assumption
  · exact eight_vector_positive w hw

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang.WeightedEightCycleTensor
