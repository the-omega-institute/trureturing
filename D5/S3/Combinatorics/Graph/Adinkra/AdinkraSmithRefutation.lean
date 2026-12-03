/- GID: D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.claim; result=D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.result; claim=D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.claim
   digest: The five-color Adinkra prism refutes Conjecture 3 of Iga, Klivans, Kostiuk and Yuen. -/

import D5.S3.Combinatorics.Graph.Adinkra.AdinkraPrismGraph
import D5.S3.LinearAlgebra.Matrix.AdinkraPrism
import D5.S3.LinearAlgebra.Matrix.PolynomialSmithObstruction

open Matrix Polynomial
open scoped BigOperators

namespace AdinkraSmithRefutation

/-- The signed adjacency matrix for one color in §6.1 of arXiv:2202.02821v1. -/
def colorMatrix {W : Type*} [DecidableEq W] {N : ℕ}
    (neighbor : Fin N → W → W) (sign : Fin N → W → ℤ) (c : Fin N) : Matrix W W ℤ :=
  Matrix.of fun v w => if neighbor c v = w then sign c v else 0

/-- The degree matrix uses the ordinary, unsigned degree (N). -/
def signedLaplacian {W : Type*} [DecidableEq W] {N : ℕ}
    (neighbor : Fin N → W → W) (sign : Fin N → W → ℤ) : Matrix W W ℤ :=
  (N : ℤ) • (1 : Matrix W W ℤ) - ∑ c, colorMatrix neighbor sign c

/-- §6.2 specializes the colored Laplacian by giving the distinguished color weight
`X` and every other color weight one. The diagonal is the sum of the color weights. -/
noncomputable def polynomialLaplacian {W : Type*} [DecidableEq W] {N : ℕ}
    (neighbor : Fin N → W → W) (sign : Fin N → W → ℤ) (distinguished : Fin N) :
    Matrix W W ℤ[X] :=
  let weight (c : Fin N) : ℤ[X] := if c = distinguished then X else 1
  (∑ c, weight c) • (1 : Matrix W W ℤ[X]) -
    ∑ c, weight c • (colorMatrix neighbor sign c).map C

/-- Row and column operations over the input ring exhibit these ordered Smith factors. -/
def HasSmithFactors {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (factors : Fin n → R) : Prop :=
  ∃ (U V : Matrix (Fin n) (Fin n) R),
    IsUnit U.det ∧ IsUnit V.det ∧ U * M * V = diagonal factors ∧
      ∀ ⦃i j⦄, i ≤ j → factors i ∣ factors j

/-- The first half of the factors are one. -/
def halfFactors {R : Type*} [One R] (n : ℕ) (tail : R) (i : Fin n) : R :=
  if i.val < n / 2 then 1 else tail

def integerFactors (n N : ℕ) : Fin n → ℤ :=
  halfFactors n ((N : ℤ)^2 - N)

noncomputable def polynomialFactors (n N : ℕ) : Fin n → ℤ[X] :=
  halfFactors n
    (C (2 * ((N : ℤ) - 1)) * X + C (((N : ℤ) - 1) * ((N : ℤ) - 2)))

/-- The existence clause of Conjecture 3. Encode paper colors `2,…,N,1` in
`Fin (q+1)` order, so `Fin.last q` is the paper's distinguished color 1. -/
def existenceClaim : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (G : SimpleGraph W)
    (neighbor : Fin (q + 1) → W → W) (sign : Fin (q + 1) → W → ℤ)
    (height : W → ℤ) (order : W ≃ Fin (Fintype.card W)),
    AdinkraPrismGraph.IsAdinkra G neighbor sign height →
    HasSmithFactors (Matrix.reindex order order (signedLaplacian neighbor sign))
      (integerFactors (Fintype.card W) (q + 1)) →
    Matrix.HasSmithNormalForm
      (Matrix.reindex order order (polynomialLaplacian neighbor sign (Fin.last q)))

/-- Conjecture 3 of Iga–Klivans–Kostiuk–Yuen, arXiv:2202.02821v1, p. 33,
including both existence and the specified polynomial factors. -/
def claim : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (G : SimpleGraph W)
    (neighbor : Fin (q + 1) → W → W) (sign : Fin (q + 1) → W → ℤ)
    (height : W → ℤ) (order : W ≃ Fin (Fintype.card W)),
    AdinkraPrismGraph.IsAdinkra G neighbor sign height →
    HasSmithFactors (Matrix.reindex order order (signedLaplacian neighbor sign))
      (integerFactors (Fintype.card W) (q + 1)) →
    HasSmithFactors (Matrix.reindex order order (polynomialLaplacian neighbor sign (Fin.last q)))
      (polynomialFactors (Fintype.card W) (q + 1))

namespace Prism

open AdinkraPrismGraph

private theorem base_matrix_eq : A = AdinkraPrism.baseA := A_eq_blocks

/-- The graph, determinant and rank lanes refer to the same polynomial matrix. -/
private theorem polynomial_matrix_eq : M = AdinkraPrism.exampleMatrix := by
  simp [M, AdinkraPrism.exampleMatrix, AdinkraPrism.prism, AdinkraPrism.prismBlocks, base_matrix_eq]

/-- The graph lane's integer matrix is the signed Laplacian of the witness. -/
private theorem integer_laplacian_eq : signedLaplacian step sign = L := by
  rw [L_eq, C_eq_sum]
  change (5 : ℤ) • (1 : Matrix Vertex Vertex ℤ) - _ = _
  congr 1
  ext i j
  simp [Matrix.one_apply, Matrix.ofNat_apply]

/-- The graph lane's polynomial matrix is exactly the source lift with the prism matching
carrying the indeterminate. -/
private theorem polynomial_laplacian_eq : polynomialLaplacian step sign (Fin.last 4) = M := by
  let weight (c : Fin 5) : ℤ[X] := if c = Fin.last 4 then X else 1
  have hlast : weight (Fin.last 4) = X := ite_eq_left rfl
  have hother (c : Fin 4) : weight c.castSucc = 1 := ite_eq_right (Fin.castSucc_ne_last c)
  have hweight : (∑ c, weight c) = X + 4 := by
    rw [Fin.sum_univ_castSucc]
    simp only [hlast, hother, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact add_comm _ _
  let lift : Matrix Vertex Vertex ℤ →+* Matrix Vertex Vertex ℤ[X] := Polynomial.C.mapMatrix
  have hadj :
      (∑ c, weight c • lift (colorAdj c)) =
        (X : ℤ[X]) • lift (colorAdj prismColor) + lift (∑ c : Fin 4, colorAdj c.castSucc) := by
    rw [Fin.sum_univ_castSucc, map_sum]
    simp only [hlast, hother, one_smul, ← show Fin.last 4 = prismColor from rfl, add_comm]
  change (∑ c, weight c) • (1 : Matrix Vertex Vertex ℤ[X]) -
    (∑ c, weight c • lift (colorAdj c)) = M
  rw [hweight, hadj, M_eq]
  rfl

private theorem factors_eq :
    smithFactors ∘ vertexOrder.symm = integerFactors 16 5 := by
  funext i
  fin_cases i <;> decide

/-- The witness has the precise integer factors required by Conjecture 3. -/
private theorem integer_smith_factors :
    HasSmithFactors (Matrix.reindex vertexOrder vertexOrder (signedLaplacian step sign))
      (integerFactors 16 5) := by
  rw [integer_laplacian_eq, ← factors_eq]
  let reindex := Matrix.reindexRingEquiv ℤ vertexOrder
  obtain ⟨hU, hV, hD, hchain⟩ := integerSmith
  refine ⟨reindex U, reindex V, ?_, ?_, ?_, fun {i j} => hchain i j⟩
  · simpa only [reindex, coe_reindexRingEquiv, det_reindex_self] using hU
  · simpa only [reindex, coe_reindexRingEquiv, det_reindex_self] using hV
  · change reindex U * reindex L * reindex V = diagonal (smithFactors ∘ vertexOrder.symm)
    rw [← map_mul, ← map_mul, hD]
    exact Matrix.submatrix_diagonal_equiv smithFactors vertexOrder.symm

private theorem reindexed_rank (t : ZMod 2) :
    ((Matrix.reindex vertexOrder vertexOrder M).map (AdinkraPrism.modTwo t)).rank =
      ((AdinkraPrism.modTwo t).mapMatrix AdinkraPrism.exampleMatrix).rank := by
  rw [polynomial_matrix_eq]
  exact Matrix.rank_reindex vertexOrder vertexOrder
    (AdinkraPrism.exampleMatrix.map (AdinkraPrism.modTwo t))

/-- The witness's polynomial lift has no Smith normal form over `ℤ[X]`. -/
private theorem polynomial_no_smith :
    ¬ (Matrix.reindex vertexOrder vertexOrder (polynomialLaplacian step sign (Fin.last 4))).HasSmithNormalForm := by
  rw [polynomial_laplacian_eq]
  let T := Matrix.reindex vertexOrder vertexOrder M
  let ρ := Int.castRingHom (ZMod 2)
  have hzero : (T.map (eval₂RingHom ρ (0 : ZMod 2))).rank = 4 :=
    (reindexed_rank 0).trans AdinkraPrism.example_rank_zero
  have hone : (T.map (eval₂RingHom ρ (1 : ZMod 2))).rank = 8 :=
    (reindexed_rank 1).trans AdinkraPrism.example_rank_one
  have hdet_eq : T.det = AdinkraPrism.exampleMatrix.det :=
    (det_reindex_self vertexOrder M).trans (congrArg Matrix.det polynomial_matrix_eq)
  have hdegree : T.det.natDegree = 8 :=
    by
      rw [hdet_eq, AdinkraPrism.example_det, natDegree_pow, natDegree_linear]
      norm_num
  have hdet : T.det ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hdegree
    omega
  refine Matrix.not_hasSmithNormalForm_of_evalTwo_rank_drop T ρ 0 1 hdet ?_ ?_
  · rw [hzero, hdegree]
    decide
  · rw [hzero, hone]
    decide

end Prism

/-- The existence clause already fails on a connected Adinkra. -/
private theorem existence_refuted : ¬ existenceClaim := by
  intro h
  open AdinkraPrismGraph in
  exact Prism.polynomial_no_smith
    (h Vertex 4 graph step sign height vertexOrder isAdinkra Prism.integer_smith_factors)

/-- Literal negation of Conjecture 3, with the same witness as the existence refutation. -/
theorem result : ¬ claim := by
  intro h
  apply existence_refuted
  intro W _ _ q G neighbor sign height order hAdinkra hInteger
  obtain ⟨U, V, hU, hV, hdiag, hchain⟩ := h W q G neighbor sign height order hAdinkra hInteger
  exact ⟨U, V, polynomialFactors (Fintype.card W) (q + 1), hU, hV, hdiag, hchain⟩

end AdinkraSmithRefutation
