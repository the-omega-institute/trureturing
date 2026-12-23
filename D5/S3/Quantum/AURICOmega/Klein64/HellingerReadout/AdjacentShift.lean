/- GID: D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/HellingerReadout/AdjacentShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The balanced adjacent-pair mixture of shifts has an exact positive squared Hellinger gap. -/

import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.ThreeLabels
import D5.S3.TotalVariation.Hellinger

/-! Exact single-input loss for the equal mixture of two consecutive address shifts. -/

open Matrix Unitary
open scoped ComplexOrder ComplexConjugate MatrixOrder Norms.Frobenius

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift

attribute [local instance 102] instDecidableEqFin

open RHLinalg

open Optimum
open ThreeLabels (inclusion hellinger_minimum_three)

open Polynomial

open D5.S3.Quantum.Divergence.ThreeByThreeModulusEntropy (entryModulus entryModulus_posSemidef)

def adjacentPairTarget : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/8, 1/8, 0; 1/8, 1/4, 1/8; 0, 1/8, 1/8]

def adjacentPairLambda : ℝ :=
  (1 + Real.sqrt 2 - Real.sqrt (11 - 2 * Real.sqrt 2)) / (4 * Real.sqrt 2)

private def adjacentPairScale : ℝ := 1 / (2 * Real.sqrt 2)

private def adjacentPairPositiveRoot : ℝ :=
  (1 + Real.sqrt 2 + Real.sqrt (11 - 2 * Real.sqrt 2)) / (4 * Real.sqrt 2)

private theorem adjacent_sqrt_facts :
    Real.sqrt 2 ^ 2 = 2 ∧ 0 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 ∧
    Real.sqrt (11 - 2 * Real.sqrt 2) ^ 2 = 11 - 2 * Real.sqrt 2 ∧
    0 ≤ Real.sqrt (11 - 2 * Real.sqrt 2) := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hlt : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨h2, hp, hlt, Real.sq_sqrt (by linarith), Real.sqrt_nonneg _⟩

private theorem adjacent_roots_sign :
    0 < adjacentPairScale ∧ 0 < adjacentPairPositiveRoot ∧ adjacentPairLambda < 0 := by
  obtain ⟨h2, hp, hlt, hd, hdn⟩ := adjacent_sqrt_facts
  have hneg : 1 + Real.sqrt 2 < Real.sqrt (11 - 2 * Real.sqrt 2) := by
    by_contra! h
    nlinarith [sq_nonneg (1 + Real.sqrt 2 - Real.sqrt (11 - 2 * Real.sqrt 2)),
      mul_nonneg (show 0 ≤ 1 + Real.sqrt 2 + Real.sqrt (11 - 2 * Real.sqrt 2) by positivity)
        (sub_nonneg.mpr h)]
  refine ⟨?_, ?_, ?_⟩
  · unfold adjacentPairScale
    positivity
  · unfold adjacentPairPositiveRoot
    positivity
  · unfold adjacentPairLambda
    exact div_neg_of_neg_of_pos (sub_neg.mpr hneg) (by positivity)

private theorem adjacent_root_sum :
    adjacentPairLambda + adjacentPairPositiveRoot = (1 + Real.sqrt 2) * adjacentPairScale := by
  unfold adjacentPairLambda adjacentPairPositiveRoot adjacentPairScale
  ring

private theorem adjacent_root_product :
    adjacentPairLambda * adjacentPairPositiveRoot =
      (Real.sqrt 2 - 2) * adjacentPairScale ^ 2 := by
  obtain ⟨h2, hp, _, hd, _⟩ := adjacent_sqrt_facts
  have numerator :
      (1 + Real.sqrt 2 - Real.sqrt (11 - 2 * Real.sqrt 2)) *
        (1 + Real.sqrt 2 + Real.sqrt (11 - 2 * Real.sqrt 2)) =
          4 * (Real.sqrt 2 - 2) := by
    linear_combination h2 - hd
  unfold adjacentPairLambda adjacentPairPositiveRoot adjacentPairScale
  rw [div_mul_div_comm, numerator, div_pow]
  field_simp [hp.ne']
  ring

private def adjacentPairMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  (adjacentPairScale : ℂ) • !![1, 1, 0; 1, (Real.sqrt 2 : ℂ), 1; 0, 1, 1]

private theorem adjacent_matrix_hermitian : adjacentPairMatrix.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjacentPairMatrix, Matrix.conjTranspose_apply, Complex.conj_ofReal]

private theorem adjacent_matrix_charpoly :
    adjacentPairMatrix.charpoly =
      (X - C (adjacentPairScale : ℂ)) *
        (X - C (adjacentPairLambda : ℂ)) * (X - C (adjacentPairPositiveRoot : ℂ)) := by
  let inc : ℝ →+* ℂ[X] := Polynomial.C.comp Complex.ofRealHom
  have hs : C (adjacentPairLambda : ℂ) + C (adjacentPairPositiveRoot : ℂ) =
      (1 + C (Real.sqrt 2 : ℂ)) * C (adjacentPairScale : ℂ) := by
    simpa [inc] using congrArg inc adjacent_root_sum
  have hp : C (adjacentPairLambda : ℂ) * C (adjacentPairPositiveRoot : ℂ) =
      (C (Real.sqrt 2 : ℂ) - C 2) * C (adjacentPairScale : ℂ) ^ 2 := by
    simpa [inc] using congrArg inc adjacent_root_product
  rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three]
  norm_num [Matrix.scalar_apply, adjacentPairMatrix, RingHom.mapMatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  have hc : (C (2 : ℂ) : ℂ[X]) = 2 := map_ofNat C 2
  rw [hc] at hp
  linear_combination (X - C (adjacentPairScale : ℂ)) * (X * hs - hp)

open Polynomial in
private theorem adjacent_positive_norm_square :
    ‖hermPosPart adjacent_matrix_hermitian‖ ^ 2 = 1 - adjacentPairLambda ^ 2 := by
  let h := adjacent_matrix_hermitian
  obtain ⟨hs, hp, hn⟩ := adjacent_roots_sign
  have roots := h.roots_charpoly_eq_eigenvalues
  have hs₀ := X_sub_C_ne_zero (adjacentPairScale : ℂ)
  have hp₀ := X_sub_C_ne_zero (adjacentPairPositiveRoot : ℂ)
  have hn₀ := X_sub_C_ne_zero (adjacentPairLambda : ℂ)
  rw [adjacent_matrix_charpoly, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hs₀ hn₀) hp₀),
    Polynomial.roots_mul (mul_ne_zero hs₀ hn₀)] at roots
  simp only [roots_X_sub_C, RCLike.ofReal, Function.comp_def] at roots
  have mapped := congrArg (Multiset.map (fun z : ℂ => max z.re 0 ^ 2)) roots
  have sumEq := congrArg Multiset.sum mapped
  rw [hermPosPart, frobenius_spectral_part h _]
  have formula : (∑ i, max (h.eigenvalues i) 0 ^ 2) =
      adjacentPairScale ^ 2 + adjacentPairPositiveRoot ^ 2 := by
    simpa [Multiset.map_map, Function.comp_def, Fin.sum_univ_succ, max_eq_left hs.le, max_eq_left hp.le,
      max_eq_right hn.le, add_comm, add_left_comm] using sumEq.symm
  change (∑ i, max (h.eigenvalues i) 0 ^ 2) = _
  rw [formula]
  have sumSquares :
      adjacentPairLambda ^ 2 + adjacentPairPositiveRoot ^ 2 =
        ((1 + Real.sqrt 2) * adjacentPairScale) ^ 2 -
          2 * ((Real.sqrt 2 - 2) * adjacentPairScale ^ 2) := by
    rw [← adjacent_root_sum, ← adjacent_root_product]
    ring
  obtain ⟨sq2, pos2, _, _, _⟩ := adjacent_sqrt_facts
  have scaleSquare : adjacentPairScale ^ 2 = 1 / 8 := by
    unfold adjacentPairScale
    rw [div_pow, mul_pow, sq2]
    norm_num
  nlinarith [sumSquares, scaleSquare,
    congrArg (fun x : ℝ => x * adjacentPairScale ^ 2) sq2]

private theorem adjacent_matrix_entries :
    (symmetricRoots adjacentPairTarget).map Complex.ofReal = adjacentPairMatrix := by
  obtain ⟨ht, hp, _, _, _⟩ := adjacent_sqrt_facts
  have hs : Real.sqrt (1 / 8 : ℝ) = adjacentPairScale := by
    have hsq : adjacentPairScale ^ 2 = 1 / 8 := by
      unfold adjacentPairScale
      rw [div_pow, mul_pow, ht]
      norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 8),
      Real.sqrt_nonneg (1 / 8), adjacent_roots_sign.1]
  have half : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 4),
      Real.sqrt_nonneg (1 / 4)]
  have diag : adjacentPairScale * Real.sqrt 2 = 1 / 2 := by
    unfold adjacentPairScale
    field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetricRoots, adjacentPairTarget, adjacentPairMatrix, hs, half, ← Complex.ofReal_mul,
      diag]

theorem adjacent_pair_three_minimum :
    ∃ Y : Matrix (Fin 3) (Fin 3) ℂ, Density Y ∧
      hellingerSq adjacentPairTarget (physicalReadout Y) =
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ∧
      ∀ Z : Matrix (Fin 3) (Fin 3) ℂ, Density Z →
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ≤
          hellingerSq adjacentPairTarget (physicalReadout Z) := by
  have hp : ∀ i j, 0 ≤ adjacentPairTarget i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [adjacentPairTarget]
  have total : ∑ i, ∑ j, adjacentPairTarget i j = 1 := by
    norm_num [adjacentPairTarget, Fin.sum_univ_succ]
  obtain ⟨h, Y, hY, exactY, minimum⟩ :=
    hellinger_minimum_three (Function.Embedding.refl (Fin 3)) adjacentPairTarget hp total
      (fun i j outside => by simp at outside)
  have normEq : ‖hermPosPart h‖ = Real.sqrt (1 - adjacentPairLambda ^ 2) := by
    have heq : ‖hermPosPart h‖ ^ 2 = 1 - adjacentPairLambda ^ 2 := by
      have transport {A B : Matrix (Fin 3) (Fin 3) ℂ} (e : A = B)
          (ha : A.IsHermitian) (hb : B.IsHermitian) :
          ‖hermPosPart ha‖ = ‖hermPosPart hb‖ := by subst e; rfl
      rw [transport adjacent_matrix_entries h adjacent_matrix_hermitian]
      exact adjacent_positive_norm_square
    rw [← heq, Real.sqrt_sq (norm_nonneg _)]
  rw [normEq] at exactY
  exact ⟨Y, hY, exactY, fun Z hZ => exactY ▸ minimum Z hZ⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem sum_range {α : Type} [AddCommMonoid α] (e : Fin 3 ↪ ι) (f : ι → α)
    (hz : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ a, f (e a) := by
  classical
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ missing
  exact hz x (by simpa [Finset.mem_map, Set.mem_range] using missing)

omit [DecidableEq ι] in
private theorem sum_matrix_range {α : Type} [AddCommMonoid α] (e : Fin 3 ↪ ι)
    (f : ι → ι → α) (hz : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → f i j = 0) :
    ∑ i, ∑ j, f i j = ∑ a, ∑ b, f (e a) (e b) := by
  rw [sum_range e (fun i => ∑ j, f i j) (fun i hi => by simp [hz i _ (Or.inl hi)])]
  exact Finset.sum_congr rfl (fun a _ => sum_range e _ (fun j hj => hz _ j (Or.inr hj)))

omit [Fintype ι] [DecidableEq ι] in
private def extendTable {α : Type} [Zero α] (e : Fin 3 ↪ ι)
    (p : Matrix (Fin 3) (Fin 3) α) : Matrix ι ι α :=
  fun i j => Function.extend (fun a : Fin 3 × Fin 3 => (e a.1, e a.2))
    (fun a => p a.1 a.2) 0 (i,j)

omit [Fintype ι] [DecidableEq ι] in
private theorem extend_table_entry {α : Type} [Zero α] (e : Fin 3 ↪ ι)
    (p : Matrix (Fin 3) (Fin 3) α) (a b : Fin 3) :
    extendTable e p (e a) (e b) = p a b := by
  have inj : Function.Injective (fun c : Fin 3 × Fin 3 => (e c.1, e c.2)) :=
    fun _ _ h => Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  exact inj.extend_apply _ _ (a,b)

omit [Fintype ι] [DecidableEq ι] in
private theorem extend_table_zero {α : Type} [Zero α] (e : Fin 3 ↪ ι)
    (p : Matrix (Fin 3) (Fin 3) α) (i j : ι)
    (hz : i ∉ Set.range e ∨ j ∉ Set.range e) : extendTable e p i j = 0 := by
  apply Function.extend_apply'
  rintro ⟨⟨a,b⟩, eq⟩
  exact hz.elim (fun h => h ⟨a, congrArg Prod.fst eq⟩) (fun h => h ⟨b, congrArg Prod.snd eq⟩)

omit [Fintype ι] in
private theorem extend_matrix_eq (e : Fin 3 ↪ ι) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    extendTable e Y = inclusion e * Y * (inclusion e)ᴴ := by
  have zero (i : ι) (h : i ∉ Set.range e) (a : Fin 3) : inclusion e i a = 0 := by
    unfold inclusion
    exact ite_eq_right (fun eq => h ⟨a, eq.symm⟩)
  ext i j
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      simp [extend_table_entry, Matrix.mul_apply, Matrix.conjTranspose_apply, inclusion,
        e.injective.eq_iff]
    · rw [extend_table_zero e Y i j (Or.inr hj)]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, zero j hj]
  · rw [extend_table_zero e Y i j (Or.inl hi)]
    simp [Matrix.mul_apply, zero i hi]

private theorem extend_density (e : Fin 3 ↪ ι) (Y : Matrix (Fin 3) (Fin 3) ℂ)
    (hY : Density Y) : Density (extendTable e Y) := by
  refine ⟨?_, ?_⟩
  · rw [extend_matrix_eq]
    exact hY.1.mul_mul_conjTranspose_same _
  · rw [← hY.2, Matrix.trace, Matrix.trace, sum_range e _ (fun i hi => by
      exact extend_table_zero e Y i i (Or.inl hi))]
    exact Finset.sum_congr rfl (fun a _ => extend_table_entry e Y a a)

private theorem extend_norm (e : Fin 3 ↪ ι) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖extendTable e Y‖ = ‖Y‖ := by
  have heq : ‖extendTable e Y‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [frobenius_sq, frobenius_sq, sum_matrix_range e _ (fun i j hz => by
      rw [extend_table_zero e Y i j hz, norm_zero, zero_pow (by decide)])]
    simp [extend_table_entry]
  nlinarith [norm_nonneg (extendTable e Y), norm_nonneg Y]

private theorem submatrix_norm_bound (e : Fin 3 ↪ ι) (Y : Matrix ι ι ℂ) :
    ‖Y.submatrix e e‖ ≤ ‖Y‖ := by
  rw [← extend_norm e]
  apply le_of_sq_le_sq _ (norm_nonneg Y)
  rw [frobenius_sq, frobenius_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hi : i ∈ Set.range e
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [extend_table_entry]
      rfl
    · simp [extend_table_zero _ _ _ _ (Or.inr hj)]
  · simp [extend_table_zero _ _ _ _ (Or.inl hi)]

omit [DecidableEq ι] in
private theorem extend_affinity (e : Fin 3 ↪ ι) (p : Matrix (Fin 3) (Fin 3) ℝ)
    (Y : Matrix ι ι ℂ) :
    affinity (symmetricRoots (extendTable e p)) Y =
      affinity (symmetricRoots p) (Y.submatrix e e) := by
  rw [affinity, affinity]
  rw [sum_matrix_range e _ (fun i j hz => by
    simp [symmetricRoots, extend_table_zero e p i j hz, extend_table_zero e p j i hz.symm])]
  simp [symmetricRoots, extend_table_entry, Matrix.submatrix_apply]

private theorem extend_readout_score (e : Fin 3 ↪ ι) (p : Matrix (Fin 3) (Fin 3) ℝ)
    (Y : Matrix (Fin 3) (Fin 3) ℂ) (hY : Density Y) :
    hellingerSq (extendTable e p) (physicalReadout (extendTable e Y)) =
      hellingerSq p (physicalReadout Y) := by
  have hE := extend_density e Y hY
  have denom : tracePair (extendTable e Y) (extendTable e Y) = tracePair Y Y := by
    rw [norm_diagonal_sum _ hE.1.isHermitian, norm_diagonal_sum _ hY.1.isHermitian,
      extend_norm]
  rw [hellingerSq, hellingerSq, sum_matrix_range e _ (fun i j hz => by
    rw [extend_table_zero e p i j hz, zero_mul, Real.sqrt_zero])]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change Real.sqrt (extendTable e p (e a) (e b) *
    (‖extendTable e Y (e a) (e b)‖ ^ 2 / tracePair (extendTable e Y) (extendTable e Y))) =
      Real.sqrt (p a b * (‖Y a b‖ ^ 2 / tracePair Y Y))
  rw [denom, extend_table_entry, extend_table_entry]

private def pairVector (shift : Bool) : Fin 3 → ℂ :=
  if shift then ![0,1,1] else ![1,1,0]

def neighboringPairDensity (shift : Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec (pairVector shift) (star (pairVector shift))

theorem neighboring_pair_density (shift : Bool) : Density (neighboringPairDensity shift) := by
  refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0 : ℝ) ≤ 1/2), ?_⟩
  cases shift <;> norm_num [neighboringPairDensity, pairVector, Matrix.vecMulVec, Matrix.trace,
    Fin.sum_univ_succ, Complex.real_smul, Pi.star_apply]

theorem neighboring_pair_changes : neighboringPairDensity false ≠ neighboringPairDensity true := by
  intro h
  have corner := congrFun (congrFun h 0) 0
  norm_num [neighboringPairDensity, pairVector, Matrix.vecMulVec, Complex.real_smul,
    Pi.star_apply] at corner

private theorem adjacent_pair_mixture :
    adjacentPairTarget =
      (1 / 2 : ℝ) •
        (physicalReadout (neighboringPairDensity false) +
          physicalReadout (neighboringPairDensity true)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [adjacentPairTarget, physicalReadout, neighboringPairDensity, pairVector,
      Matrix.mul_apply, Matrix.vecMulVec, Matrix.trace, Fin.sum_univ_succ,
      Complex.real_smul, Pi.star_apply, ← Complex.ofReal_mul, Complex.norm_real]


/-- The equally weighted readout mixture of consecutive balanced pairs. -/
def adjacentPairShiftTarget (e : Fin 3 ↪ ι) : Matrix ι ι ℝ :=
  extendTable e ((1 / 2 : ℝ) •
    (physicalReadout (neighboringPairDensity false) +
      physicalReadout (neighboringPairDensity true)))

private theorem adjacent_pair_shift_minimum_core (e : Fin 3 ↪ ι) :
    ∃ Y : Matrix ι ι ℂ, Density Y ∧
      hellingerSq (adjacentPairShiftTarget e) (physicalReadout Y) =
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ∧
      ∀ Z : Matrix ι ι ℂ, Density Z →
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ≤
          hellingerSq (adjacentPairShiftTarget e) (physicalReadout Z) := by
  simp only [adjacentPairShiftTarget, ← adjacent_pair_mixture]
  obtain ⟨Y, hY, yValue, _⟩ := adjacent_pair_three_minimum
  refine ⟨extendTable e Y, extend_density e Y hY, ?_, fun Z hZ => ?_⟩
  · exact (extend_readout_score e adjacentPairTarget Y hY).trans yValue
  obtain ⟨Q, hQ, same⟩ := density_to_psd_sphere Z hZ
  have hp : ∀ i j, 0 ≤ extendTable e adjacentPairTarget i j := by
    intro i j
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        obtain ⟨b, rfl⟩ := hj
        rw [extend_table_entry]
        fin_cases a <;> fin_cases b <;> norm_num [adjacentPairTarget]
      · simp [extend_table_zero _ _ _ _ (Or.inr hj)]
    · simp [extend_table_zero _ _ _ _ (Or.inl hi)]
  rw [← same, normal_affinity _ hp Q hQ, extend_affinity]
  let C := entryModulus (Q.submatrix e e)
  have Cpsd : C.PosSemidef := entryModulus_posSemidef (hQ.1.submatrix e)
  have normC : ‖C‖ ≤ 1 := by
    have hnorm : ‖C‖ = ‖Q.submatrix e e‖ := by
      have eSq : ‖C‖ ^ 2 = ‖Q.submatrix e e‖ ^ 2 := by
        rw [frobenius_sq, frobenius_sq]
        simp [C, entryModulus, Complex.norm_real]
      nlinarith [norm_nonneg C, norm_nonneg (Q.submatrix e e)]
    rw [hnorm, ← hQ.2]
    exact submatrix_norm_bound e Q
  have pair : tracePair adjacentPairMatrix C =
      affinity (symmetricRoots adjacentPairTarget) (Q.submatrix e e) := by
    rw [← adjacent_matrix_entries, trace_pair_entry, affinity]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : Q (e j) (e i) = conj (Q (e i) (e j)) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrFun (congrFun hQ.1.isHermitian.eq (e j)) (e i)).symm
    simp [C, entryModulus, Matrix.submatrix_apply, hij,
      ← Complex.ofReal_mul]
  have sqrtNorm : ‖hermPosPart adjacent_matrix_hermitian‖ =
      Real.sqrt (1 - adjacentPairLambda ^ 2) := by
    rw [← adjacent_positive_norm_square, Real.sqrt_sq (norm_nonneg _)]
  have bound := spectral_bound_all adjacent_matrix_hermitian C Cpsd
  rw [pair, sqrtNorm] at bound
  have mulBound :=
    mul_le_mul_of_nonneg_left normC (Real.sqrt_nonneg (1 - adjacentPairLambda ^ 2))
  rw [mul_one] at mulBound
  linarith

private theorem density_readout_probability (Y : Matrix ι ι ℂ) (hY : Density Y) :
    (∀ i j, 0 ≤ physicalReadout Y i j) ∧ ∑ i, ∑ j, physicalReadout Y i j = 1 := by
  obtain ⟨Q, hQ, hSame⟩ := density_to_psd_sphere Y hY
  rw [← hSame]
  have hDen : (Q * Q).trace.re = 1 := by
    change tracePair Q Q = 1
    rw [norm_diagonal_sum Q hQ.1.isHermitian, hQ.2, one_pow]
  constructor
  · intro i j
    unfold physicalReadout
    rw [hDen, div_one]
    positivity
  · simp only [physicalReadout, hDen, div_one, ← frobenius_sq, hQ.2, one_pow]

private theorem adjacent_target_probability (e : Fin 3 ↪ ι) :
    (∀ i j, 0 ≤ adjacentPairShiftTarget e i j) ∧
      ∑ i, ∑ j, adjacentPairShiftTarget e i j = 1 := by
  simp only [adjacentPairShiftTarget, ← adjacent_pair_mixture]
  constructor
  · intro i j
    by_cases hi : i ∈ Set.range e
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        obtain ⟨b, rfl⟩ := hj
        rw [extend_table_entry]
        fin_cases a <;> fin_cases b <;> norm_num [adjacentPairTarget]
      · rw [extend_table_zero _ _ _ _ (Or.inr hj)]
    · rw [extend_table_zero _ _ _ _ (Or.inl hi)]
  · rw [sum_matrix_range e _ (fun i j h => extend_table_zero e adjacentPairTarget i j h)]
    simp only [extend_table_entry]
    norm_num [Fin.sum_univ_three, adjacentPairTarget]

omit [DecidableEq ι] in
private theorem readout_hellinger_le_tv (p q : Matrix ι ι ℝ)
    (hp : (∀ i j, 0 ≤ p i j) ∧ ∑ i, ∑ j, p i j = 1)
    (hq : (∀ i j, 0 ≤ q i j) ∧ ∑ i, ∑ j, q i j = 1) :
    hellingerSq p q ≤ D5.S3.TotalVariation.Pinsker.totalVariation
      (fun a : ι × ι => p a.1 a.2) (fun a : ι × ι => q a.1 a.2) := by
  let p' : ι × ι → ℝ := fun a => p a.1 a.2
  let q' : ι × ι → ℝ := fun a => q a.1 a.2
  have hp' : (∀ a, 0 ≤ p' a) ∧ ∑ a, p' a = 1 :=
    ⟨fun a => hp.1 a.1 a.2, by simpa [p', Fintype.sum_prod_type] using hp.2⟩
  have hq' : (∀ a, 0 ≤ q' a) ∧ ∑ a, q' a = 1 :=
    ⟨fun a => hq.1 a.1 a.2, by simpa [q', Fintype.sum_prod_type] using hq.2⟩
  have between := D5.S3.TotalVariation.Hellinger.hellinger_sq_div_two_le_total_variation p' q'
  rw [D5.S3.TotalVariation.Hellinger.hellinger_sq_eq_two_sub p' q' hp' hq'] at between
  have eq : 1 - D5.S3.TotalVariation.Bhattacharyya.bhattacharyya p' q' = hellingerSq p q := by
    simp only [D5.S3.TotalVariation.Bhattacharyya.bhattacharyya, Fintype.sum_prod_type,
      hellingerSq, p', q']
  rw [mul_div_cancel_left₀ _ (by norm_num), eq] at between
  exact between

/-- The exact squared Hellinger optimum also bounds the total variation of every physical output. -/
theorem adjacent_pair_shift_minimum (e : Fin 3 ↪ ι) :
    ∃ Y : Matrix ι ι ℂ, Density Y ∧
      hellingerSq (adjacentPairShiftTarget e) (physicalReadout Y) =
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ∧
      ∀ Z : Matrix ι ι ℂ, Density Z →
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ≤
          hellingerSq (adjacentPairShiftTarget e) (physicalReadout Z) ∧
        1 - Real.sqrt (1 - adjacentPairLambda ^ 2) ≤
          D5.S3.TotalVariation.Pinsker.totalVariation
            (fun a : ι × ι => adjacentPairShiftTarget e a.1 a.2)
            (fun a : ι × ι => physicalReadout Z a.1 a.2) := by
  obtain ⟨Y, hY, value, lower⟩ := adjacent_pair_shift_minimum_core e
  refine ⟨Y, hY, value, fun Z hZ => ⟨lower Z hZ, ?_⟩⟩
  exact (lower Z hZ).trans (readout_hellinger_le_tv _ _ (adjacent_target_probability e)
    (density_readout_probability Z hZ))

end D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.AdjacentShift
