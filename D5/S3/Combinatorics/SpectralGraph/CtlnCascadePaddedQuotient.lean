/- GID: D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Clique quotient identification, positive stability, and positive solvability for the padded CTLN cascade. -/

import D5.S3.Combinatorics.SpectralGraph.CtlnCascade
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadeBounds
import D5.S3.Combinatorics.SpectralGraph.CtlnCascadePositiveCore
import D5.S3.Combinatorics.SpectralGraph.CtlnCliqueBlowup
import D5.S3.LinearAlgebra.Matrix.RankOnePadding
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Matrix

/-!
# The padded CTLN cascade quotient

Weighted coordinates separate the rank-one term from the core compression.
At the fixed ratio `δ(1 - ε) / ε = k - 1`, the compression controls stability
and the positive core solution gives a positive padded solution for small `ε > 0`.
-/

namespace D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient

open Filter Matrix
open scoped BigOperators Matrix Topology
open CtlnCascade (CoreIndex hub nodeTwo nonedge weight U cascadeT cascadeShift)
open CtlnCascadePadding (paddingMetric paddedCompression resolventScalar)
open CtlnCascadeSmallParameter (PositiveStable)
open CtlnCascadeRowWeightBounds (nonedge_zero_or_one)
open CtlnCascadeUniformResolvent (cascade_uniform_resolvent)

abbrev PaddedIndex (k : ℕ) := Unit ⊕ CoreIndex k

/-- The clone has weight `K` and the core retains its cascade weights. -/
private noncomputable def paddedWeights (k : ℕ) (K : ℝ) : PaddedIndex k → ℝ :=
  Sum.elim (fun _ => K) (fun i => (weight k i : ℝ))

private noncomputable def coreWeight (k : ℕ) : CoreIndex k → ℂ :=
  fun i => (weight k i : ℂ)

private noncomputable def totalWeight (k : ℕ) (K : ℝ) : ℝ :=
  K + ∑ i : CoreIndex k, (weight k i : ℝ)

private theorem totalWeight_pos (k : ℕ) {K : ℝ} (hK : 0 < K) :
    0 < totalWeight k K :=
  add_pos_of_pos_of_nonneg hK (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- The padded non-edge matrix has a zero clone column and a clone row supported at the hub. -/
def paddedNonedge (k : ℕ) : Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  fromBlocks 0 (Matrix.of fun _ j => if j = hub k then 1 else 0) 0 (nonedge k)

/-- Weight each column of the padded non-edge matrix by its class size. -/
private noncomputable def weightedNonedge (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  paddedNonedge k * diagonal (fun j => (paddedWeights k K j : ℂ))

private noncomputable def leadingMatrix (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  vecMulVec (1 : PaddedIndex k → ℂ) (fun j => (paddedWeights k K j : ℂ))

/-- The actual padded quotient with parameters `ε` and `δ`. -/
noncomputable def paddedQuotient (k : ℕ) (K ε δ : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  (1 - (ε : ℂ)) • leadingMatrix k K + (ε : ℂ) • 1 +
    ((δ + ε : ℝ) : ℂ) • weightedNonedge k K

/-- Integral clone weights give the class quotient used by the clique blow-up. -/
theorem paddedQuotient_eq_quotientMatrix (k K : ℕ) (ε δ : ℝ) :
    paddedQuotient k (K : ℝ) ε δ =
      CtlnCascadeCliqueBlowup.quotientMatrix (Sum.elim (fun _ : Unit => K) (weight k))
        (paddedNonedge k) (ε : ℂ) (δ : ℂ) := by
  let p : PaddedIndex k → ℕ := Sum.elim (fun _ : Unit => K) (weight k)
  have hweights : (fun j => (paddedWeights k (K : ℝ) j : ℂ)) = (fun j => (p j : ℂ)) := by
    funext j
    dsimp only [p]
    cases j <;> simp [paddedWeights]
  let D := diagonal (fun j => (paddedWeights k (K : ℝ) j : ℂ))
  let J : Matrix (PaddedIndex k) (PaddedIndex k) ℂ := Matrix.of fun _ _ => 1
  have hlead : J * D = leadingMatrix k (K : ℝ) := by
    apply Matrix.ext
    intro i j
    dsimp only [J, D]
    simp only [Matrix.mul_diagonal, Matrix.of_apply, one_mul, leadingMatrix,
      Matrix.vecMulVec_apply, Pi.one_apply]
  change _ = (ε : ℂ) • 1 + ((1 - (ε : ℂ)) • J +
    ((δ : ℂ) + (ε : ℂ)) • paddedNonedge k) * diagonal (fun j => (p j : ℂ))
  rw [← hweights, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  change _ = (ε : ℂ) • 1 + ((1 - (ε : ℂ)) • (J * D) +
    ((δ : ℂ) + (ε : ℂ)) • weightedNonedge k (K : ℝ))
  rw [hlead, paddedQuotient, Complex.ofReal_add]
  ac_rfl

/-- The weighted mean on the padded coordinates. -/
private noncomputable def weightedMean (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) : ℂ :=
  (totalWeight k K : ℂ)⁻¹ * ((fun j => (paddedWeights k K j : ℂ)) ⬝ᵥ x)

/-- Send `(s,u)` to `(s - wᵀu/K, s𝟙 + u)`. -/
private noncomputable def fromCoordinates (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  fromBlocks 1 (-((K : ℂ)⁻¹) • replicateRow Unit (coreWeight k))
    (replicateCol Unit (1 : CoreIndex k → ℂ)) 1

/-- Recover the weighted mean and subtract it from the core entries. -/
private noncomputable def toCoordinates (k : ℕ) (K : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
  let meanRow := (totalWeight k K : ℂ)⁻¹ • (fun j => (paddedWeights k K j : ℂ))
  Matrix.of fun i =>
    match i with
    | .inl _ => meanRow
    | .inr i => (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) (.inr i) - meanRow

private theorem fromCoordinates_clone (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) :
    (fromCoordinates k K *ᵥ x) (.inl ()) =
      x (.inl ()) - (coreWeight k ⬝ᵥ (x ∘ Sum.inr)) / (K : ℂ) := by
  rw [fromCoordinates, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.replicateRow_mulVec_eq_const, Pi.add_apply, Pi.smul_apply,
    Function.const_apply, Function.comp_apply, smul_eq_mul, neg_mul]
  rw [div_eq_mul_inv, mul_comm ((K : ℂ)⁻¹), sub_eq_add_neg]

private theorem fromCoordinates_core (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) (i : CoreIndex k) :
    (fromCoordinates k K *ᵥ x) (.inr i) = x (.inl ()) + x (.inr i) := by
  rw [fromCoordinates, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Matrix.one_mulVec, Pi.add_apply, Function.comp_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, Pi.one_apply,
    one_mul, Function.comp_apply, Fintype.sum_unique]

private theorem toCoordinates_mean (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) :
    (toCoordinates k K *ᵥ x) (.inl ()) = weightedMean k K x := by
  change ((totalWeight k K : ℂ)⁻¹ • (fun j => (paddedWeights k K j : ℂ))) ⬝ᵥ x = _
  rw [smul_dotProduct, smul_eq_mul, weightedMean]

private theorem toCoordinates_core (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) (i : CoreIndex k) :
    (toCoordinates k K *ᵥ x) (.inr i) = x (.inr i) - weightedMean k K x := by
  change ((1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) (.inr i) -
    (totalWeight k K : ℂ)⁻¹ • (fun j => (paddedWeights k K j : ℂ))) ⬝ᵥ x = _
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, weightedMean]
  change ((1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) *ᵥ x) (.inr i) - _ = _
  rw [Matrix.one_mulVec]

/-- The weighted sum vanishes on the core-coordinate subspace, where `s = 0`. -/
private theorem weightedSum_fromCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K)
    (x : PaddedIndex k → ℂ) :
    (fun j => (paddedWeights k K j : ℂ)) ⬝ᵥ (fromCoordinates k K *ᵥ x) =
      (totalWeight k K : ℂ) * x (.inl ()) := by
  have hcast : (totalWeight k K : ℂ) = (K : ℂ) + ∑ i, coreWeight k i := by
    simp only [totalWeight, Complex.ofReal_add, Complex.ofReal_sum, coreWeight,
      Complex.ofReal_natCast]
  have hclone : (fun _ : Unit => (K : ℂ)) ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inl) =
      (K : ℂ) * (fromCoordinates k K *ᵥ x) (.inl ()) := by
    simp only [dotProduct, Fintype.sum_unique, Function.comp_apply]
  have hcore : coreWeight k ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inr) =
      (∑ i, coreWeight k i) * x (.inl ()) + coreWeight k ⬝ᵥ (x ∘ Sum.inr) := by
    simp only [dotProduct, Function.comp_apply, fromCoordinates_core, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
  have hK₀ : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  rw [Matrix.dotProduct_block]
  change ((fun _ : Unit => (K : ℂ)) ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inl)) +
    coreWeight k ⬝ᵥ ((fromCoordinates k K *ᵥ x) ∘ Sum.inr) = _
  rw [hclone, hcore, hcast, fromCoordinates_clone, mul_sub, mul_div_cancel₀ _ hK₀]
  ring

private theorem toCoordinates_mul_fromCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K) :
    toCoordinates k K * fromCoordinates k K = 1 := by
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  have hn : (totalWeight k K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (totalWeight_pos k hK).ne'
  have hmean : weightedMean k K (fromCoordinates k K *ᵥ x) = x (.inl ()) := by
    rw [weightedMean, weightedSum_fromCoordinates k hK, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  funext i
  cases i with
  | inl i => cases i; rw [toCoordinates_mean, hmean]
  | inr i => rw [toCoordinates_core, hmean, fromCoordinates_core]; ring

private theorem fromCoordinates_mul_toCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K) :
    fromCoordinates k K * toCoordinates k K = 1 :=
  mul_eq_one_comm.mp (toCoordinates_mul_fromCoordinates k hK)

private theorem leadingMatrix_conjugate (k : ℕ) {K : ℝ} (hK : 0 < K) :
    toCoordinates k K * leadingMatrix k K * fromCoordinates k K =
      fromBlocks ((totalWeight k K : ℂ) • (1 : Matrix Unit Unit ℂ)) 0 0 0 := by
  let D : Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
    fromBlocks ((totalWeight k K : ℂ) • (1 : Matrix Unit Unit ℂ)) 0 0 0
  have hlead (x : PaddedIndex k → ℂ) (i : PaddedIndex k) :
      (leadingMatrix k K *ᵥ (fromCoordinates k K *ᵥ x)) i =
        (totalWeight k K : ℂ) * x (.inl ()) := by
    rw [← weightedSum_fromCoordinates k hK x]
    simp only [leadingMatrix, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
      Pi.one_apply, one_mul]
  have hD (x : PaddedIndex k → ℂ) : D *ᵥ x =
      Sum.elim (fun a => (totalWeight k K : ℂ) * x (.inl a)) (0 : CoreIndex k → ℂ) := by
    dsimp only [D]
    rw [Matrix.fromBlocks_mulVec]
    funext i
    cases i with
    | inl a =>
        simp only [Sum.elim_inl, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
          add_zero, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    | inr i =>
        simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  have hcomm : leadingMatrix k K * fromCoordinates k K = fromCoordinates k K * D := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    simp only [← Matrix.mulVec_mulVec]
    funext i
    rw [hlead]
    cases i with
    | inl i =>
        cases i
        simp only [fromCoordinates_clone, hD, Sum.elim_inl, Sum.elim_comp_inr,
          dotProduct_zero, zero_div, sub_zero]
    | inr i =>
        simp only [fromCoordinates_core, hD, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
  change _ = D
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, toCoordinates_mul_fromCoordinates k hK,
    Matrix.one_mul]

private theorem paddingMetric_mulVec (k : ℕ) (K : ℝ) (u : CoreIndex k → ℂ) (i : CoreIndex k) :
    (paddingMetric (fun j => (weight k j : ℝ)) K *ᵥ u) i =
      u i + (coreWeight k ⬝ᵥ u) / (K : ℂ) := by
  have hcast : (fun j : CoreIndex k => ((weight k j : ℝ) : ℂ)) = coreWeight k := by
    funext j
    exact Complex.ofReal_natCast _
  have houter : (vecMulVec (1 : CoreIndex k → ℂ) (coreWeight k) *ᵥ u) i =
      coreWeight k ⬝ᵥ u := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, one_mul]
  simp only [paddingMetric, hcast, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, houter]
  rw [div_eq_mul_inv, mul_comm ((K : ℂ)⁻¹)]

private theorem paddingMetric_toCoordinates (k : ℕ) {K : ℝ} (hK : 0 < K)
    (x : PaddedIndex k → ℂ) :
    paddingMetric (fun j => (weight k j : ℝ)) K *ᵥ ((toCoordinates k K *ᵥ x) ∘ Sum.inr) =
      fun i => x (.inr i) - x (.inl ()) := by
  have hx : fromCoordinates k K *ᵥ (toCoordinates k K *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, fromCoordinates_mul_toCoordinates k hK, Matrix.one_mulVec]
  funext i
  have hclone := congrFun hx (Sum.inl ())
  have hcore := congrFun hx (Sum.inr i)
  rw [fromCoordinates_clone] at hclone
  rw [fromCoordinates_core] at hcore
  rw [paddingMetric_mulVec, Function.comp_apply]
  linear_combination hcore - hclone

private theorem paddingMetric_det_isUnit (k : ℕ) {K : ℝ} (hK : 0 < K) :
    IsUnit (paddingMetric (fun j => (weight k j : ℝ)) K).det := by
  rw [isUnit_iff_ne_zero, CtlnCascadePadding.paddingMetric_det, Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (inv_nonneg.mpr hK.le) (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))).ne'

private theorem weightedNonedge_blocks (k : ℕ) (K : ℝ) :
    weightedNonedge k K = fromBlocks 0 (Matrix.of fun _ j => if j = hub k then 1 else 0)
      0 (nonedge k * diagonal (coreWeight k)) := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simp [weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · by_cases hj : j = hub k
    · subst j
      simp [weightedNonedge, paddedNonedge, paddedWeights, Matrix.mul_diagonal, hub, weight]
    · simp [weightedNonedge, paddedNonedge, Matrix.mul_diagonal, hj]
  · simp [weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · simp [weightedNonedge, paddedNonedge, paddedWeights, Matrix.mul_diagonal, coreWeight]

section CoreDifference

open private hit from D5.S3.Combinatorics.SpectralGraph.CtlnCascade

private theorem weightedNonedge_coreDifference (k : ℕ) (K : ℝ) (x : PaddedIndex k → ℂ) :
    (fun i : CoreIndex k => (weightedNonedge k K *ᵥ x) (.inr i) -
      (weightedNonedge k K *ᵥ x) (.inl ())) = cascadeT k *ᵥ (x ∘ Sum.inr) := by
  rw [weightedNonedge_blocks, Matrix.fromBlocks_mulVec]
  funext i
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add, Matrix.mulVec,
    dotProduct, Matrix.mul_diagonal, Matrix.of_apply, cascadeT, coreWeight, hit, sub_mul,
    Finset.sum_sub_distrib]

end CoreDifference

private theorem weightedNonedge_compression (k : ℕ) {K : ℝ} (hK : 0 < K) :
    (toCoordinates k K * weightedNonedge k K * fromCoordinates k K).toBlocks₂₂ =
      (paddingMetric (fun j => (weight k j : ℝ)) K)⁻¹ * cascadeT k := by
  refine Matrix.ext_iff_mulVec.mpr fun u => ?_
  let x : PaddedIndex k → ℂ := Sum.elim (0 : Unit → ℂ) u
  let A := toCoordinates k K * weightedNonedge k K * fromCoordinates k K
  have hblock : A.toBlocks₂₂ *ᵥ u = (A *ᵥ x) ∘ Sum.inr := by
    funext i
    change (A (.inr i) ∘ Sum.inr) ⬝ᵥ u = A (.inr i) ⬝ᵥ x
    have hsplit := Matrix.dotProduct_block (A (.inr i)) x
    dsimp only [x] at hsplit ⊢
    simpa only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_zero, zero_add] using hsplit.symm
  let G := paddingMetric (fun j => (weight k j : ℝ)) K
  let y := weightedNonedge k K *ᵥ (fromCoordinates k K *ᵥ x)
  have hcore : (fromCoordinates k K *ᵥ x) ∘ Sum.inr = u := by
    funext i
    change (fromCoordinates k K *ᵥ x) (.inr i) = u i
    rw [fromCoordinates_core]
    exact zero_add (u i)
  have hG : G *ᵥ ((toCoordinates k K *ᵥ y) ∘ Sum.inr) = cascadeT k *ᵥ u := by
    dsimp only [G]
    rw [paddingMetric_toCoordinates k hK]
    dsimp only [y]
    rw [weightedNonedge_coreDifference, hcore]
  change A.toBlocks₂₂ *ᵥ u = (G⁻¹ * cascadeT k) *ᵥ u
  calc
    A.toBlocks₂₂ *ᵥ u = (A *ᵥ x) ∘ Sum.inr := hblock
    _ = (toCoordinates k K *ᵥ y) ∘ Sum.inr := by
      dsimp only [A, y]
      simp only [← Matrix.mulVec_mulVec]
    _ = G⁻¹ *ᵥ (G *ᵥ ((toCoordinates k K *ᵥ y) ∘ Sum.inr)) := by
      rw [Matrix.mulVec_mulVec _ G⁻¹ G,
        Matrix.nonsing_inv_mul G (paddingMetric_det_isUnit k hK), Matrix.one_mulVec]
    _ = (G⁻¹ * cascadeT k) *ᵥ u := by rw [hG, Matrix.mulVec_mulVec]

/-- In the weighted coordinates the limiting perturbation has lower-right block
`I + k (I + 𝟙 wᵀ/K)⁻¹ T`. -/
private theorem paddedQuotient_compression (k : ℕ) {K : ℝ} (hK : 0 < K) :
    (toCoordinates k K * (1 + (k : ℂ) • weightedNonedge k K) *
      fromCoordinates k K).toBlocks₂₂ =
      paddedCompression (cascadeT k) (fun j => (weight k j : ℝ)) (k : ℝ) K := by
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    toCoordinates_mul_fromCoordinates k hK]
  have hone : (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ).toBlocks₂₂ = 1 :=
    Matrix.submatrix_one (α := ℂ) (Sum.inr : CoreIndex k → PaddedIndex k) Sum.inr_injective
  change (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ).toBlocks₂₂ +
    (k : ℂ) • (toCoordinates k K * weightedNonedge k K *
      fromCoordinates k K).toBlocks₂₂ = _
  rw [hone, weightedNonedge_compression k hK, paddedCompression, Complex.ofReal_natCast]

private theorem positiveStable_compression (k : ℕ) (hk : 3 ≤ k) {K : ℝ}
    (hsize : 10 * (32 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ^ 14 ≤ K) :
    PositiveStable (paddedCompression (cascadeT k) (fun j => (weight k j : ℝ)) (k : ℝ) K) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hres (t : ℂ) (ht : t.re ≤ -(1 / (k : ℝ))) :
      (t • (1 : Matrix (CoreIndex k) (CoreIndex k) ℂ) - cascadeT k).det ≠ 0 ∧
        ‖resolventScalar (cascadeT k) (fun j => (weight k j : ℝ)) t‖ < K := by
    obtain ⟨hdet, hbound⟩ := cascade_uniform_resolvent k hk K hsize t ht
    rw [cascadeShift, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hdet hbound
    exact ⟨hdet, by simpa only [resolventScalar, Complex.ofReal_natCast] using hbound⟩
  exact CtlnCascadePadding.paddedCompression_det_ne_zero_of_lt
    (cascadeT k) (fun j => (weight k j : ℝ)) (k : ℝ) K hkpos
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (fun t ht => (hres t ht).1) (fun t ht => (hres t ht).2)

private noncomputable def coefficient (k : ℕ) (ε : ℝ) : ℝ :=
  1 + ((k : ℝ) - 1) / (1 - ε)

/-- At the fixed ratio `δ(1-ε)/ε = k-1`, the padded quotient is positive stable for
all sufficiently small positive `ε` at each clone weight satisfying the resolvent bound. -/
theorem positiveStable_paddedQuotient (k : ℕ) (hk : 3 ≤ k) {K : ℝ}
    (hsize : 10 * (32 : ℝ) ^ k * (16 * (k : ℝ) ^ 2 * (U k (k - 1) : ℝ)) ^ 14 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < r →
      PositiveStable (paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε))) := by
  have hbound := (cascade_uniform_resolvent k hk K hsize
    (-(1 / (k : ℝ)) : ℝ) (by simp)).2
  have hK : 0 < K := (norm_nonneg _).trans_lt hbound
  let B (ε : ℝ) : Matrix (PaddedIndex k) (PaddedIndex k) ℂ :=
    1 + (coefficient k ε : ℂ) • weightedNonedge k K
  let c (ε : ℝ) : ℂ := 1 - (ε : ℂ)
  have hcoef : ContinuousAt (coefficient k) 0 :=
    continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) (by norm_num))
  have hB : ContinuousAt B 0 := by
    dsimp only [B]
    exact continuousAt_const.add
      ((Complex.continuous_ofReal.continuousAt.comp hcoef).smul continuousAt_const)
  have hc : ContinuousAt c 0 := by
    dsimp only [c]
    exact continuousAt_const.sub Complex.continuous_ofReal.continuousAt
  have hcoef₀ : coefficient k 0 = k := by simp [coefficient]
  have ha : 0 < (c 0 * (totalWeight k K : ℂ)).re := by
    dsimp only [c]
    simpa using totalWeight_pos k hK
  have hcomp : PositiveStable (toCoordinates k K * B 0 * fromCoordinates k K).toBlocks₂₂ := by
    dsimp only [B]
    rw [hcoef₀, Complex.ofReal_natCast, paddedQuotient_compression k hK]
    exact positiveStable_compression k hk hsize
  obtain ⟨r, hr, hstable⟩ := CtlnCascadeSmallParameter.positiveStable_rankOne_small_parameter
    (leadingMatrix k K) B c (totalWeight k K : ℂ) (toCoordinates k K) (fromCoordinates k K)
    (toCoordinates_mul_fromCoordinates k hK) (fromCoordinates_mul_toCoordinates k hK)
    (leadingMatrix_conjugate k hK) hB hc ha hcomp
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun ε hε hεr => ?_⟩
  have hsplit : ((((k : ℝ) - 1) * ε / (1 - ε) + ε : ℝ) : ℂ) =
      (ε : ℂ) * (coefficient k ε : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [coefficient, div_eq_mul_inv]
    ring
  have hquot : paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) =
      c ε • leadingMatrix k K + (ε : ℂ) • B ε := by
    rw [paddedQuotient]
    dsimp only [B, c]
    rw [smul_add, smul_smul, hsplit, add_assoc]
  rw [hquot]
  exact hstable ε hε (hεr.trans_le (min_le_left _ _))

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonsingular limit with strictly positive inverse applied to ones preserves both
properties in a neighborhood of zero. -/
private theorem eventually_inverse_mulVec_one_pos (B : ℝ → Matrix ι ι ℝ)
    (hB : ContinuousAt B 0) (hdet : (B 0).det ≠ 0)
    (hpos : ∀ i, 0 < ((B 0)⁻¹ *ᵥ (1 : ι → ℝ)) i) :
    ∀ᶠ ε in 𝓝 0, (B ε).det ≠ 0 ∧ ∀ i, 0 < ((B ε)⁻¹ *ᵥ (1 : ι → ℝ)) i := by
  have hdetCont : ContinuousAt (fun ε => (B ε).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp hB
  have hInv : ContinuousAt (fun A : Matrix ι ι ℝ => A⁻¹) (B 0) := by
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet
  have hMul : Continuous (fun A : Matrix ι ι ℝ => A *ᵥ (1 : ι → ℝ)) :=
    continuous_id.matrix_mulVec continuous_const
  have hb : ContinuousAt (fun ε => (B ε)⁻¹ *ᵥ (1 : ι → ℝ)) 0 :=
    hMul.continuousAt.comp (hInv.comp hB)
  refine (hdetCont.eventually_ne hdet).and (Filter.eventually_all.mpr fun i => ?_)
  exact continuousAt_const.eventually_lt ((continuous_apply i).continuousAt.comp hb) (hpos i)

/-- The rank-one quotient has the displayed positive solution whenever `B b = 𝟙`,
`b` is strictly positive, and the weights are nonnegative. -/
private theorem positive_rankOne_solve (B : Matrix ι ι ℝ) (p b : ι → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hp : ∀ i, 0 ≤ p i) (hbpos : ∀ i, 0 < b i)
    (hb : B *ᵥ b = 1) :
    let d := ε + (1 - ε) * (p ⬝ᵥ b)
    0 < d ∧ (∀ i, 0 < b i / d) ∧
      ((1 - ε) • vecMulVec (1 : ι → ℝ) p + ε • B) *ᵥ (fun i => b i / d) = 1 := by
  let d := ε + (1 - ε) * (p ⬝ᵥ b)
  have hdot : 0 ≤ p ⬝ᵥ b := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hbpos i).le
  have hd : 0 < d := add_pos_of_pos_of_nonneg hε (mul_nonneg (sub_nonneg.mpr hε₁) hdot)
  have hR : vecMulVec (1 : ι → ℝ) p *ᵥ b = (p ⬝ᵥ b) • (1 : ι → ℝ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.one_apply, one_mul,
      Pi.smul_apply, smul_eq_mul, mul_one]
  have hscaled : (fun i => b i / d) = d⁻¹ • b := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨hd, fun i => div_pos (hbpos i) hd, ?_⟩
  change ((1 - ε) • vecMulVec (1 : ι → ℝ) p + ε • B) *ᵥ (fun i => b i / d) = 1
  simp only [hscaled, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, hR, hb]
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [show (1 - ε) * (p ⬝ᵥ b) + ε = d from add_comm _ _, inv_mul_cancel₀ hd.ne']

private theorem det_one_add_int_smul_ne_zero (A : Matrix ι ι ℤ) (k : ℕ) (hk : 1 < k) :
    (1 + (k : ℝ) • A.map (Int.castRingHom ℝ)).det ≠ 0 := by
  let D : Matrix ι ι ℤ := 1 + (k : ℤ) • A
  have mapD (R : Type) [CommRing R] :
      (Int.castRingHom R).mapMatrix D = 1 + (k : R) • A.map (Int.castRingHom R) := by
    change (Int.castRingHom R).mapMatrix (1 + (k : ℤ) • A) = _
    rw [map_add, map_one]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, map_natCast]
  have hD : D.det ≠ 0 := by
    letI : Fact (1 < k) := ⟨hk⟩
    have hmod : (Int.castRingHom (ZMod k)) D.det = 1 := by
      rw [RingHom.map_det, mapD, ZMod.natCast_self, zero_smul, add_zero, Matrix.det_one]
    intro hz
    rw [hz, map_zero] at hmod
    exact zero_ne_one hmod
  rw [← mapD ℝ, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hD

end General

private theorem nonedge_integral (k : ℕ) (i j : CoreIndex k) :
    ∃ m : ℤ, (m : ℂ) = nonedge k i j := by
  rcases nonedge_zero_or_one k i j with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

private noncomputable def coreWeighted (k : ℕ) : Matrix (CoreIndex k) (CoreIndex k) ℝ :=
  Matrix.of fun i j => (nonedge k i j).re * (weight k j : ℝ)

private theorem ofReal_coreWeighted (k : ℕ) (i j : CoreIndex k) :
    (coreWeighted k i j : ℂ) = nonedge k i j * (weight k j : ℂ) := by
  obtain ⟨m, hm⟩ := nonedge_integral k i j
  simp only [coreWeighted, Matrix.of_apply, ← hm, Complex.intCast_re, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_natCast]

private noncomputable def coreBlock (k : ℕ) (c : ℝ) : Matrix (CoreIndex k) (CoreIndex k) ℝ :=
  1 + c • coreWeighted k

private theorem coreBlock_det_ne_zero (k : ℕ) (hk : 1 < k) :
    (coreBlock k k).det ≠ 0 := by
  let A : Matrix (CoreIndex k) (CoreIndex k) ℤ := Matrix.of fun i j =>
    (nonedge_integral k i j).choose * (weight k j : ℤ)
  have hA : A.map (Int.castRingHom ℝ) = coreWeighted k := by
    apply Matrix.ext
    intro i j
    have hentry := congrArg Complex.re (nonedge_integral k i j).choose_spec
    simp only [Complex.intCast_re] at hentry
    simp only [A, Matrix.map_apply, Matrix.of_apply, coreWeighted, map_mul, map_natCast]
    rw [show (Int.castRingHom ℝ) (nonedge_integral k i j).choose = _ from hentry]
  simpa only [coreBlock, hA] using det_one_add_int_smul_ne_zero A k hk

private theorem coreBlock_map (k : ℕ) : (coreBlock k k).map Complex.ofRealHom =
    1 + (k : ℂ) • (nonedge k * diagonal (fun j => (weight k j : ℂ))) := by
  apply Matrix.ext
  intro i j
  simp only [coreBlock, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    ofReal_coreWeighted, Matrix.mul_diagonal]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private noncomputable def hubRow (k : ℕ) : Matrix Unit (CoreIndex k) ℝ :=
  Matrix.of fun _ j => if j = hub k then 1 else 0

private noncomputable def paddedWeighted (k : ℕ) : Matrix (PaddedIndex k) (PaddedIndex k) ℝ :=
  fromBlocks 0 (hubRow k) 0 (coreWeighted k)

private noncomputable def paddedPerturbation (k : ℕ) (ε : ℝ) :
    Matrix (PaddedIndex k) (PaddedIndex k) ℝ :=
  1 + coefficient k ε • paddedWeighted k

private theorem paddedPerturbation_zero (k : ℕ) :
    paddedPerturbation k 0 = fromBlocks 1 ((k : ℝ) • hubRow k) 0 (coreBlock k k) := by
  have hcoef : coefficient k 0 = (k : ℝ) := by simp [coefficient]
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [paddedPerturbation, hcoef, paddedWeighted, coreBlock, Matrix.one_apply]

private theorem paddedPerturbation_det_ne_zero (k : ℕ) (hk : 3 ≤ k) :
    (paddedPerturbation k 0).det ≠ 0 := by
  rw [paddedPerturbation_zero, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  exact coreBlock_det_ne_zero k (by omega)

private theorem exists_positive_limit_solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ y : PaddedIndex k → ℝ, (∀ i, 0 < y i) ∧ paddedPerturbation k 0 *ᵥ y = 1 := by
  obtain ⟨v, hvpos, hvℂ⟩ := CtlnCascadePositiveCore.exists_positive_core_solution k hk
  have hv : coreBlock k k *ᵥ v = 1 := by
    funext i
    apply Complex.ofReal_injective
    change Complex.ofRealHom ((coreBlock k k *ᵥ v) i) = (1 : ℂ)
    rw [RingHom.map_mulVec, coreBlock_map]
    exact congrFun hvℂ i
  have hrow : coreWeighted k (nodeTwo k) = hubRow k () := by
    funext j
    change (if j = hub k then (1 : ℂ) else 0).re * (weight k j : ℝ) = hubRow k () j
    by_cases hj : j = hub k
    · subst j
      have hweight : weight k (hub k) = 1 := rfl
      simp [hubRow, hweight]
    · simp [hubRow, hj]
  have hhub (u : Unit) : (hubRow k *ᵥ v) u = v (hub k) := by
    cases u
    simp [Matrix.mulVec, dotProduct, hubRow, ite_mul]
  have htwo : v (nodeTwo k) + (k : ℝ) * v (hub k) = 1 := by
    have h := congrFun hv (nodeTwo k)
    rw [coreBlock, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at h
    have heq : (coreWeighted k *ᵥ v) (nodeTwo k) = (hubRow k *ᵥ v) () := by
      change coreWeighted k (nodeTwo k) ⬝ᵥ v = hubRow k () ⬝ᵥ v
      rw [hrow]
    rw [heq, hhub] at h
    exact h
  let y : PaddedIndex k → ℝ := Sum.elim (fun _ => v (nodeTwo k)) v
  refine ⟨y, ?_, ?_⟩
  · rintro (u | i)
    · exact hvpos (nodeTwo k)
    · exact hvpos i
  · rw [paddedPerturbation_zero, Matrix.fromBlocks_mulVec]
    funext i
    rcases i with u | i
    · simp only [Sum.elim_inl, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Function.comp_apply, y]
      have hhub' :
          (hubRow k *ᵥ
            (Sum.elim (fun _ : Unit => v (nodeTwo k)) v ∘ Sum.inr)) u = v (hub k) := by
        cases u
        simp [Matrix.mulVec, dotProduct, hubRow, ite_mul]
      rw [hhub', Pi.one_apply]
      exact htwo
    · simp only [Sum.elim_inr, Matrix.zero_mulVec, zero_add]
      exact congrFun hv i

private theorem paddedWeighted_map (k : ℕ) (K : ℝ) :
    (paddedWeighted k).map Complex.ofReal = weightedNonedge k K := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simp [paddedWeighted, weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · by_cases hj : j = hub k
    · subst j
      simp [paddedWeighted, weightedNonedge, paddedNonedge, paddedWeights, hubRow,
        Matrix.mul_diagonal, hub, weight]
    · simp [paddedWeighted, weightedNonedge, paddedNonedge, hubRow, Matrix.mul_diagonal, hj]
  · simp [paddedWeighted, weightedNonedge, paddedNonedge, Matrix.mul_diagonal]
  · simp [paddedWeighted, weightedNonedge, paddedNonedge, paddedWeights,
      Matrix.mul_diagonal, ofReal_coreWeighted]

private theorem quotient_eq_map (k : ℕ) (K ε : ℝ) :
    ((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
      ε • paddedPerturbation k ε).map Complex.ofRealHom =
      paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) := by
  let p := paddedWeights k K
  let δ := ((k : ℝ) - 1) * ε / (1 - ε)
  have hcoeff : δ + ε = ε * coefficient k ε := by
    simp only [δ, coefficient, div_eq_mul_inv]
    ring
  change _ = (1 - (ε : ℂ)) • vecMulVec (1 : PaddedIndex k → ℂ) (fun j => (p j : ℂ)) +
    (ε : ℂ) • 1 + ((δ + ε : ℝ) : ℂ) • weightedNonedge k K
  apply Matrix.ext
  intro i j
  have hw : (paddedWeighted k i j : ℂ) = weightedNonedge k K i j :=
    congrArg (fun A : Matrix (PaddedIndex k) (PaddedIndex k) ℂ => A i j)
      (paddedWeighted_map k K)
  have h1 : ((1 : Matrix (PaddedIndex k) (PaddedIndex k) ℝ) i j : ℂ) =
      (1 : Matrix (PaddedIndex k) (PaddedIndex k) ℂ) i j := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hcoeff]
  simp only [paddedPerturbation, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, one_mul, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, h1, hw]
  ring

/-- For every nonnegative clone weight, the padded quotient at the fixed ratio `k - 1`
has a strictly positive real solution for every sufficiently small positive `ε`. -/
theorem exists_positive_paddedQuotient_solution (k : ℕ) (hk : 3 ≤ k) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < r →
      ∃ x : PaddedIndex k → ℝ, (∀ i, 0 < x i) ∧
        paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) *ᵥ
          (fun i => (x i : ℂ)) = 1 := by
  let B := paddedPerturbation k
  let p := paddedWeights k K
  have hp (i : PaddedIndex k) : 0 ≤ p i := by
    rcases i with u | i
    · exact hK
    · exact Nat.cast_nonneg _
  have hc : ContinuousAt (coefficient k) 0 :=
    continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.sub continuousAt_id) (by norm_num))
  have hB : ContinuousAt B 0 := continuousAt_const.add (hc.smul continuousAt_const)
  have hdet := paddedPerturbation_det_ne_zero k hk
  obtain ⟨y, hypos, hy⟩ := exists_positive_limit_solution k hk
  have hbase : (B 0)⁻¹ *ᵥ (1 : PaddedIndex k → ℝ) = y := by
    rw [← hy, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hnear := eventually_inverse_mulVec_one_pos B hB hdet (by rw [hbase]; exact hypos)
  obtain ⟨r, hr, hrange⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, fun ε hε hεr => ?_⟩
  have hdist : dist ε (0 : ℝ) < r := by
    simpa [Real.dist_eq, abs_of_pos hε] using hεr.trans_le (min_le_left r 1)
  obtain ⟨hdetε, hbpos⟩ := hrange hdist
  let b := (B ε)⁻¹ *ᵥ (1 : PaddedIndex k → ℝ)
  have hb : B ε *ᵥ b = 1 := by
    change B ε *ᵥ ((B ε)⁻¹ *ᵥ (1 : PaddedIndex k → ℝ)) = 1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetε),
      Matrix.one_mulVec]
  obtain ⟨_, hxpos, hx⟩ := positive_rankOne_solve (B ε) p b hε
    (hεr.le.trans (min_le_right r 1)) hp hbpos hb
  let x (i : PaddedIndex k) := b i / (ε + (1 - ε) * (p ⬝ᵥ b))
  have hsolve : ((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
      ε • paddedPerturbation k ε) *ᵥ x = 1 := hx
  refine ⟨x, hxpos, ?_⟩
  funext i
  change (paddedQuotient k K ε (((k : ℝ) - 1) * ε / (1 - ε)) *ᵥ
    (Complex.ofRealHom ∘ x)) i = (1 : ℂ)
  rw [← quotient_eq_map]
  have hmap :
      (((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
          ε • paddedPerturbation k ε).map Complex.ofRealHom *ᵥ
        (Complex.ofRealHom ∘ x)) i =
        Complex.ofRealHom ((((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ)
          (paddedWeights k K) + ε • paddedPerturbation k ε) *ᵥ x) i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
      map_sum, map_mul]
  have hi : Complex.ofRealHom
      ((((1 - ε) • vecMulVec (1 : PaddedIndex k → ℝ) (paddedWeights k K) +
        ε • paddedPerturbation k ε) *ᵥ x) i) = (1 : ℂ) := by
    have h := congrArg (fun z : ℝ => Complex.ofRealHom z) (congrFun hsolve i)
    simpa only [Pi.one_apply, map_one] using h
  exact hmap.trans hi

end D5.S3.Combinatorics.SpectralGraph.CtlnCascadePaddedQuotient
