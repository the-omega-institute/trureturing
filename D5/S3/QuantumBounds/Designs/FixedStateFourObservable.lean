/- GID: D5/S3/QuantumBounds/Designs/FixedStateFourObservable
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/FixedStateFourObservable
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Four-observable skew compression at a fixed density state. -/

import D5.S3.QuantumBounds.Designs.FixedStateWeightedCoordinates
import D5.S3.QuantumBounds.Designs.FourObservableCompression
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.PosDef

/-! The weighted covariance coordinates with their orthogonal-sum inner product. -/

noncomputable section

open scoped InnerProductSpace NNReal
open Matrix LinearMap

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs.FixedStateFourObservable

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
open SkewBlock (Four skewCanonical)
open FixedStateWeightedCoordinates (LivePair diagonalMean diagonalState)
open FixedStateObservableGram (pairing covariance alternating)
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)

variable {d : Type*} [Fintype d] [LinearOrder d]

private abbrev PairSpace (p : d → ℝ) := EuclideanSpace ℝ (LivePair p)

/-- The diagonal hyperplane and both lists of pair coordinates, with the sum inner product. -/
abbrev Space (p : d → ℝ) :=
  WithLp 2 ((diagonalMean p).ker × WithLp 2 (PairSpace p × PairSpace p))

private def spaceEquiv (p : d → ℝ) :
    Space p ≃ₗ[ℝ] FixedStateWeightedCoordinates.Coordinates p :=
  (WithLp.linearEquiv 2 ℝ _).trans
    ((LinearEquiv.refl ℝ _).prodCongr (WithLp.linearEquiv 2 ℝ _))

/-- The existing real-linear coordinate surjection into the orthogonal sum. -/
def observableCoordinates (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    selfAdjoint.submodule ℝ (Matrix d d ℂ) →ₗ[ℝ] Space p :=
  (spaceEquiv p).symm.toLinearMap ∘ₗ FixedStateWeightedCoordinates.coordinates p hp ht

/-- The oriented coefficient is the weight at the larger index minus the weight at the smaller. -/
def signedWeight (p : d → ℝ) (ij : LivePair p) : ℝ :=
  (p ij.1.1.2 - p ij.1.1.1) / (p ij.1.1.1 + p ij.1.1.2)

private def weightList (p : d → ℝ) (x : PairSpace p) : PairSpace p :=
  WithLp.toLp 2 (fun ij => signedWeight p ij * x ij)

private def block (p : d → ℝ) (x : Space p) : Space p :=
  WithLp.toLp 2 (0, WithLp.toLp 2 (weightList p x.snd.snd, -weightList p x.snd.fst))

/-- The block diagonal skew operator. Its sign agrees with the column convention
of compression, so the alternating form is the inner product with this map on the right. -/
def skewMap (p : d → ℝ) : Space p →ₗ[ℝ] Space p where
  toFun := block p
  map_add' x y := by
    apply (spaceEquiv p).injective
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : (diagonalMean p).ker) = 0 + 0
      simp
    · ext ij
      exact mul_add (signedWeight p ij) (x.snd.snd ij) (y.snd.snd ij)
    · ext ij
      change -(signedWeight p ij * (x.snd.fst ij + y.snd.fst ij)) =
        -(signedWeight p ij * x.snd.fst ij) + -(signedWeight p ij * y.snd.fst ij)
      rw [mul_add, neg_add]
  map_smul' c x := by
    apply (spaceEquiv p).injective
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : (diagonalMean p).ker) = c • 0
      simp
    · ext ij
      change signedWeight p ij * (c * x.snd.snd ij) = c * (signedWeight p ij * x.snd.snd ij)
      ring
    · ext ij
      change -(signedWeight p ij * (c * x.snd.fst ij)) = c * -(signedWeight p ij * x.snd.fst ij)
      ring

private theorem inner_skewMap (p : d → ℝ) (x y : Space p) :
    ⟪x, skewMap p y⟫_ℝ = ∑ ij : LivePair p, signedWeight p ij *
      (x.snd.fst ij * y.snd.snd ij - x.snd.snd ij * y.snd.fst ij) := by
  classical
  change ⟪x, block p y⟫_ℝ = _
  simp only [WithLp.prod_inner_apply, block, inner_zero_right,
    zero_add, PiLp.inner_apply, weightList, PiLp.neg_apply,
    RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [show x.ofLp.2.ofLp.1 ij = x.snd.fst ij from rfl,
    show x.ofLp.2.ofLp.2 ij = x.snd.snd ij from rfl]
  ring

/-- The coordinate map preserves the real pairing and realizes the imaginary pairing
by the same skew operator that is compressed in the four-frame theorem. -/
theorem pairing_orthogonal_coordinates (p : d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) (A B : selfAdjoint.submodule ℝ (Matrix d d ℂ)) :
    let x := observableCoordinates p hp ht A
    let y := observableCoordinates p hp ht B
    let z := pairing (diagonalState p hp ht) A.1 B.1
    z.re = ⟪x, y⟫_ℝ ∧ z.im = ⟪x, skewMap p y⟫_ℝ := by
  obtain ⟨hr, hi⟩ := FixedStateWeightedCoordinates.pairing_coordinates p hp ht A B
  refine ⟨?_, ?_⟩
  · rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    rw [hr, add_assoc]
    rfl
  · rw [inner_skewMap]
    exact hi

private def pairSpeed (p : d → ℝ) (ij : LivePair p) : ℝ≥0 :=
  ⟨|signedWeight p ij|, abs_nonneg _⟩

/-- Largest absolute speed, with value zero when there are no live pairs. -/
def firstSpeed (p : d → ℝ) : ℝ≥0 := Finset.univ.sup (pairSpeed p)

private theorem exists_firstPair (p : d → ℝ) (h : Nonempty (LivePair p)) :
    ∃ i, firstSpeed p = pairSpeed p i := by
  let := h
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (pairSpeed p)
  exact ⟨i, hi⟩

private def firstPair (p : d → ℝ) (h : Nonempty (LivePair p)) : LivePair p :=
  (exists_firstPair p h).choose

private def rest (p : d → ℝ) (h : Nonempty (LivePair p)) : Finset (LivePair p) :=
  by classical exact Finset.univ.erase (firstPair p h)

/-- Largest absolute speed after deleting one maximizing pair. Equal speeds
from distinct pairs are retained. The empty supremum supplies zero padding. -/
def secondSpeed (p : d → ℝ) : ℝ≥0 := by
  classical
  exact if h : Nonempty (LivePair p) then (rest p h).sup (pairSpeed p) else 0

private theorem pairSpeed_le_first (p : d → ℝ) (ij : LivePair p) :
    pairSpeed p ij ≤ firstSpeed p := Finset.le_sup (Finset.mem_univ _)

private theorem secondSpeed_le_first (p : d → ℝ) : secondSpeed p ≤ firstSpeed p := by
  classical
  unfold secondSpeed
  split
  · exact Finset.sup_le fun i _ => pairSpeed_le_first p i
  · exact zero_le

private theorem skewMap_adjoint (p : d → ℝ) : (skewMap p).adjoint = -(skewMap p) := by
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right, real_inner_comm y ((skewMap p) x),
    LinearMap.neg_apply, inner_neg_right, inner_skewMap, inner_skewMap, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem skewMap_norm_sq (p : d → ℝ) (x : Space p) :
    ‖skewMap p x‖ ^ 2 = ∑ i : LivePair p, (signedWeight p i) ^ 2 *
      ((x.snd.fst i) ^ 2 + (x.snd.snd i) ^ 2) := by
  change ‖block p x‖ ^ 2 = _
  simp only [WithLp.prod_norm_sq_eq_of_L2, block, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, norm_neg,
    EuclideanSpace.real_norm_sq_eq, weightList]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (signedWeight p i * x.snd.snd i) ^ 2 + (signedWeight p i * x.snd.fst i) ^ 2 = _
  ring

private theorem skewMap_bound (p : d → ℝ) (x : Space p) (c : ℝ≥0)
    (hc : ∀ i : LivePair p, x.snd.fst i = 0 ∧ x.snd.snd i = 0 ∨ pairSpeed p i ≤ c) :
    ‖skewMap p x‖ ≤ (c : ℝ) * ‖x‖ := by
  have hsq : ‖skewMap p x‖ ^ 2 ≤ ((c : ℝ) * ‖x‖) ^ 2 := by
    rw [skewMap_norm_sq, mul_pow, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ i : LivePair p, (c : ℝ) ^ 2 * ((x.snd.fst i) ^ 2 + (x.snd.snd i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rcases hc i with ⟨hr, hi⟩ | hb
        · simp [hr, hi]
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hb' : |signedWeight p i| ≤ (c : ℝ) := hb
          rw [← sq_abs (signedWeight p i)]
          exact pow_le_pow_left₀ (abs_nonneg _) hb' _
      _ = (c : ℝ) ^ 2 *
          ((∑ i : LivePair p, (x.snd.fst i) ^ 2) + ∑ i : LivePair p, (x.snd.snd i) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg c.coe_nonneg (norm_nonneg _))).mp hsq

open FourObservableCompression (Coordinates Frame compression)

private abbrev fourBasis := EuclideanSpace.basisFun Four ℝ

section Whitening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The matrix of the pullback of a real bilinear form by four columns. -/
private def pullbackMatrix (T : E →ₗ[ℝ] E) (M : Coordinates →ₗ[ℝ] E) : Matrix Four Four ℝ :=
  LinearMap.toMatrixOrthonormal fourBasis (M.adjoint ∘ₗ T ∘ₗ M)

private theorem pullbackMatrix_apply (T : E →ₗ[ℝ] E) (M : Coordinates →ₗ[ℝ] E) (i j : Four) :
    pullbackMatrix T M i j = ⟪M (fourBasis i), T (M (fourBasis j))⟫_ℝ := by
  rw [pullbackMatrix, LinearMap.toMatrixOrthonormal_apply_apply]
  exact M.adjoint_inner_right _ _

private theorem gram_posDef_iff (M : Coordinates →ₗ[ℝ] E) :
    (pullbackMatrix LinearMap.id M).PosDef ↔ Function.Injective M := by
  let G := pullbackMatrix LinearMap.id M
  have hG : G.toEuclideanLin = M.adjoint ∘ₗ M := by
    simp [G, pullbackMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrixOrthonormal, LinearMap.id_comp]
  have hH : G.IsHermitian := by
    change Gᴴ = G
    rw [← Matrix.star_eq_conjTranspose, show G = LinearMap.toMatrixOrthonormal
        fourBasis (M.adjoint ∘ₗ M) by simp [G, pullbackMatrix]]
    rw [← map_star]
    congr 1
    simp [LinearMap.star_eq_adjoint, LinearMap.adjoint_comp]
  have hq (v : Four → ℝ) :
      star v ⬝ᵥ (G *ᵥ v) = ‖M (WithLp.toLp 2 v)‖ ^ 2 := by
    let x : Coordinates := WithLp.toLp 2 v
    have h := congrArg (fun f : Coordinates →ₗ[ℝ] Coordinates => ⟪x, f x⟫_ℝ) hG
    change ⟪x, G.toEuclideanLin x⟫_ℝ = ⟪x, M.adjoint (M x)⟫_ℝ at h
    rw [M.adjoint_inner_right, real_inner_self_eq_norm_sq] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] at h
    exact h
  change G.PosDef ↔ _
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro h
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change M x = 0 at hx
    by_contra hn
    have hv : x.ofLp ≠ 0 := fun hzero => hn ((WithLp.ofLp_injective 2) hzero)
    have hh := h.2 (x := x.ofLp) hv
    rw [hq] at hh
    change 0 < ‖M x‖ ^ 2 at hh
    simp [hx] at hh
  · intro h
    refine ⟨hH, fun v hv => ?_⟩
    rw [hq]
    apply pow_pos (norm_pos_iff.mpr _)
    intro hzero
    have hz : WithLp.toLp 2 v = (0 : Coordinates) := h (hzero.trans (map_zero M).symm)
    exact hv (congrArg WithLp.ofLp hz)

/-- Whitening in the image of the four-column map preserves the determinant ratio. -/
private theorem whiten_pullback (T : E →ₗ[ℝ] E) (M : Coordinates →ₗ[ℝ] E)
    (hM : (pullbackMatrix LinearMap.id M).PosDef) :
    ∃ Q : Frame E, LinearMap.range Q.toLinearMap = LinearMap.range M ∧
      (pullbackMatrix T M).det / (pullbackMatrix LinearMap.id M).det = (compression T Q).det := by
  classical
  let e := LinearEquiv.ofInjective M (gram_posDef_iff M |>.mp hM)
  let index : Four ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let b := (fourBasis.toBasis.map e).reindex index
  let o := (InnerProductSpace.gramSchmidtOrthonormalBasis
    (Module.finrank_eq_card_basis b) b).reindex index.symm
  let Q : Frame E := M.range.subtypeₗᵢ.comp o.repr.symm.toLinearIsometry
  let S : Coordinates ≃ₗ[ℝ] Coordinates := e.trans o.repr.toLinearEquiv
  have hMS : M = Q.toLinearMap ∘ₗ S.toLinearMap := by
    apply LinearMap.ext
    intro x
    change M x = (o.repr.symm (o.repr (e x)) : E)
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hCong (R : E →ₗ[ℝ] E) :
      pullbackMatrix R M = (LinearMap.toMatrixOrthonormal fourBasis S.toLinearMap)ᵀ *
        compression R Q * LinearMap.toMatrixOrthonormal fourBasis S.toLinearMap := by
    let A := LinearMap.toMatrixOrthonormal fourBasis
    change _ = (A S.toLinearMap)ᵀ * A (Q.adjoint ∘ₗ R ∘ₗ Q.toLinearMap) * A S.toLinearMap
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      ← map_star, ← map_mul, ← map_mul]
    rw [pullbackMatrix, hMS, LinearMap.adjoint_comp]
    congr 1
  have hid : compression LinearMap.id Q = 1 := by
    rw [compression, LinearMap.id_comp, Q.adjoint_comp_self']
    exact map_one (LinearMap.toMatrixOrthonormal fourBasis)
  let s := (LinearMap.toMatrixOrthonormal fourBasis S.toLinearMap).det
  have hg : (pullbackMatrix LinearMap.id M).det = s ^ 2 := by
    rw [hCong, hid, Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose, pow_two]
  have ht : (pullbackMatrix T M).det = s ^ 2 * (compression T Q).det := by
    rw [hCong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    change s * (compression T Q).det * s = _
    ring
  refine ⟨Q, ?_, ?_⟩
  · have hS : LinearMap.range S.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr S.surjective
    conv_rhs => rw [hMS, LinearMap.range_comp, hS, Submodule.map_top]
  · rw [ht, hg, mul_comm, mul_div_cancel_right₀]
    exact hg ▸ hM.det_pos.ne'


end Whitening

private theorem diagonal_range_bridge (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    {r : ℝ | ∃ A : Four → Matrix d d ℂ, (∀ i, (A i).IsHermitian) ∧
      (covariance (diagonalState p hp ht) A).PosDef ∧
      (alternating (diagonalState p hp ht) A).det /
        (covariance (diagonalState p hp ht) A).det = r} =
    Set.range (fun Q : Frame (Space p) => (compression (skewMap p) Q).det) := by
  classical
  let coord := observableCoordinates p hp ht
  let T := skewMap p
  have matrices (A : Four → selfAdjoint.submodule ℝ (Matrix d d ℂ))
      (M : FourObservableCompression.Coordinates →ₗ[ℝ] Space p)
      (hM : ∀ i, M (fourBasis i) = coord (A i)) :
      covariance (diagonalState p hp ht) (fun i => (A i).1) = pullbackMatrix LinearMap.id M ∧
      alternating (diagonalState p hp ht) (fun i => (A i).1) = pullbackMatrix T M := by
    constructor
    · apply Matrix.ext
      intro i j
      simpa only [covariance, pullbackMatrix_apply, LinearMap.id_apply, hM] using
        (pairing_orthogonal_coordinates p hp ht (A i) (A j)).1
    · apply Matrix.ext
      intro i j
      simpa only [alternating, pullbackMatrix_apply, hM] using
        (pairing_orthogonal_coordinates p hp ht (A i) (A j)).2
  ext r
  constructor
  · rintro ⟨A, hA, hpos, hratio⟩
    let B : Four → selfAdjoint.submodule ℝ (Matrix d d ℂ) :=
      fun i => ⟨A i, isHermitian_iff_isSelfAdjoint.mp (hA i)⟩
    let M := fourBasis.toBasis.constr ℝ (coord ∘ B)
    obtain ⟨hG, hW⟩ := matrices B M (fourBasis.toBasis.constr_basis ℝ (coord ∘ B))
    change (covariance _ (fun i => (B i).1)).PosDef at hpos
    rw [hG] at hpos
    obtain ⟨Q, _, hQ⟩ := whiten_pullback T M hpos
    refine ⟨Q, hQ.symm.trans ?_⟩
    rw [← hG, ← hW]
    exact hratio
  · rintro ⟨Q, rfl⟩
    have hsurj : Function.Surjective coord := (spaceEquiv p).symm.surjective.comp
      (FixedStateWeightedCoordinates.coordinates_surjective p hp ht)
    choose B hB using fun i : Four => hsurj (Q (fourBasis i))
    obtain ⟨hG, hW⟩ := matrices B Q.toLinearMap fun i => (hB i).symm
    refine ⟨fun i => (B i).1, fun i => isHermitian_iff_isSelfAdjoint.mpr (B i).2, ?_, ?_⟩
    · rw [hG, gram_posDef_iff]
      exact Q.injective
    · rw [hG, hW]
      change (compression T Q).det / (compression LinearMap.id Q).det = _
      have hid : compression LinearMap.id Q = 1 := by
        rw [compression, LinearMap.id_comp, Q.adjoint_comp_self']
        exact map_one (LinearMap.toMatrixOrthonormal fourBasis)
      rw [hid, Matrix.det_one, div_one]

/-- Attainable determinant ratios at an arbitrary fixed density state are exactly the
orthogonal compression determinants of its weighted skew operator in an eigenbasis. -/
theorem fixed_state_range_bridge (ρ : DensityState d) :
    ∃ (p : d → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
      (U : Matrix.unitaryGroup d ℂ),
      let φ := (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm
      FixedStateObservableGram.densityMatrix (diagonalState p hp ht) =
        φ (FixedStateObservableGram.densityMatrix ρ) ∧
      Module.finrank ℝ (Space p) = (FixedStateObservableGram.densityMatrix ρ).rank *
        (2 * Fintype.card d - (FixedStateObservableGram.densityMatrix ρ).rank) - 1 ∧
      {r : ℝ | ∃ A : Four → Matrix d d ℂ, (∀ i, (A i).IsHermitian) ∧
        (covariance ρ A).PosDef ∧ (alternating ρ A).det / (covariance ρ A).det = r} =
      Set.range (fun Q : Frame (Space p) => (compression (skewMap p) Q).det) := by
  obtain ⟨p, hp, ht, U, hstate, hherm, hpair, hrank⟩ :=
    FixedStateWeightedCoordinates.eigenbasis_transport ρ
  let φ := (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm
  refine ⟨p, hp, ht, U, hstate, (spaceEquiv p).finrank_eq.trans hrank, ?_⟩
  rw [← diagonal_range_bridge p hp ht]
  have hG (A : Four → Matrix d d ℂ) :
      covariance (diagonalState p hp ht) (φ ∘ A) = covariance ρ A :=
    Matrix.ext fun i j => congrArg Complex.re (hpair (A i) (A j))
  have hW (A : Four → Matrix d d ℂ) :
      alternating (diagonalState p hp ht) (φ ∘ A) = alternating ρ A :=
    Matrix.ext fun i j => congrArg Complex.im (hpair (A i) (A j))
  ext r
  constructor
  · rintro ⟨A, hA, hpos, hratio⟩
    exact ⟨φ ∘ A, fun i => (hherm (A i)).mpr (hA i), (hG A).symm ▸ hpos, by rwa [hG, hW]⟩
  · rintro ⟨B, hB, hpos, hratio⟩
    let A := φ.symm ∘ B
    have e : φ ∘ A = B := funext fun i => φ.apply_symm_apply (B i)
    rw [← e, hG, hW] at hratio
    rw [← e, hG] at hpos
    refine ⟨A, fun i => (hherm (A i)).mp ?_, hpos, hratio⟩
    change ((φ ∘ A) i).IsHermitian
    rw [e]
    exact hB i

end D5.S3.QuantumBounds.Designs.FixedStateFourObservable
