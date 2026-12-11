/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/CentredEndpointPhysicalWitness
   generality: I
   mirror-B: none(waiver:internal proof dependency of CentredOverlapEndpointRanks)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complex Gram construction of the actual trace-one density from real shared diagonal frames. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
import D5.S3.Quantum.Matrix.CartesianVariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.PosDef

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability

open Matrix Finset Unitary
open scoped ComplexOrder

noncomputable section


open Matrix
open scoped ComplexOrder

namespace GramReadings

variable {K : Type*} [Fintype K]

private def rowOuter (u : K → ℂ) : Matrix K K ℂ := vecMulVec (star u) u

private theorem rowOuter_psd (u : K → ℂ) : (rowOuter u).PosSemidef :=
  Matrix.posSemidef_vecMulVec_star_self u

private theorem rowOuter_rank (u : K → ℂ) : (rowOuter u).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le (star u) u

/-- The Hilbert–Schmidt pairing of two row outer products is the squared
modulus of the original Gram entry. -/
private theorem rowOuter_pair (u v : K → ℂ) :
    (trace (rowOuter u * rowOuter v)).re = Complex.normSq (u ⬝ᵥ star v) := by
  rw [rowOuter, rowOuter, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    dotProduct_comm (star u) v]
  rw [dotProduct_star v u, smul_eq_mul, Complex.mul_re, Complex.normSq_apply]
  simp

omit [Fintype K] in
/-- Summing the row outer products on a side gives its frame operator. -/
private theorem side_sum {I : Type*} [Fintype I] (F : Matrix I K ℂ) :
    (∑ i, rowOuter (F i)) = Fᴴ * F := by
  ext j k
  simp [rowOuter, Matrix.sum_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]

end GramReadings

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open D5.S3.Quantum.AURICOmega.RetainedChildReadout (frobeniusSquare block)

noncomputable section

private abbrev Factor (K : Type*) := Matrix Address K ℂ
private abbrev SideFrame (K : Type*) := Matrix K K ℂ

variable {K : Type*} [Fintype K]

private def rawSide (F : Factor K) (s : Fin 2) : SideFrame K :=
  ∑ i : Corner, rowOuter (F (s,i))

private theorem rawSide_pos (F : Factor K) (s : Fin 2) : (rawSide F s).PosSemidef :=
  posSemidef_sum _ (fun _ _ => rowOuter_psd _)

private theorem gram_entry (F : Factor K) (i j : Address) :
    (F * Fᴴ) i j = F i ⬝ᵥ star (F j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]

/-- The side operator products recover exactly the three squared-entry
block totals of the Gram density used by the address measurement. -/
private theorem side_pair_block (F : Factor K) (s t : Fin 2) :
    ((rawSide F s) * (rawSide F t)).trace.re = blockRaw (F * Fᴴ) s t := by
  unfold rawSide blockRaw frobeniusSquare block
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.submatrix_apply]
  rw [rowOuter_pair, gram_entry]

private theorem rawSide_frob (F : Factor K) (s : Fin 2) :
    RHLinalg.frobSq (rawSide F s) = blockRaw (F * Fᴴ) s s := by
  change (((rawSide F s)ᴴ * rawSide F s).trace).re = _
  rw [(rawSide_pos F s).isHermitian.eq]
  exact side_pair_block F s s

omit [Fintype K] in
private theorem rawSide_total (F : Factor K) :
    rawSide F 0 + rawSide F 1 = Fᴴ * F := by
  rw [← side_sum F]
  simp only [rawSide, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem transpose_cross (F : Factor K) (i j : Corner) :
    Complex.normSq ((F*Fᴴ) (1,i) (0,j)) =
      Complex.normSq ((F*Fᴴ) (0,j) (1,i)) := by
  have h : (F*Fᴴ).IsHermitian := isHermitian_mul_conjTranspose_self F
  rw [← h.apply (1,i) (0,j)]
  simp

/-- The three equal-corner numerators are the paired row outer products.
The cross-side slot records both orientations. -/
private theorem equal_corner_numerators (F : Factor K) :
    (∑ i : Corner, RHLinalg.frobSq (rowOuter (F (0,i)))) =
      combine (rawWeight (F * Fᴴ)) 0 ∧
    (∑ i : Corner, RHLinalg.frobSq (rowOuter (F (1,i)))) =
      combine (rawWeight (F * Fᴴ)) 2 ∧
    2 * (∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) =
      combine (rawWeight (F * Fᴴ)) 4 := by
  have selfEntry (s : Fin 2) (i : Corner) :
      RHLinalg.frobSq (rowOuter (F (s,i))) = Complex.normSq ((F*Fᴴ) (s,i) (s,i)) := by
    change (((rowOuter (F (s,i)))ᴴ * rowOuter (F (s,i))).trace).re = _
    rw [(rowOuter_psd _).isHermitian.eq, rowOuter_pair, gram_entry]
  simp_rw [selfEntry, rowOuter_pair, ← gram_entry]
  unfold combine rawWeight slot
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  constructor
  · simp
  constructor
  · simp
  · norm_num [Prod.mk.injEq]
    simp_rw [transpose_cross]
    ring

end

end GramReadings

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open Matrix
open scoped ComplexOrder

/-- Normalizing a nonzero Gram matrix by a nonzero scale preserves every
address mass and the matrix rank. -/
private theorem address_masses_and_rank_smul (ρ : StateMatrix) (a : ℂ) (nonzero : a ≠ 0) :
    (∀ slot, addressMass (a • ρ) slot = addressMass ρ slot) ∧ (a • ρ).rank = ρ.rank := by
  have raw (cell : Cell) : rawWeight (a • ρ) cell = Complex.normSq a * rawWeight ρ cell := by
    unfold rawWeight
    rw [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul]
  have lower : denominator (a • ρ) = Complex.normSq a * denominator ρ := by
    unfold denominator
    simp_rw [raw, Finset.mul_sum]
  have upper (k : Slot) : combine (rawWeight (a • ρ)) k =
      Complex.normSq a * combine (rawWeight ρ) k := by
    unfold combine
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun cell _ => ?_
    rw [raw cell]
    split_ifs <;> simp
  refine ⟨fun k => ?_, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nonzero)⟩
  unfold addressMass
  rw [upper, lower, mul_div_mul_left _ _ (by simpa using nonzero)]

/-- A nonzero Gram matrix has a trace-one positive normalization with the
same six readings and the same rank. -/
private theorem normalize_positive_gram_state (ρ : StateMatrix)
    (positive : ρ.PosSemidef) (nonzero : ρ ≠ 0) :
    ∃ σ : StateMatrix, σ.PosSemidef ∧ σ.trace = 1 ∧
      (∀ slot, addressMass σ slot = addressMass ρ slot) ∧ σ.rank = ρ.rank := by
  let a := ρ.trace
  have traceNonzero : a ≠ 0 := fun h => nonzero (positive.trace_eq_zero_iff.mp h)
  have traceNonnegative : 0 ≤ a := positive.trace_nonneg
  have invNonnegative : 0 ≤ a⁻¹ := by
    rw [Complex.nonneg_iff] at traceNonnegative ⊢
    constructor
    · rw [Complex.inv_re]
      exact div_nonneg traceNonnegative.1 (Complex.normSq_nonneg _)
    · rw [Complex.inv_im, ← traceNonnegative.2]
      simp
  have scalePos : (a⁻¹ • ρ).PosSemidef := positive.smul invNonnegative
  have scaleTrace : (a⁻¹ • ρ).trace = 1 := by
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ traceNonzero]
  obtain ⟨same,rank⟩ := address_masses_and_rank_smul ρ a⁻¹ (inv_ne_zero traceNonzero)
  exact ⟨a⁻¹ • ρ,scalePos,scaleTrace,same,rank⟩

private theorem coarse_masses_under_normalization {ρ σ : StateMatrix}
    (same : ∀ slot, addressMass σ slot = addressMass ρ slot) (group : Fin 3) :
    coarseMass σ group = coarseMass ρ group := by
  obtain ⟨left,right,cross⟩ := coarse_masses_sum_slots σ
  obtain ⟨left',right',cross'⟩ := coarse_masses_sum_slots ρ
  fin_cases group
  · change coarseMass σ 0 = coarseMass ρ 0
    simp only [left,left',same]
  · change coarseMass σ 1 = coarseMass ρ 1
    simp only [right,right',same]
  · change coarseMass σ 2 = coarseMass ρ 2
    simp only [cross,cross',same]

variable {K : Type*} [Fintype K]

/-- A common row Gram with specified paired overlaps yields an actual
trace-one density with the indicated six mass ratios and rank. -/
private theorem actual_density_from_common_row_frame
    (F : Matrix Address K ℂ) (H : Matrix K K ℂ)
    (a b α β γ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (positive : 0 < (H*H).trace.re)
    (left : rawSide F 0 = (a : ℂ) • H) (right : rawSide F 1 = (b : ℂ) • H)
    (αRead : ∑ i : Corner, RHLinalg.frobSq (rowOuter (F (0,i))) =
      a^2 * (H*H).trace.re * α)
    (βRead : ∑ i : Corner, RHLinalg.frobSq (rowOuter (F (1,i))) =
      b^2 * (H*H).trace.re * β)
    (γRead : ∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re =
      a*b * (H*H).trace.re * γ) :
    ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = H.rank ∧
      coarseMass ρ 0 = a^2/(a+b)^2 ∧ coarseMass ρ 1 = b^2/(a+b)^2 ∧
      coarseMass ρ 2 = (2*a*b)/(a+b)^2 ∧
      addressMass ρ 0 / coarseMass ρ 0 = α ∧
      addressMass ρ 2 / coarseMass ρ 1 = β ∧
      addressMass ρ 4 / coarseMass ρ 2 = γ := by
  let D := F * Fᴴ
  let P := (H*H).trace.re
  have pair (s t : Fin 2) :
      blockRaw D s t = (![a,b] : Fin 2 → ℝ) s * (![a,b] : Fin 2 → ℝ) t * P := by
    rw [← side_pair_block]
    have eq (i : Fin 2) : rawSide F i = (((![a,b] : Fin 2 → ℝ) i : ℝ) : ℂ) • H := by
      fin_cases i
      · exact left
      · exact right
    rw [eq,eq,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,smul_eq_mul,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  have b00 : blockRaw D 0 0 = a^2*P := by rw [pair]; simp [pow_two]
  have b01 : blockRaw D 0 1 = a*b*P := by rw [pair]; rfl
  have b10 : blockRaw D 1 0 = a*b*P := by rw [pair]; simp [mul_comm a b]
  have b11 : blockRaw D 1 1 = b^2*P := by rw [pair]; simp [pow_two]
  have den : denominator D = (a+b)^2*P := by
    rw [denominator_blocks, b00, b01, b10, b11]
    ring
  have nonzero : D ≠ 0 := by
    intro zero
    have vanish : denominator (0 : StateMatrix) = 0 := by simp [denominator, rawWeight]
    rw [zero, vanish] at den
    have : 0 < (a+b)^2*P := mul_pos (sq_pos_of_pos (add_pos ha hb)) positive
    linarith
  obtain ⟨ρ,hP,hTrace,same,rankNorm⟩ := normalize_positive_gram_state D
    (posSemidef_self_mul_conjTranspose F) nonzero
  have Scaled : Fᴴ * F = (↑(a+b) : ℂ) • H := by
    rw [← rawSide_total, left, right, ← add_smul, Complex.ofReal_add]
  have rank : D.rank = H.rank := by
    rw [show D.rank = (Fᴴ * F).rank from
      (Matrix.rank_self_mul_conjTranspose F).trans (Matrix.rank_conjTranspose_mul_self F).symm,
      Scaled, Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (add_pos ha hb).ne'))]
  have share0 : coarseMass D 0 = a^2/(a+b)^2 := by
    change blockRaw D 0 0 / denominator D = _
    rw [b00,den,mul_div_mul_right _ _ positive.ne']
  have share1 : coarseMass D 1 = b^2/(a+b)^2 := by
    change blockRaw D 1 1 / denominator D = _
    rw [b11,den,mul_div_mul_right _ _ positive.ne']
  have share2 : coarseMass D 2 = (2*a*b)/(a+b)^2 := by
    change (blockRaw D 0 1+blockRaw D 1 0) / denominator D = _
    rw [b01,b10,den,show a*b*P+a*b*P=2*a*b*P by ring,mul_div_mul_right _ _ positive.ne']
  have sameCoarse := coarse_masses_under_normalization same
  obtain ⟨numA,numB,numC⟩ := equal_corner_numerators F
  change (∑ i : Corner, RHLinalg.frobSq (rowOuter (F (0,i)))) = a^2*P*α at αRead
  change (∑ i : Corner, RHLinalg.frobSq (rowOuter (F (1,i)))) = b^2*P*β at βRead
  change (∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) = a*b*P*γ at γRead
  refine ⟨ρ,hP,hTrace,rankNorm.trans rank,(sameCoarse 0).trans share0,
    (sameCoarse 1).trans share1,(sameCoarse 2).trans share2,?_,?_,?_⟩
  · rw [same, sameCoarse, share0]
    unfold addressMass
    rw [← numA, αRead, den]
    field_simp [ha.ne', (add_pos ha hb).ne', positive.ne']
    rw [mul_comm P]
    exact mul_div_cancel_right₀ _ positive.ne'
  · rw [same, sameCoarse, share1]
    unfold addressMass
    rw [← numB, βRead, den]
    field_simp [hb.ne', (add_pos ha hb).ne', positive.ne']
    rw [mul_comm P]
    exact mul_div_cancel_right₀ _ positive.ne'
  · rw [same, sameCoarse, share2]
    unfold addressMass
    rw [← numC, γRead, den]
    field_simp [ha.ne', hb.ne', (add_pos ha hb).ne', positive.ne']
    rw [mul_comm P]
    exact mul_div_cancel_right₀ _ positive.ne'

private noncomputable def weightedFactor
    (U V : Matrix Corner K ℝ) (a b : ℝ) : Matrix Address K ℂ :=
  fun i k => ((Real.sqrt (![(a,U),(b,V)] i.1).1 * (![(a,U),(b,V)] i.1).2 i.2 k : ℝ) : ℂ)

omit [Fintype K] in
private theorem weighted_entries (U V : Matrix Corner K ℝ) (a b : ℝ) (i : Corner) (k : K) :
    weightedFactor U V a b (0,i) k = ((Real.sqrt a * U i k : ℝ) : ℂ) ∧
    weightedFactor U V a b (1,i) k = ((Real.sqrt b * V i k : ℝ) : ℂ) := by
  simp [weightedFactor]

omit [Fintype K] in
private theorem weighted_side (U V : Matrix Corner K ℝ) (p : K → ℝ) [DecidableEq K]
    (left : Uᵀ * U = diagonal p) (right : Vᵀ * V = diagonal p)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rawSide (weightedFactor U V a b) 0 = (a : ℂ) • diagonal (fun i => (p i : ℂ)) ∧
    rawSide (weightedFactor U V a b) 1 = (b : ℂ) • diagonal (fun i => (p i : ℂ)) := by
  have fromRow (W : Matrix Corner K ℝ) (v : ℝ) (hv : 0 ≤ v)
      (gram : Wᵀ * W = diagonal p) (s : Fin 2)
      (red : ∀ i k, weightedFactor U V a b (s,i) k = ((Real.sqrt v * W i k : ℝ) : ℂ)) :
      rawSide (weightedFactor U V a b) s = (v : ℂ) • diagonal (fun i => (p i : ℂ)) := by
    ext j k
    have entry := congrFun (congrFun gram j) k
    simp only [Matrix.mul_apply, transpose_apply] at entry
    have real : ∑ i : Corner, (Real.sqrt v * W i j) * (Real.sqrt v * W i k) =
        v * diagonal p j k := by
      calc
        _ = ∑ i : Corner, v * (W i j * W i k) := by
          apply Finset.sum_congr rfl
          intro i _
          calc
            _ = (Real.sqrt v)^2 * (W i j * W i k) := by ring
            _ = _ := by rw [Real.sq_sqrt hv]
        _ = _ := by rw [← Finset.mul_sum, entry]
    simp only [rawSide, Matrix.sum_apply, rowOuter, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply, red, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    rw [real, Complex.ofReal_mul]
    congr 1
    by_cases eq : j = k
    · subst k
      simp
    · simp [Matrix.diagonal_apply_ne _ eq]
  exact ⟨fromRow U a ha left 0 (fun i k => (weighted_entries U V a b i k).1),
    fromRow V b hb right 1 (fun i k => (weighted_entries U V a b i k).2)⟩

private theorem trace_real_pair
    {F : Matrix Address K ℂ} {U V : Matrix Corner K ℝ} (a b : ℝ) (s t : Fin 2)
    (left : ∀ i k, F (s,i) k = ((Real.sqrt a * U i k : ℝ) : ℂ))
    (right : ∀ i k, F (t,i) k = ((Real.sqrt b * V i k : ℝ) : ℂ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Corner) :
    (rowOuter (F (s,i)) * rowOuter (F (t,i))).trace.re =
      a * b * ((U * Vᵀ) i i)^2 := by
  rw [rowOuter_pair]
  have dot : F (s,i) ⬝ᵥ star (F (t,i)) =
      ((Real.sqrt a * Real.sqrt b * ((U * Vᵀ) i i) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    simp only [dotProduct, Pi.star_apply, left, right, Complex.star_def, Complex.conj_ofReal,
      transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, map_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [dot, Complex.normSq_ofReal]
  calc
    _ = (Real.sqrt a)^2 * (Real.sqrt b)^2 * ((U * Vᵀ) i i)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- Real corner amplitudes with a shared diagonal frame realize the six
readings in a positive, trace-one density of the same rank. -/
theorem actual_density_from_real_diagonal_frames [DecidableEq K]
    (U V : Matrix Corner K ℝ) (p : K → ℝ) (a b α β γ : ℝ)
    (ha : 0 < a) (hb : 0 < b) (positive : 0 < ∑ k, p k ^ 2)
    (left : Uᵀ * U = diagonal p) (right : Vᵀ * V = diagonal p)
    (αRead : (∑ i, ((U * Uᵀ) i i)^2) / (∑ k, p k ^ 2) = α)
    (βRead : (∑ i, ((V * Vᵀ) i i)^2) / (∑ k, p k ^ 2) = β)
    (γRead : (∑ i, ((U * Vᵀ) i i)^2) / (∑ k, p k ^ 2) = γ) :
    ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = (diagonal p).rank ∧
      coarseMass ρ 0 = a^2/(a+b)^2 ∧ coarseMass ρ 1 = b^2/(a+b)^2 ∧
      coarseMass ρ 2 = (2*a*b)/(a+b)^2 ∧
      addressMass ρ 0 / coarseMass ρ 0 = α ∧
      addressMass ρ 2 / coarseMass ρ 1 = β ∧
      addressMass ρ 4 / coarseMass ρ 2 = γ := by
  let F := weightedFactor U V a b
  let H := diagonal (fun k => (p k : ℂ))
  have mass : (H * H).trace.re = ∑ k, p k ^ 2 := by
    simp [H, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, Complex.mul_re, pow_two]
  have entry := weighted_entries U V a b
  have αPair (i : Corner) : RHLinalg.frobSq (rowOuter (F (0,i))) =
      a^2 * ((U * Uᵀ) i i)^2 := by
    change (((rowOuter (F (0,i)))ᴴ * rowOuter (F (0,i))).trace).re = _
    rw [(rowOuter_psd _).isHermitian.eq, pow_two a]
    exact trace_real_pair a a 0 0 (fun i k => (entry i k).1)
      (fun i k => (entry i k).1) ha.le ha.le i
  have βPair (i : Corner) : RHLinalg.frobSq (rowOuter (F (1,i))) =
      b^2 * ((V * Vᵀ) i i)^2 := by
    change (((rowOuter (F (1,i)))ᴴ * rowOuter (F (1,i))).trace).re = _
    rw [(rowOuter_psd _).isHermitian.eq, pow_two b]
    exact trace_real_pair b b 1 1 (fun i k => (entry i k).2)
      (fun i k => (entry i k).2) hb.le hb.le i
  have γPair (i : Corner) : (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re =
      a*b * ((U * Vᵀ) i i)^2 :=
    trace_real_pair a b 0 1 (fun i k => (entry i k).1) (fun i k => (entry i k).2) ha.le hb.le i
  have reading (m : ℝ) (w : Corner → ℝ)
      (h : (∑ i, w i) / (∑ k, p k ^ 2) = m) (scale : ℝ) :
      (∑ i, scale * w i) = scale * (H * H).trace.re * m := by
    rw [← Finset.mul_sum, (div_eq_iff positive.ne').1 h, mass]
    ring
  obtain ⟨l,r⟩ := weighted_side U V p left right a b ha.le hb.le
  have result := actual_density_from_common_row_frame F H a b α β γ ha hb
    (mass ▸ positive) l r
    (by simp_rw [αPair]; exact reading α _ αRead _)
    (by simp_rw [βPair]; exact reading β _ βRead _)
    (by simp_rw [γPair]; exact reading γ _ γRead _)
  have rank : H.rank = (diagonal p).rank := by
    classical
    unfold H
    rw [Matrix.rank_diagonal, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun k => by simp)
  simpa only [rank] using result

end GramReadings

end

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
