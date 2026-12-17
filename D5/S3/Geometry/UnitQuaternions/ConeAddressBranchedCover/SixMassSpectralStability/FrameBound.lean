/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability/FrameBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized positive four-row frame pairs give an explicit leading eigenvalue bound. -/

import D5.S3.Quantum.Measurement.OverlapLowRankDistance
import D5.S3.Quantum.Schatten.SingularValueOrder
import D5.S3.Quantum.Matrix.CartesianVariance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound

namespace RankOneTail

/-- At most one nonzero entry in a decreasing nonnegative spectrum
means every entry after the leading one vanishes. -/
private theorem rank_one_tail_zero (b : Fin 8 → ℝ)
    (nonneg : ∀ i, 0 ≤ b i) (sorted : Antitone b)
    (rankBound : (Finset.univ.filter fun i => b i ≠ 0).card ≤ 1) (j : Fin 7) :
    b j.succ = 0 := by
  by_contra nonzero
  have pos : 0 < b j.succ := lt_of_le_of_ne (nonneg _) (Ne.symm nonzero)
  have headPos := pos.trans_le (sorted (Fin.zero_le j.succ))
  have tooMany : ({0, j.succ} : Finset (Fin 8)) ⊆ Finset.univ.filter (fun i => b i ≠ 0) := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [ne_of_gt headPos]
    · simp [nonzero]
  have count := Finset.card_le_card tooMany
  rw [Finset.card_insert_of_notMem (by simpa using (Fin.succ_ne_zero j).symm), Finset.card_singleton] at count
  omega

/-- A matrix spectrum dominated from below by a scaled spectrum inherits
the residual tail bound against a sorted nonnegative rank-one spectrum. -/
private theorem residual_controls_dominated_tail (a m b : Fin 8 → ℝ) (scale d : ℝ)
    (scalePos : 0 < scale) (dNonneg : 0 ≤ d)
    (aNonneg : ∀ i, 0 ≤ a i) (bNonneg : ∀ i, 0 ≤ b i) (sorted : Antitone b)
    (rankBound : (Finset.univ.filter fun i => b i ≠ 0).card ≤ 1)
    (dom : ∀ i, scale * a i ≤ m i)
    (near : (∑ i, (m i-b i)^2) ≤ d^2) :
    Real.sqrt (∑ i : Fin 7, (a i.succ)^2) ≤ d / scale := by
  have mTail : (∑ i : Fin 7, (m i.succ)^2) ≤ d^2 := by
    rw [Fin.sum_univ_succ] at near
    simp_rw [rank_one_tail_zero b bNonneg sorted rankBound, sub_zero] at near
    linarith [sq_nonneg (m 0 - b 0)]
  have cmp : scale^2 * (∑ i : Fin 7, (a i.succ)^2) ≤
      ∑ i : Fin 7, (m i.succ)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    have lhs0 := mul_nonneg scalePos.le (aNonneg i.succ)
    exact (sq_le_sq₀ lhs0 (lhs0.trans (dom _))).mpr (dom _)
  apply (le_div_iff₀ scalePos).mpr
  have hsum : 0 ≤ ∑ i : Fin 7, (a i.succ)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) scalePos.le) dNonneg).mp
  rw [mul_comm, mul_pow, Real.sq_sqrt hsum]
  exact cmp.trans mTail

end RankOneTail

namespace SpectrumTail

private noncomputable def tail (a : Fin 8 → ℝ) : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 (fun i : Fin 7 => a i.succ)

private theorem tail_norm (a : Fin 8 → ℝ) :
    ‖tail a‖ = Real.sqrt (∑ i : Fin 7, (a i.succ)^2) := by
  simp [EuclideanSpace.norm_eq, tail, Real.norm_eq_abs, sq_abs]

/-- A squared-distance bound on two lists of eigenvalues preserves a
tail estimate, with an additive error given by the distance bound. -/
private theorem tail_transfer (a b : Fin 8 → ℝ) (k e : ℝ) (e0 : 0 ≤ e)
    (origin : Real.sqrt (∑ i : Fin 7, (b i.succ)^2) ≤ k)
    (near : (∑ i : Fin 8, (a i-b i)^2) ≤ e^2) :
    Real.sqrt (∑ i : Fin 7, (a i.succ)^2) ≤ k+e := by
  have dropped : (∑ i : Fin 7, (a i.succ-b i.succ)^2) ≤ e^2 := by
    rw [Fin.sum_univ_succ] at near
    linarith [sq_nonneg (a 0 - b 0)]
  have same : tail (fun i => a i - b i) = tail a - tail b := by
    apply WithLp.ofLp_injective 2
    rfl
  have diff : ‖tail a - tail b‖ ≤ e := by
    rw [← same, tail_norm]
    simpa [Real.sqrt_sq e0] using Real.sqrt_le_sqrt dropped
  rw [← tail_norm] at origin ⊢
  calc
    ‖tail a‖ = ‖(tail a-tail b)+tail b‖ := by rw [sub_add_cancel]
    _ ≤ ‖tail a-tail b‖ + ‖tail b‖ := norm_add_le _ _
    _ ≤ e+k := add_le_add diff origin
    _ = k+e := add_comm _ _

end SpectrumTail

namespace LeadingShare

/-- A Frobenius-normalized positive eight-point spectrum has the stated
trace-normalized leading share whenever its tail norm is at most e. -/
private theorem trace_normalized_leading (e a : ℝ) (tail : Fin 7 → ℝ)
    (e0 : 0 ≤ e) (e1 : e < 1) (a0 : 0 ≤ a) (pos : ∀ i, 0 ≤ tail i)
    (unit : a^2 + ∑ i, (tail i)^2 = 1)
    (bound : ∑ i, (tail i)^2 ≤ e^2) :
    Real.sqrt (1-e^2) / (Real.sqrt (1-e^2) + Real.sqrt 7 * e) ≤
      a / (a + ∑ i, tail i) := by
  have squaredGap : 0 < 1 - e^2 := by nlinarith [mul_pos (sub_pos.mpr e1) (by linarith : 0 < 1+e)]
  let x := Real.sqrt (1-e^2)
  have x0 : 0 < x := Real.sqrt_pos.mpr squaredGap
  have xa : x ≤ a := (sq_le_sq₀ x0.le a0).mp (by
    change (Real.sqrt (1-e^2))^2 ≤ a^2
    rw [Real.sq_sqrt squaredGap.le]
    linarith)
  have cauchy : (∑ i, tail i) ≤ Real.sqrt 7 * Real.sqrt (∑ i, (tail i)^2) := by
    simpa using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 7))
      (fun _ => (1 : ℝ)) tail
  have tailBound : (∑ i, tail i) ≤ Real.sqrt 7 * e := by
    refine cauchy.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 7))
    simpa [Real.sqrt_sq e0] using Real.sqrt_le_sqrt bound
  have pleft : 0 < x + Real.sqrt 7 * e := add_pos_of_pos_of_nonneg x0 (mul_nonneg (Real.sqrt_nonneg 7) e0)
  have pright : 0 < a + ∑ i, tail i := add_pos_of_pos_of_nonneg (x0.trans_le xa)
    (Finset.sum_nonneg fun i _ => pos i)
  change x / (x + Real.sqrt 7 * e) ≤ a / (a + ∑ i, tail i)
  apply (div_le_div_iff₀ pleft pright).mpr
  have h := (mul_le_mul_of_nonneg_left tailBound x0.le).trans
    (mul_le_mul_of_nonneg_right xa (mul_nonneg (Real.sqrt_nonneg 7) e0))
  linarith only [h, mul_add x a (∑ i, tail i), mul_add a x (Real.sqrt 7 * e), mul_comm x a]

end LeadingShare

namespace SpectralComparison

/-- The two spectral comparisons for the six-reading test give the book's bound
on the trace-normalized leading eigenvalue. -/
private theorem leading_from_rank_one_comparison
    (A H M R : Fin 8 → ℝ) (t x y D d : ℝ)
    (ht : t < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (hA : ∀ i, 0 ≤ A i) (hH : ∀ i, 0 ≤ H i) (hR : ∀ i, 0 ≤ R i)
    (sortedR : Antitone R) (rankR : (Finset.univ.filter fun i => R i ≠ 0).card ≤ 1)
    (dom : ∀ i, (1-t)/4 * A i ≤ M i)
    (oneNear : (∑ i, (M i-R i)^2) ≤ (Real.sqrt D/2+d/4)^2)
    (fullNear : (∑ i, (H i-(Real.sqrt x+Real.sqrt y)*A i)^2) ≤ (Real.sqrt y*d)^2)
    (unit : ∑ i, (H i)^2 = 1)
    (eSmall : (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d < 1) :
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    Real.sqrt (1-e^2) / (Real.sqrt (1-e^2) + Real.sqrt 7 * e) ≤ H 0 / (∑ i, H i) := by
  let scale := (1-t)/4
  let gap := Real.sqrt D/2 + d/4
  let mass := Real.sqrt x + Real.sqrt y
  let e := mass*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
  have scalePos : 0 < scale := by dsimp [scale]; linarith
  have gap0 : 0 ≤ gap := by dsimp [gap]; positivity
  have mass0 : 0 ≤ mass := by dsimp [mass]; positivity
  have error0 : 0 ≤ Real.sqrt y*d := by positivity
  have gapRatio : gap/scale = (2*Real.sqrt D+d)/(1-t) := by
    dsimp [gap, scale]
    field_simp
    <;> ring
  have tailA := RankOneTail.residual_controls_dominated_tail
    A M R scale gap scalePos gap0 hA hR sortedR rankR dom oneNear
  rw [gapRatio] at tailA
  have scaleTail : Real.sqrt (∑ i : Fin 7, (mass*A i.succ)^2) =
      mass * Real.sqrt (∑ i : Fin 7, (A i.succ)^2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg mass),
      Real.sqrt_sq mass0]
  have estimateScale : Real.sqrt (∑ i : Fin 7, (mass*A i.succ)^2) ≤
      mass*(2*Real.sqrt D+d)/(1-t) := by
    rw [scaleTail, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left tailA mass0
  have estimateH := SpectrumTail.tail_transfer
    H (fun i => mass*A i) _ (Real.sqrt y*d) error0 estimateScale fullNear
  change Real.sqrt (∑ i : Fin 7, (H i.succ)^2) ≤ e at estimateH
  have e0 := (Real.sqrt_nonneg _).trans estimateH
  have sqH := (sq_le_sq₀ (Real.sqrt_nonneg _) e0).mpr estimateH
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at sqH
  rw [Fin.sum_univ_succ] at unit ⊢
  exact LeadingShare.trace_normalized_leading e (H 0) (fun i => H i.succ)
    e0 eSmall (hH 0) (fun i => hH i.succ) unit sqH

end SpectralComparison

open Matrix Finset Unitary
open scoped ComplexOrder
noncomputable section


variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def sortedEigen {A : M n} (h : A.IsHermitian) (i : Fin n) : ℝ :=
  h.eigenvalues₀ (i.cast (Fintype.card_fin n).symm)

private theorem sortedEigen_smul {A : M n} (hA : A.IsHermitian)
    (s : ℝ) (hs : 0 ≤ s) (hS : ((s : ℂ) • A).IsHermitian) :
    hS.eigenvalues₀ = fun i => s * hA.eigenvalues₀ i := by
  let U := hA.eigenvectorUnitary
  let w (i : Fin n) : ℂ := (s * hA.eigenvalues i : ℝ)
  have hdiagonal : (s : ℂ) • A =
      (U : M n) * diagonal w * (star U : Matrix.unitaryGroup (Fin n) ℂ) := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change _ • ((U : M n) * diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
      star (U : M n)) = _
    change _ = (U : M n) * diagonal w * star (U : M n)
    have scaledDiagonal : (s : ℂ) • diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        diagonal w := by
      ext i j
      by_cases same : i = j
      · subst j
        simp [w, smul_eq_mul]
      · simp [Matrix.diagonal_apply_ne _ same, w]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, scaledDiagonal]
  have hchar : ((s : ℂ) • A).charpoly = (diagonal w).charpoly := by
    rw [hdiagonal, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp
  have hroots : ((s : ℂ) • A).charpoly.roots = Finset.univ.val.map w := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  let e := RHLinalg.eigEquiv (n := Fin n)
  have mroots : (((s : ℂ) • A).charpoly.roots.map Complex.re) =
      (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val.map
        (fun i => s * hA.eigenvalues₀ i) := by
    rw [hroots, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_univ_val_equiv e]
    rw [Multiset.map_map]
    congr 1
    funext i
    change (w (e i)).re = _
    change s * hA.eigenvalues (e i) = s * hA.eigenvalues₀ i
    rw [RHLinalg.eigenvalues_eigEquiv]
  rw [← List.ofFn_inj, ← hS.sort_roots_charpoly_eq_eigenvalues₀]
  change ((((s : ℂ) • A).charpoly.roots.map Complex.re).sort (· ≥ ·)) = _
  rw [mroots]
  simp only [Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  have decreasing : Antitone (fun i => s*hA.eigenvalues₀ i) :=
    fun _ _ hij => mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hs
  exact decreasing.sortedGE_ofFn

private theorem sortedEigen_nonneg {A : M n} (ha : A.PosSemidef) (i : Fin n) :
    0 ≤ sortedEigen ha.isHermitian i := by
  unfold sortedEigen
  rw [← RHLinalg.eigenvalues_eigEquiv]
  exact ha.eigenvalues_nonneg _

private theorem sortedEigen_rank {A : M n} (hA : A.IsHermitian) :
    (Finset.univ.filter fun i => sortedEigen hA i ≠ 0).card = A.rank := by
  classical
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [RHLinalg.card_eigenvalues_reindex hA (· ≠ 0)]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))


private theorem sorted_sum {α : Type*} [AddCommMonoid α]
    (g : Fin (Fintype.card (Fin n)) → α) :
    (∑ i : Fin n, g (i.cast (Fintype.card_fin n).symm)) = ∑ j, g j :=
  (finCongr (Fintype.card_fin n).symm).sum_comp g

private theorem frob_to_sorted_distance {A B : M n} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i, (sortedEigen hA i - sortedEigen hB i)^2) ≤ RHLinalg.frobSq (A-B) := by
  unfold sortedEigen
  rw [sorted_sum (fun i => (hA.eigenvalues₀ i - hB.eigenvalues₀ i)^2)]
  exact D5.S3.Quantum.Measurement.OverlapLowRankDistance.frob_distance_eigenvalues hA hB

theorem sortedEigen_smul_at {A : M n} (hA : A.IsHermitian)
    (s : ℝ) (hs : 0 ≤ s) (hS : ((s : ℂ) • A).IsHermitian) (i : Fin n) :
    sortedEigen hS i = s * sortedEigen hA i := by
  unfold sortedEigen
  rw [sortedEigen_smul hA s hs hS]

/-- The spectral lower bound from a dominated rank-one comparison and a
Frobenius error between the full and scaled first-side frame operators. -/
private theorem matrix_leading_bound
    (A H K R : M 8) (t x y D d : ℝ)
    (ht : t < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (ha : A.PosSemidef) (hh : H.PosSemidef) (hk : K.IsHermitian) (hr : R.PosSemidef)
    (rankR : R.rank ≤ 1)
    (dom : (K - (((1-t)/4 : ℝ) : ℂ) • A).PosSemidef)
    (oneNear : RHLinalg.frobSq (K-R) ≤ (Real.sqrt D/2+d/4)^2)
    (fullNear : RHLinalg.frobSq (H-((Real.sqrt x+Real.sqrt y : ℝ) : ℂ) • A) ≤ (Real.sqrt y*d)^2)
    (unit : RHLinalg.frobSq H = 1)
    (eSmall : (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d < 1) :
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    Real.sqrt (1-e^2) / (Real.sqrt (1-e^2) + Real.sqrt 7 * e) ≤
      sortedEigen hh.isHermitian 0 / H.trace.re := by
  let scale := (1-t)/4
  let mass := Real.sqrt x + Real.sqrt y
  have scale0 : 0 ≤ scale := by dsimp [scale]; linarith
  have mass0 : 0 ≤ mass := by dsimp [mass]; positivity
  have scaled : ((scale : ℂ) • A).IsHermitian := ha.isHermitian.smul (by simp [IsSelfAdjoint])
  have scaledMass : ((mass : ℂ) • A).IsHermitian := ha.isHermitian.smul (by simp [IsSelfAdjoint])
  have ordered (i : Fin 8) : scale * sortedEigen ha.isHermitian i ≤ sortedEigen hk i := by
    rw [← sortedEigen_smul_at ha.isHermitian scale scale0 scaled]
    exact D5.S3.Quantum.Schatten.eigenvalues_zero_mono scaled hk dom _
  have near := (frob_to_sorted_distance hk hr.isHermitian).trans oneNear
  have far := (frob_to_sorted_distance hh.isHermitian scaledMass).trans fullNear
  simp_rw [sortedEigen_smul_at ha.isHermitian mass mass0 scaledMass] at far
  have unitSorted : (∑ i, (sortedEigen hh.isHermitian i)^2) = 1 := by
    unfold sortedEigen
    rw [sorted_sum (fun i => (hh.isHermitian.eigenvalues₀ i)^2)]
    rw [← RHLinalg.sum_eigenvalues_reindex hh.isHermitian (·^2)]
    rw [← RHLinalg.frobSq_hermitian_eq_sum_sq_eigenvalues hh.isHermitian]
    exact unit
  have traceSorted : (∑ i, sortedEigen hh.isHermitian i) = H.trace.re := by
    unfold sortedEigen
    rw [sorted_sum hh.isHermitian.eigenvalues₀]
    have reindexed : (∑ i, hh.isHermitian.eigenvalues i) =
        ∑ i, hh.isHermitian.eigenvalues₀ i := by
      simpa only [id_eq] using RHLinalg.sum_eigenvalues_reindex hh.isHermitian id
    rw [← reindexed]
    exact (RHLinalg.rtrace_eq_sum_eigenvalues hh.isHermitian).symm
  have sortedR : Antitone (sortedEigen hr.isHermitian) :=
    fun i j hij => hr.isHermitian.eigenvalues₀_antitone (by simpa using hij)
  have rangeR : (Finset.univ.filter fun i => sortedEigen hr.isHermitian i ≠ 0).card ≤ 1 := by
    rw [sortedEigen_rank]
    exact rankR
  rw [← traceSorted]
  exact SpectralComparison.leading_from_rank_one_comparison
    (sortedEigen ha.isHermitian) (sortedEigen hh.isHermitian) (sortedEigen hk)
    (sortedEigen hr.isHermitian) t x y D d ht hx hy hD hd
    (sortedEigen_nonneg ha) (sortedEigen_nonneg hh) (sortedEigen_nonneg hr)
    sortedR rangeR ordered near far unitSorted eSmall



namespace MinimumResidual

/-- At least one of four component norm values is at most half the
square root of their total squared norm. -/
private theorem exists_small_component (r : Fin 4 → ℝ) (r0 : ∀ i, 0 ≤ r i) :
    ∃ i, r i ≤ Real.sqrt (∑ j, (r j)^2)/2 := by
  let total := ∑ j, (r j)^2
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg fun j _ => sq_nonneg (r j)
  have boundNonneg : 0 ≤ Real.sqrt total/2 := by positivity
  change ∃ i, r i ≤ Real.sqrt total/2
  by_contra! none
  have lower (i : Fin 4) : (Real.sqrt total/2)^2 < (r i)^2 :=
    (sq_lt_sq₀ boundNonneg (r0 i)).mpr (none i)
  have excess := Finset.sum_lt_sum_of_nonempty
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
    (fun i _ => lower i)
  change (∑ _i : Fin 4, (Real.sqrt total/2)^2) < total at excess
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, div_pow, Real.sq_sqrt totalNonneg] at excess
  linarith

end MinimumResidual

open scoped RealInnerProductSpace

namespace CentredFrame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem center_norm (U : Fin 4 → E) :
    ∑ i, ‖U i - (1/4 : ℝ) • (∑ j, U j)‖ ^ 2 =
      (∑ i, ‖U i‖ ^ 2) - (1/4 : ℝ) * ‖∑ i, U i‖ ^ 2 := by
  let Z := ∑ j, U j
  change ∑ i, ‖U i - (1/4 : ℝ) • Z‖ ^ 2 = (∑ i, ‖U i‖ ^ 2) - (1/4 : ℝ) * ‖Z‖ ^ 2
  have cross : (∑ i, ⟪U i, (1/4 : ℝ) • Z⟫) = (1/4 : ℝ) * ‖Z‖ ^ 2 := by
    rw [← sum_inner, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cross]
  simp [norm_smul]
  ring

private theorem family_diff_sq (S T : Fin 4 → E) (t : ℝ) :
    (∑ i, ‖T i - t • S i‖ ^ 2) =
      (∑ i, ‖T i‖ ^ 2) + t^2 * (∑ i, ‖S i‖ ^ 2) -
        2*t * (∑ i, ⟪S i, T i⟫) := by
  simp_rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [show ∀ i : Fin 4, ⟪T i, S i⟫ = ⟪S i, T i⟫ from fun _ => real_inner_comm _ _]
  simp_rw [← mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The four residual squared norms sum to the combination of measured
same-side and cross-side overlaps. -/
private theorem residual_identity (S T : Fin 4 → E) (t α β c γ : ℝ)
    (aUnit : ‖∑ i, S i‖ = 1) (bUnit : ‖∑ i, T i‖ = 1)
    (aSq : (∑ i, ‖S i‖ ^ 2) = α) (bSq : (∑ i, ‖T i‖ ^ 2) = β)
    (dotTotals : ⟪∑ i, S i, ∑ i, T i⟫ = c)
    (dotPairs : (∑ i, ⟪S i, T i⟫) = c*γ) :
    (∑ i, ‖(T i - (1/4 : ℝ) • (∑ j, T j)) -
      t • (S i - (1/4 : ℝ) • (∑ j, S j))‖ ^ 2) =
      β - 1/4 + t^2 * (α - 1/4) - 2*t*c*(γ-1/4) := by
  let A := ∑ i, S i
  let B := ∑ i, T i
  have rewrite (i : Fin 4) : (T i - (1/4 : ℝ) • B) - t • (S i - (1/4 : ℝ) • A) =
      (T i - t • S i) - (1/4 : ℝ) • (B - t • A) := by
    simp only [smul_sub,smul_smul,mul_comm t (1/4)]
    abel
  change (∑ i, ‖(T i - (1/4 : ℝ) • B) - t • (S i - (1/4 : ℝ) • A)‖ ^ 2) = _
  simp_rw [rewrite, ← show (∑ j, (T j - t • S j)) = B - t • A by
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]]
  rw [center_norm (fun i => T i - t • S i), family_diff_sq, aSq, bSq, dotPairs]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  change _ - (1/4 : ℝ) * ‖B-t • A‖ ^ 2 = _
  change ⟪A, B⟫ = c at dotTotals
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm A B, dotTotals,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show ‖A‖=1 from aUnit, show ‖B‖=1 from bUnit]
  ring


/-- A normalized four-corner family has one second-side component close
to the positive combination of a first-side component and its side total. -/
private theorem exists_close_component (S T : Fin 4 → E) (t α β c γ : ℝ)
    (aUnit : ‖∑ i, S i‖ = 1) (bUnit : ‖∑ i, T i‖ = 1)
    (aSq : (∑ i, ‖S i‖ ^ 2) = α) (bSq : (∑ i, ‖T i‖ ^ 2) = β)
    (dotTotals : ⟪∑ i, S i, ∑ i, T i⟫ = c)
    (dotPairs : (∑ i, ⟪S i, T i⟫) = c*γ) :
    let D := β - 1/4 + t^2 * (α-1/4) - 2*t*c*(γ-1/4)
    let d := Real.sqrt (2*(1-c))
    0 ≤ D ∧ ∃ i, ‖T i - (t • S i + ((1-t)/4 : ℝ) • (∑ j, S j))‖ ≤
      Real.sqrt D/2 + d/4 := by
  let D := β - 1/4 + t^2 * (α-1/4) - 2*t*c*(γ-1/4)
  let A := ∑ i, S i
  let B := ∑ i, T i
  let d := Real.sqrt (2*(1-c))
  let R (i : Fin 4) := (T i - (1/4 : ℝ) • B) - t • (S i-(1/4 : ℝ) • A)
  change 0 ≤ D ∧ ∃ i, ‖T i - (t • S i + ((1-t)/4 : ℝ) • A)‖ ≤ Real.sqrt D/2 + d/4
  have sumR : ∑ i, ‖R i‖^2 = D := residual_identity S T t α β c γ aUnit bUnit aSq bSq dotTotals dotPairs
  have dSq : ‖B-A‖^2 = 2*(1-c) := by
    rw [norm_sub_sq_real, real_inner_comm A B]
    change ⟪A,B⟫ = c at dotTotals
    rw [dotTotals, show ‖A‖=1 from aUnit, show ‖B‖=1 from bUnit]
    ring
  have hD : 0 ≤ D := by rw [← sumR]; positivity
  have bd : ‖B-A‖ = d := by
    dsimp [d]
    rw [← dSq, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨i,hi⟩ := MinimumResidual.exists_small_component (fun i => ‖R i‖)
    (fun _ => norm_nonneg _)
  rw [sumR] at hi
  have identify : T i - (t • S i + ((1-t)/4:ℝ) • A) = R i + (1/4:ℝ) • (B-A) := by
    dsimp [R]
    rw [show ((1-t)/4:ℝ) = 1/4-t*(1/4) by ring]
    simp only [smul_sub, smul_smul, sub_smul]
    abel
  refine ⟨hD,i,?_⟩
  rw [identify]
  refine (norm_add_le _ _).trans (add_le_add hi ?_)
  rw [norm_smul, bd]
  norm_num <;> linarith

end CentredFrame


open D5.S3.Quantum.Matrix.CartesianVariance (vectorize vectorize_norm_sq)
open scoped RealInnerProductSpace

private abbrev F := EuclideanSpace ℂ (Fin 8 × Fin 8)
private def realVector : M 8 ≃ₗ[ℝ] F := (vectorize 8).restrictScalars ℝ
private theorem vector_norm (A : M 8) : ‖realVector A‖^2 = RHLinalg.frobSq A :=
  vectorize_norm_sq A

private theorem vector_inner (A B : M 8) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ⟪realVector A, realVector B⟫ = (A*B).trace.re := by
  have he : ‖realVector A + realVector B‖^2 =
      RHLinalg.frobSq A + 2*(A*B).trace.re + RHLinalg.frobSq B := by
    rw [← map_add, vector_norm]
    exact RHLinalg.frobSq_add_hermitian hA hB
  rw [norm_add_sq_real, vector_norm, vector_norm] at he
  linarith

private theorem complex_smul_eq_real (r : ℝ) (A : M 8) : ((r:ℂ) • A) = r • A := by
  ext i j
  simp [Complex.real_smul]

/-- The filtered spectrum of a normalized pair of positive four-row frames.
The second-side frame entries have rank at most one. -/
theorem normalized_frame_bound
    (S T : Fin 4 → M 8) (t x y α β c γ : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hS : ∀ i, (S i).PosSemidef) (hT : ∀ i, (T i).PosSemidef)
    (rankT : ∀ i, (T i).rank ≤ 1)
    (unitA : RHLinalg.frobSq (∑ i, S i) = 1)
    (unitB : RHLinalg.frobSq (∑ i, T i) = 1)
    (sameS : ∑ i, RHLinalg.frobSq (S i) = α)
    (sameT : ∑ i, RHLinalg.frobSq (T i) = β)
    (crossTotals : ((∑ i, S i) * (∑ i, T i)).trace.re = c)
    (crossPairs : ∑ i, ((S i) * (T i)).trace.re = c*γ)
    (unitH : RHLinalg.frobSq (Real.sqrt x • (∑ i, S i) + Real.sqrt y • (∑ i, T i)) = 1) :
    let A := ∑ i, S i
    let B := ∑ i, T i
    let H := Real.sqrt x • A + Real.sqrt y • B
    let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
    let d := Real.sqrt (2*(1-c))
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    ∃ hH : H.PosSemidef, 0 ≤ D ∧ (e < 1 →
      Real.sqrt (1-e^2) / (Real.sqrt (1-e^2) + Real.sqrt 7 * e) ≤
        sortedEigen hH.isHermitian 0 / H.trace.re) := by
  let A := ∑ i, S i
  let B := ∑ i, T i
  let H : M 8 := Real.sqrt x • A + Real.sqrt y • B
  let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
  let d := Real.sqrt (2*(1-c))
  let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
  have ha : A.PosSemidef := posSemidef_sum _ (fun i _ => hS i)
  have hb : B.PosSemidef := posSemidef_sum _ (fun i _ => hT i)
  have hh : H.PosSemidef := (ha.smul (Real.sqrt_nonneg x)).add (hb.smul (Real.sqrt_nonneg y))
  have aNorm : ‖realVector A‖ = 1 := by
    have sq := (vector_norm A).trans unitA
    nlinarith [norm_nonneg (realVector A)]
  have bNorm : ‖realVector B‖ = 1 := by
    have sq := (vector_norm B).trans unitB
    nlinarith [norm_nonneg (realVector B)]
  have aVec : ‖∑ i, realVector (S i)‖ = 1 := by rw [← map_sum]; exact aNorm
  have bVec : ‖∑ i, realVector (T i)‖ = 1 := by rw [← map_sum]; exact bNorm
  have pairVec : ∑ i, ⟪realVector (S i), realVector (T i)⟫ = c*γ := by
    calc
      _ = ∑ i, ((S i) * (T i)).trace.re := Finset.sum_congr rfl
        (fun i _ => vector_inner _ _ (hS i).isHermitian (hT i).isHermitian)
      _ = _ := crossPairs
  have totalVec : ⟪∑ i, realVector (S i), ∑ i, realVector (T i)⟫ = c := by
    rw [← map_sum, ← map_sum, vector_inner A B ha.isHermitian hb.isHermitian]
    exact crossTotals
  obtain ⟨nonnegD,i,nearVec⟩ := CentredFrame.exists_close_component
    (fun i => realVector (S i)) (fun i => realVector (T i)) t α β c γ aVec bVec
    (by simpa only [vector_norm] using sameS) (by simpa only [vector_norm] using sameT)
    totalVec pairVec
  refine ⟨hh, nonnegD, fun eSmall => ?_⟩
  let scale := (1-t)/4
  let K : M 8 := t • S i + scale • A
  have scale0 : 0 ≤ scale := by dsimp [scale]; linarith
  have hk : K.PosSemidef := ((hS i).smul ht0).add (ha.smul scale0)
  have hdom : (K - (scale : ℂ) • A).PosSemidef := by
    rw [complex_smul_eq_real]
    change (t • S i + scale • A - scale • A).PosSemidef
    rw [add_sub_cancel_right]
    exact (hS i).smul ht0
  have hnear : RHLinalg.frobSq (K - T i) ≤ (Real.sqrt D/2+d/4)^2 := by
    rw [← map_sum, ← realVector.map_smul, ← realVector.map_smul, ← map_add, ← map_sub] at nearVec
    change ‖realVector (T i - K)‖ ≤ Real.sqrt D/2+d/4 at nearVec
    have sameNorm : ‖realVector (K - T i)‖ = ‖realVector (T i - K)‖ := by
      simp only [map_sub, norm_sub_rev]
    rw [← vector_norm, sameNorm]
    exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans nearVec)).mpr nearVec
  have totalDiff : ‖realVector B - realVector A‖^2 = 2*(1-c) := by
    rw [norm_sub_sq_real, bNorm, aNorm, vector_inner B A hb.isHermitian ha.isHermitian,
      Matrix.trace_mul_comm B A]
    change (A*B).trace.re = c at crossTotals
    rw [crossTotals]
    ring
  have diffNorm : ‖realVector B - realVector A‖ = d := by
    dsimp [d]
    rw [← totalDiff, Real.sqrt_sq (norm_nonneg _)]
  have hfar : RHLinalg.frobSq (H-((Real.sqrt x+Real.sqrt y : ℝ) : ℂ) • A) ≤ (Real.sqrt y*d)^2 := by
    rw [← vector_norm, complex_smul_eq_real]
    have rewrite : H - (Real.sqrt x + Real.sqrt y) • A = Real.sqrt y • (B-A) := by
      dsimp [H]
      rw [add_smul, smul_sub]
      abel
    rw [rewrite, realVector.map_smul, map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg y), diffNorm]
  exact matrix_leading_bound A H K (T i) t x y D d ht1 hx hy nonnegD
    (Real.sqrt_nonneg _) ha hh hk.isHermitian (hT i) (rankT i) hdom hnear hfar unitH eSmall



private theorem four_rows_rank (u : Fin 4 → Fin 8 → ℂ) :
    (∑ i, vecMulVec (star (u i)) (u i)).rank ≤ 4 := by
  let M : Matrix (Fin 4) (Fin 8) ℂ := fun i j => u i j
  have eq : (∑ i, vecMulVec (star (u i)) (u i)) = Mᴴ * M := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.conjTranspose_apply, Pi.star_apply, M]
    rfl
  rw [eq]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width Mᴴ)

private theorem trace_le_rank_times_top {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (pos : A.PosSemidef) (k : n)
    (largest : ∀ i, pos.isHermitian.eigenvalues i ≤ pos.isHermitian.eigenvalues k) :
    A.trace.re ≤ A.rank * pos.isHermitian.eigenvalues k := by
  let value := pos.isHermitian.eigenvalues
  let support := Finset.univ.filter fun i => value i ≠ 0
  have card : support.card = A.rank := by
    rw [pos.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have onlySupport : (∑ i ∈ support, value i) = ∑ i, value i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ outside
    by_contra h
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have traceSum : A.trace.re = ∑ i, value i := by
    rw [pos.isHermitian.trace_eq_sum_eigenvalues]
    simp [value]
  rw [traceSum, ← onlySupport, ← card]
  exact (Finset.sum_le_sum fun i (_ : i ∈ support) => largest i).trans_eq (by simp)

theorem exact_coarse_boundary_frame_bound
    (u v : Fin 4 → Fin 8 → ℂ) (α β γ : ℝ)
    (unitA : RHLinalg.frobSq (∑ i, vecMulVec (star (u i)) (u i)) = 1)
    (unitB : RHLinalg.frobSq (∑ i, vecMulVec (star (v i)) (v i)) = 1)
    (sameS : ∑ i, RHLinalg.frobSq (vecMulVec (star (u i)) (u i)) = α)
    (sameT : ∑ i, RHLinalg.frobSq (vecMulVec (star (v i)) (v i)) = β)
    (crossTotals : ((∑ i, vecMulVec (star (u i)) (u i)) *
      (∑ i, vecMulVec (star (v i)) (v i))).trace.re = 1)
    (crossPairs : ∑ i, (vecMulVec (star (u i)) (u i) *
      vecMulVec (star (v i)) (v i)).trace.re = γ) :
    let A := ∑ i, vecMulVec (star (u i)) (u i)
    ∃ pos : A.PosSemidef, A = ∑ i, vecMulVec (star (v i)) (v i) ∧
      0 ≤ β + α/4 - γ - 1/16 ∧
      1 - sortedEigen pos.isHermitian 0 / A.trace.re ≤
      1536 * (β + α/4 - γ - 1/16) := by
  let S (i : Fin 4) := vecMulVec (star (u i)) (u i)
  let T (i : Fin 4) := vecMulVec (star (v i)) (v i)
  let A := ∑ i, S i
  let B := ∑ i, T i
  have pS (i : Fin 4) : (S i).PosSemidef := posSemidef_vecMulVec_star_self (u i)
  have pT (i : Fin 4) : (T i).PosSemidef := posSemidef_vecMulVec_star_self (v i)
  have pos : A.PosSemidef := posSemidef_sum _ (fun i _ => pS i)
  have posB : B.PosSemidef := posSemidef_sum _ (fun i _ => pT i)
  have normA : ‖realVector A‖ = 1 := by
    nlinarith [(vector_norm A).trans unitA, norm_nonneg (realVector A)]
  have normB : ‖realVector B‖ = 1 := by
    nlinarith [(vector_norm B).trans unitB, norm_nonneg (realVector B)]
  have innerAB : ⟪realVector A, realVector B⟫ = 1 :=
    (vector_inner A B pos.isHermitian posB.isHermitian).trans crossTotals
  have equal : A = B := by
    apply realVector.injective
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have h := norm_sub_sq_real (realVector A) (realVector B)
    rw [normA, normB, innerAB] at h
    nlinarith
  have vSumS : ∑ i, realVector (S i) = realVector A := (map_sum realVector _ _).symm
  have vSumT : ∑ i, realVector (T i) = realVector B := (map_sum realVector _ _).symm
  have dot : (∑ i, ⟪realVector (S i), realVector (T i)⟫) = (1:ℝ)*γ := by
    rw [one_mul, ← crossPairs]
    exact Finset.sum_congr rfl fun i _ => vector_inner _ _ (pS i).isHermitian (pT i).isHermitian
  have residual := CentredFrame.residual_identity (fun i => realVector (S i))
    (fun i => realVector (T i)) (1/2) α β 1 γ
    (by rw [vSumS]; exact normA) (by rw [vSumT]; exact normB)
    (by simpa only [vector_norm] using sameS) (by simpa only [vector_norm] using sameT)
    (by rw [vSumS,vSumT]; exact innerAB) dot
  have residualTerm (i : Fin 4) :
      (realVector (T i) - (1/4:ℝ) • ∑ j, realVector (T j)) -
        (1/2:ℝ) • (realVector (S i) - (1/4:ℝ) • ∑ j, realVector (S j)) =
      realVector (T i - (1/2:ℂ) • S i - (1/8:ℂ) • A) := by
    rw [vSumS, vSumT, ← equal,
      show (1/2:ℂ) • S i = (1/2:ℝ) • S i by rw [← complex_smul_eq_real]; norm_num,
      show (1/8:ℂ) • A = (1/8:ℝ) • A by rw [← complex_smul_eq_real]; norm_num]
    simp only [map_sub, LinearEquiv.map_smul]
    module
  simp_rw [residualTerm, vector_norm] at residual
  let D := β + α/4 - γ - 1/16
  have energy : (∑ i, RHLinalg.frobSq (T i - (1/2:ℂ) • S i - (1/8:ℂ) • A)) = D :=
    residual.trans (by dsimp [D]; ring)
  let e : Fin (Fintype.card (Fin 8)) ≃ Fin 8 := Fintype.equivOfCardEq (Fintype.card_fin _)
  let k := e (0 : Fin (Fintype.card (Fin 8)))
  have idx : pos.isHermitian.eigenvalues k = sortedEigen pos.isHermitian 0 := by
    change pos.isHermitian.eigenvalues₀ (e.symm (e 0)) = _
    rw [e.symm_apply_apply]
    congr 1
  have top (i : Fin 8) : pos.isHermitian.eigenvalues i ≤ pos.isHermitian.eigenvalues k := by
    rw [idx]
    exact pos.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)
  have big : 1 ≤ 8*(pos.isHermitian.eigenvalues k)^2 := by
    simpa using D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Basis.largest_square_of_unit_frame A pos unitA k top
  let h := pos.isHermitian.eigenvalues k
  have h0 : 0 ≤ h := pos.eigenvalues_nonneg k
  have hp : 0 < h := by
    by_contra! nonpositive
    have zero : h = 0 := le_antisymm nonpositive h0
    change 1 ≤ 8*h^2 at big
    rw [zero] at big
    norm_num at big
  have D0 : 0 ≤ D := energy ▸ Finset.sum_nonneg
    (fun i _ => by
      rw [D5.S3.Quantum.Matrix.CartesianVariance.frobSq_eq_sum]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)))
  refine ⟨pos, equal, D0, ?_⟩
  rw [← idx]
  by_cases small : D ≤ 1/2048
  · have square : D ≤ (h/16)^2 := by
      change 1 ≤ 8*h^2 at big
      nlinarith
    have tight : Real.sqrt D ≤ h/16 := by
      have m := Real.sqrt_le_sqrt square
      rwa [Real.sqrt_sq (by positivity : 0 ≤ h/16)] at m
    exact D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound.ExactCoarse.Transport.common_frame_normalized_spectral_deficit
      u v equal pos unitA k top D tight energy.le
  · have trSum : A.trace.re = ∑ i, pos.isHermitian.eigenvalues i := by
      rw [pos.isHermitian.trace_eq_sum_eigenvalues]
      simp
    have trPos : 0 < A.trace.re := by
      rw [trSum]
      exact hp.trans_le (Finset.single_le_sum (fun i _ => pos.eigenvalues_nonneg i) (Finset.mem_univ k))
    have rankCap : A.rank ≤ 4 := four_rows_rank u
    have trCap : A.trace.re ≤ 4 * h := by
      apply (trace_le_rank_times_top A pos k top).trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rankCap) h0
    have lead : (1:ℝ)/4 ≤ h / A.trace.re := (le_div_iff₀ trPos).mpr (by linarith)
    exact (show 1 - h / A.trace.re ≤ 3/4 by linarith).trans (by linarith [lt_of_not_ge small])


end

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability.FrameBound
