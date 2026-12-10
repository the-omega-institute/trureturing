/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSpectralStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six address readings constrain the leading eigenvalue of a trace-one positive matrix. -/

import D5.S3.Quantum.Measurement.OverlapLowRankDistance
import D5.S3.Quantum.Schatten.SingularValueOrder
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fin.VecNotation
import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
import D5.S3.Quantum.Matrix.CartesianVariance
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability

namespace SideSwap
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open _root_.Matrix
open scoped ComplexOrder

private def swapAddress : Equiv.Perm Address :=
  (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl Corner)

private def swapSlot : Equiv.Perm Slot :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)

private theorem slot_swap (a b : Address) :
    slot (swapAddress a,swapAddress b) = swapSlot (slot (a,b)) := by
  rcases a with ⟨s,i⟩
  rcases b with ⟨t,j⟩
  fin_cases s <;> fin_cases t <;> by_cases h : i=j <;>
    norm_num [slot,swapAddress,swapSlot,Equiv.swap_apply_def,h]

private theorem mass_swap (ρ : StateMatrix) (k : Slot) :
    addressMass (ρ.submatrix swapAddress swapAddress) k = addressMass ρ (swapSlot k) := by
  let next := swapAddress.prodCongr swapAddress
  have weight : rawWeight (ρ.submatrix swapAddress swapAddress) = rawWeight ρ ∘ next := rfl
  have eq k : swapSlot (swapSlot k) = k := by
    fin_cases k <;> decide
  have num : combine (rawWeight ρ ∘ next) k = combine (rawWeight ρ) (swapSlot k) := by
    unfold combine
    have applied := Equiv.sum_comp next (fun c => if slot c=swapSlot k then rawWeight ρ c else 0)
    rw [← applied]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    rw [show slot (next (a,b)) = swapSlot (slot (a,b)) by exact slot_swap _ _]
    simp only [Equiv.apply_eq_iff_eq]
    rw [← eq k]
    simp
  unfold addressMass denominator
  rw [weight,num]
  congr 1
  exact Equiv.sum_comp next (rawWeight ρ)

private theorem swapped_data (ρ : StateMatrix) :
    let σ := ρ.submatrix swapAddress swapAddress
    coarseMass σ 0 = coarseMass ρ 1 ∧
    coarseMass σ 1 = coarseMass ρ 0 ∧
    coarseMass σ 2 = coarseMass ρ 2 ∧
    addressMass σ 0 = addressMass ρ 2 ∧
    addressMass σ 2 = addressMass ρ 0 ∧
    addressMass σ 4 = addressMass ρ 4 := by
  let σ := ρ.submatrix swapAddress swapAddress
  obtain ⟨s0,s1,s2⟩ := coarse_masses_sum_slots σ
  obtain ⟨r0,r1,r2⟩ := coarse_masses_sum_slots ρ
  have h0 := mass_swap ρ 0
  have h1 := mass_swap ρ 1
  have h2 := mass_swap ρ 2
  have h3 := mass_swap ρ 3
  have h4 := mass_swap ρ 4
  have h5 := mass_swap ρ 5
  change addressMass σ 0 = addressMass ρ 2 at h0
  change addressMass σ 1 = addressMass ρ 3 at h1
  change addressMass σ 2 = addressMass ρ 0 at h2
  change addressMass σ 3 = addressMass ρ 1 at h3
  change addressMass σ 4 = addressMass ρ 4 at h4
  change addressMass σ 5 = addressMass ρ 5 at h5
  exact ⟨by rw [s0,r1,h0,h1],by rw [s1,r0,h2,h3],by rw [s2,r2,h4,h5],h0,h2,h4⟩

private theorem swapped_largest (ρ : StateMatrix) (pos : ρ.PosSemidef) :
    (pos.submatrix swapAddress).isHermitian.eigenvalues₀ 0 =
      pos.isHermitian.eigenvalues₀ 0 := by
  have ch : (ρ.submatrix swapAddress swapAddress).charpoly = ρ.charpoly :=
    charpoly_reindex swapAddress.symm ρ
  have hA := (pos.submatrix swapAddress).isHermitian
  have hB := pos.isHermitian
  have eq : hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
      ← hB.sort_roots_charpoly_eq_eigenvalues₀, ch]
  exact congrFun eq 0

end SideSwap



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
theorem leading_from_rank_one_comparison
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

namespace HermitianFrame

variable {n : ℕ}
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private def sortedEigen {A : M n} (h : A.IsHermitian) (i : Fin n) : ℝ :=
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

private theorem sortedEigen_smul_at {A : M n} (hA : A.IsHermitian)
    (s : ℝ) (hs : 0 ≤ s) (hS : ((s : ℂ) • A).IsHermitian) (i : Fin n) :
    sortedEigen hS i = s * sortedEigen hA i := by
  unfold sortedEigen
  rw [sortedEigen_smul hA s hs hS]

/-- The spectral lower bound from a dominated rank-one comparison and a
Frobenius error between the full and scaled first-side frame operators. -/
theorem matrix_leading_bound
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

end HermitianFrame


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

namespace HermitianFrame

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

end HermitianFrame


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

private abbrev Factor := Matrix Address (Fin 8) ℂ
private abbrev SideFrame := Matrix (Fin 8) (Fin 8) ℂ

private def rawSide (F : Factor) (s : Fin 2) : SideFrame :=
  ∑ i : Corner, rowOuter (F (s,i))

private theorem rawSide_pos (F : Factor) (s : Fin 2) : (rawSide F s).PosSemidef :=
  posSemidef_sum _ (fun i _ => rowOuter_psd _)

private theorem gram_entry (F : Factor) (i j : Address) :
    (F * Fᴴ) i j = F i ⬝ᵥ star (F j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]

/-- The side operator products recover exactly the three squared-entry
block totals of the Gram density used by the address measurement. -/
private theorem side_pair_block (F : Factor) (s t : Fin 2) :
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

private theorem rawSide_frob (F : Factor) (s : Fin 2) :
    RHLinalg.frobSq (rawSide F s) = blockRaw (F * Fᴴ) s s := by
  change (((rawSide F s)ᴴ * rawSide F s).trace).re = _
  rw [(rawSide_pos F s).isHermitian.eq]
  exact side_pair_block F s s

private theorem rawSide_total (F : Factor) :
    rawSide F 0 + rawSide F 1 = Fᴴ * F := by
  rw [← side_sum F]
  simp only [rawSide, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem transpose_cross (F : Factor) (i j : Corner) :
    Complex.normSq ((F*Fᴴ) (1,i) (0,j)) =
      Complex.normSq ((F*Fᴴ) (0,j) (1,i)) := by
  have h : (F*Fᴴ).IsHermitian := isHermitian_mul_conjTranspose_self F
  rw [← h.apply (1,i) (0,j)]
  simp

/-- The three equal-corner numerators are the paired row outer products.
The cross-side slot records both orientations. -/
private theorem equal_corner_numerators (F : Factor) :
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

noncomputable section

private theorem raw_cross_symm (F : Factor) :
    blockRaw (F*Fᴴ) 1 0 = blockRaw (F*Fᴴ) 0 1 := by
  rw [← side_pair_block, ← side_pair_block, Matrix.trace_mul_comm (rawSide F 1) (rawSide F 0)]

private theorem raw_measurement_energy (ρ : StateMatrix) :
    denominator ρ = RHLinalg.frobSq ρ := by
  unfold denominator rawWeight
  rw [Fintype.sum_prod_type]
  simp only [RHLinalg.frobSq,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    RCLike.re_to_complex, Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.star_def]

private theorem complementary_gram_energy (F : Factor) :
    denominator (F*Fᴴ) = RHLinalg.frobSq (Fᴴ*F) := by
  rw [raw_measurement_energy]
  unfold RHLinalg.frobSq
  rw [(isHermitian_mul_conjTranspose_self F).eq, (isHermitian_conjTranspose_mul_self F).eq]
  have htrace : trace ((F * Fᴴ) * (F * Fᴴ)) = trace ((Fᴴ * F) * (Fᴴ * F)) := by
    calc
      _ = trace (F * (Fᴴ * (F * Fᴴ))) := by rw [Matrix.mul_assoc]
      _ = trace ((Fᴴ * (F * Fᴴ)) * F) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]

private theorem normalized_side_mix_scale (u n : ℝ) (hu : 0 < u) (hn : 0 < n) :
    Real.sqrt (u/n) * (1/Real.sqrt u) = 1/Real.sqrt n := by
  rw [Real.sqrt_div hu.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hu), ne_of_gt (Real.sqrt_pos.mpr hn)]

/-- Normalizing each side separately and restoring the measured coarse
weights yields a single normalized complementary Gram operator. -/
private theorem sides_to_normalized_total (F : Factor)
    (hx : 0 < blockRaw (F*Fᴴ) 0 0) (hy : 0 < blockRaw (F*Fᴴ) 1 1)
    (hn : 0 < denominator (F*Fᴴ)) :
    let n := denominator (F*Fᴴ)
    let x := blockRaw (F*Fᴴ) 0 0
    let y := blockRaw (F*Fᴴ) 1 1
    Real.sqrt (x/n) • ((1/Real.sqrt x) • rawSide F 0) +
      Real.sqrt (y/n) • ((1/Real.sqrt y) • rawSide F 1) =
        (1/Real.sqrt n) • (Fᴴ*F) := by
  dsimp only
  rw [smul_smul, smul_smul, normalized_side_mix_scale _ _ hx hn,
    normalized_side_mix_scale _ _ hy hn, ← smul_add, rawSide_total]

end

end GramReadings

open Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section

namespace AddressFactor
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Quantum.Matrix.CartesianVariance (frobSq_eq_sum)

abbrev Factor := Matrix Address (Fin 8) ℂ

private def addressEquiv : Address ≃ Fin 8 :=
  ((Equiv.refl (Fin 2)).prodCongr (finProdFinEquiv : Corner ≃ Fin 4)).trans
    (finProdFinEquiv : Fin 2 × Fin 4 ≃ Fin 8)

/-- Every positive address matrix has a Gram factor with exactly eight columns. -/
private theorem exists_factor (ρ : StateMatrix) (pos : ρ.PosSemidef) :
    ∃ F : Factor, F * Fᴴ = ρ := by
  let G := CFC.sqrt ρ
  have hG : G.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have squared : G * G = ρ := by
    simpa only [pow_two] using CFC.sq_sqrt ρ (Matrix.nonneg_iff_posSemidef.mpr pos)
  let F : Factor := G.submatrix id addressEquiv.symm
  refine ⟨F, ?_⟩
  have adj : Fᴴ = G.submatrix addressEquiv.symm id := by
    ext i j
    change star (G j (addressEquiv.symm i)) = G (addressEquiv.symm i) j
    exact hG.apply _ _
  rw [adj]
  change G.submatrix id addressEquiv.symm * G.submatrix addressEquiv.symm id = _
  rw [← Matrix.submatrix_mul G G id addressEquiv.symm id addressEquiv.symm.bijective,
    Matrix.submatrix_id_id, squared]

/-- Multiplying an eight-column frame by a real scalar rescales its squared
Frobenius norm by that scalar squared. -/
private theorem frob_real_scale (s : ℝ) (A : Matrix (Fin 8) (Fin 8) ℂ) :
    RHLinalg.frobSq (s • A) = s^2 * RHLinalg.frobSq A := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul, pow_two]

end AddressFactor

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (frob_real_scale)

noncomputable section

private def sideRoot (F : Factor) (s : Fin 2) : ℝ :=
  Real.sqrt (blockRaw (F*Fᴴ) s s)

private def frameRow (F : Factor) (s : Fin 2) (i : Corner) : SideFrame :=
  (1/sideRoot F s) • rowOuter (F (s,i))

private theorem frameRowSum (F : Factor) (s : Fin 2) :
    (∑ i : Corner, frameRow F s i) = (1/sideRoot F s) • rawSide F s := by
  simp only [frameRow, rawSide, Finset.smul_sum]

private theorem inv_root_sq (x : ℝ) (pos : 0 < x) :
    (1/Real.sqrt x)^2 = 1/x := by
  rw [div_pow, one_pow, Real.sq_sqrt pos.le]

private theorem frameRow_unit (F : Factor) (s : Fin 2)
    (positive : 0 < blockRaw (F*Fᴴ) s s) :
    RHLinalg.frobSq (∑ i : Corner, frameRow F s i) = 1 := by
  rw [frameRowSum, frob_real_scale, sideRoot, inv_root_sq _ positive, rawSide_frob]
  exact one_div_mul_cancel (ne_of_gt positive)

private theorem scaled_trace_pair (r s : ℝ) (A B : SideFrame) :
    (((r • A) * (s • B)).trace).re = (r*s) * (A*B).trace.re := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp [Complex.real_smul, Complex.mul_re, mul_assoc]

private theorem frameRow_norms (F : Factor) (s : Fin 2)
    (positive : 0 < blockRaw (F*Fᴴ) s s) :
    (∑ i : Corner, RHLinalg.frobSq (frameRow F s i)) =
      ((∑ i : Corner, RHLinalg.frobSq (rowOuter (F (s,i)))) /
        blockRaw (F*Fᴴ) s s) := by
  simp_rw [frameRow, frob_real_scale, sideRoot, inv_root_sq _ positive]
  rw [← Finset.mul_sum, one_div_mul_eq_div]

private theorem frameRow_cross (F : Factor) :
    (((∑ i : Corner, frameRow F 0 i) * (∑ i : Corner, frameRow F 1 i)).trace).re =
      blockRaw (F*Fᴴ) 0 1 / (sideRoot F 0 * sideRoot F 1) := by
  rw [frameRowSum, frameRowSum, scaled_trace_pair, side_pair_block]
  rw [div_mul_div_comm, one_mul, one_div_mul_eq_div]

private theorem frameRow_cross_diagonal (F : Factor) :
    ∑ i : Corner, ((frameRow F 0 i * frameRow F 1 i).trace).re =
      ((∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) /
        (sideRoot F 0 * sideRoot F 1)) := by
  simp_rw [frameRow, scaled_trace_pair]
  rw [← Finset.mul_sum, div_mul_div_comm, one_mul, one_div_mul_eq_div]

end

end GramReadings

namespace GramReadings

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (frob_real_scale)
noncomputable section

private theorem normalize_share (u x n : ℝ) (hx : x ≠ 0) (hn : n ≠ 0) :
    (u/n)/(x/n) = u/x := by
  field_simp

private theorem cosine_scale (x y z n : ℝ) (hx : 0 < x) (hy : 0 < y) (hn : 0 < n) :
    ((z+z)/n)/(2*Real.sqrt ((x/n)*(y/n))) = z/(Real.sqrt x*Real.sqrt y) := by
  rw [Real.sqrt_mul (div_nonneg hx.le hn.le), Real.sqrt_div hx.le, Real.sqrt_div hy.le]
  have root_sq := Real.sq_sqrt hn.le
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hx), ne_of_gt (Real.sqrt_pos.mpr hy),
    ne_of_gt (Real.sqrt_pos.mpr hn), ne_of_gt hn]
  linear_combination 2*z*root_sq

/-- The normalized frame data coincide with the group masses and the
three equal-corner shares extracted by the six-outcome measurement. -/
private theorem normalized_readout_shares (F : Factor)
    (hx : 0 < blockRaw (F*Fᴴ) 0 0) (hy : 0 < blockRaw (F*Fᴴ) 1 1)
    (hz : 0 < blockRaw (F*Fᴴ) 0 1) (hn : 0 < denominator (F*Fᴴ)) :
    let ρ := F*Fᴴ
    let x := coarseMass ρ 0
    let y := coarseMass ρ 1
    let z := coarseMass ρ 2
    let α := addressMass ρ 0/x
    let β := addressMass ρ 2/y
    let γ := addressMass ρ 4/z
    let c := z/(2*Real.sqrt (x*y))
    let A := ∑ i : Corner, frameRow F 0 i
    let B := ∑ i : Corner, frameRow F 1 i
    let H := Real.sqrt x • A + Real.sqrt y • B
    RHLinalg.frobSq A = 1 ∧ RHLinalg.frobSq B = 1 ∧
    (∑ i : Corner, RHLinalg.frobSq (frameRow F 0 i)) = α ∧
    (∑ i : Corner, RHLinalg.frobSq (frameRow F 1 i)) = β ∧
    (A*B).trace.re = c ∧
    (∑ i : Corner, (frameRow F 0 i * frameRow F 1 i).trace.re) = c*γ ∧
    RHLinalg.frobSq H = 1 := by
  let ρ := F*Fᴴ
  let n := denominator ρ
  let u := blockRaw ρ 0 0
  let v := blockRaw ρ 1 1
  let w := blockRaw ρ 0 1
  let a := combine (rawWeight ρ) 0
  let b := combine (rawWeight ρ) 2
  let g := combine (rawWeight ρ) 4
  let c := ((w+w)/n)/(2*Real.sqrt ((u/n)*(v/n)))
  have coarseCross : coarseMass ρ 2 = (w+w)/n := by
    change (w + blockRaw ρ 1 0)/n = _
    rw [raw_cross_symm]
  have roots_eq : c = w/(sideRoot F 0 * sideRoot F 1) :=
    cosine_scale u v w n hx hy hn
  obtain ⟨eqA,eqB,eqG⟩ := equal_corner_numerators F
  dsimp only
  rw [coarseCross]
  refine ⟨frameRow_unit F 0 hx, frameRow_unit F 1 hy, ?_, ?_, ?_, ?_, ?_⟩
  · change _ = (a/n)/(u/n)
    rw [frameRow_norms F 0 hx, eqA, normalize_share _ _ _ (ne_of_gt hx) (ne_of_gt hn)]
  · change _ = (b/n)/(v/n)
    rw [frameRow_norms F 1 hy, eqB, normalize_share _ _ _ (ne_of_gt hy) (ne_of_gt hn)]
  · change _ = c
    rw [frameRow_cross, roots_eq]
  · change _ = c*((g/n)/((w+w)/n))
    change 2 * (∑ i : Corner, (rowOuter (F (0,i)) * rowOuter (F (1,i))).trace.re) = g at eqG
    rw [frameRow_cross_diagonal, roots_eq, ← eqG,
      normalize_share _ _ _ (ne_of_gt (by positivity : 0 < w+w)) (ne_of_gt hn)]
    have hp : sideRoot F 0 * sideRoot F 1 ≠ 0 :=
      mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hx)) (ne_of_gt (Real.sqrt_pos.mpr hy))
    field_simp [hp, ne_of_gt (show 0 < w from hz)]
    ring
  · change RHLinalg.frobSq (Real.sqrt (u/n) • (∑ i, frameRow F 0 i) +
      Real.sqrt (v/n) • (∑ i, frameRow F 1 i)) = 1
    rw [frameRowSum, frameRowSum]
    change RHLinalg.frobSq
      (Real.sqrt (u/n) • ((1/Real.sqrt u) • rawSide F 0) +
        Real.sqrt (v/n) • ((1/Real.sqrt v) • rawSide F 1)) = 1
    have mix := sides_to_normalized_total F hx hy hn
    change _ = (1/Real.sqrt n) • (Fᴴ*F) at mix
    rw [mix, frob_real_scale,
      inv_root_sq n hn, ← complementary_gram_energy]
    exact one_div_mul_cancel (ne_of_gt hn)

end
end GramReadings


open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (exists_factor addressEquiv)
open GramReadings (sideRoot frameRow frameRowSum sides_to_normalized_total
  normalized_readout_shares raw_cross_symm rowOuter rowOuter_psd)
open HermitianFrame (normalized_frame_bound sortedEigen sortedEigen_smul_at complex_smul_eq_real)
noncomputable section

private def canonicalDensity (ρ : StateMatrix) : Matrix (Fin 8) (Fin 8) ℂ :=
  ρ.submatrix addressEquiv.symm addressEquiv.symm

private theorem original_largest (ρ : StateMatrix) (pos : ρ.PosSemidef) :
    sortedEigen (pos.submatrix addressEquiv.symm).isHermitian 0 =
      pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩ := by
  have ch : (canonicalDensity ρ).charpoly = ρ.charpoly := charpoly_reindex addressEquiv ρ
  have hA := (pos.submatrix addressEquiv.symm).isHermitian
  have hB := pos.isHermitian
  have hList := congrArg (fun p : Polynomial ℂ => (p.roots.map Complex.re).sort (· ≥ ·)) ch
  change ((ρ.submatrix addressEquiv.symm addressEquiv.symm).charpoly.roots.map RCLike.re).sort (· ≥ ·) =
    (ρ.charpoly.roots.map RCLike.re).sort (· ≥ ·) at hList
  rw [hA.sort_roots_charpoly_eq_eigenvalues₀, hB.sort_roots_charpoly_eq_eigenvalues₀] at hList
  have h0 := congrArg (fun l : List ℝ => l[0]?) hList
  simpa [List.getElem?_ofFn, sortedEigen] using h0

private theorem gram_sorted_equality (F : Matrix Address (Fin 8) ℂ)
    (leftHerm : (canonicalDensity (F*Fᴴ)).IsHermitian) (rightHerm : (Fᴴ*F).IsHermitian) :
    sortedEigen leftHerm = sortedEigen rightHerm := by
  let E := addressEquiv.symm
  let Q := F.submatrix E id
  have a : Q*Qᴴ = canonicalDensity (F*Fᴴ) := by
    simp only [Q, conjTranspose_submatrix, canonicalDensity]
    rw [← submatrix_mul F Fᴴ E id E Function.bijective_id]
  have b : Qᴴ*Q = Fᴴ*F := by
    simp only [Q, conjTranspose_submatrix]
    rw [← submatrix_mul Fᴴ F id E id E.bijective, submatrix_id_id]
  have ch : (canonicalDensity (F*Fᴴ)).charpoly = (Fᴴ*F).charpoly := by
    rw [← a, ← b, charpoly_mul_comm]
  have ev : leftHerm.eigenvalues₀ = rightHerm.eigenvalues₀ := by
    rw [← List.ofFn_inj, ← leftHerm.sort_roots_charpoly_eq_eigenvalues₀,
      ← rightHerm.sort_roots_charpoly_eq_eigenvalues₀, ch]
  unfold sortedEigen
  rw [ev]

set_option maxHeartbeats 1000000 in
/-- The six actual address readings give the residual and the trace-one
spectral concentration bound in the book. -/
theorem largest_eigenvalue_from_six_readings (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1) (hz : 0 < coarseMass ρ 2) :
    let x := coarseMass ρ 0
    let y := coarseMass ρ 1
    let z := coarseMass ρ 2
    let α := addressMass ρ 0 / x
    let β := addressMass ρ 2 / y
    let γ := addressMass ρ 4 / z
    let c := z/(2*Real.sqrt (x*y))
    let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
    let d := Real.sqrt (2*(1-c))
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    0 ≤ D ∧ (e < 1 →
      Real.sqrt (1-e^2) / (Real.sqrt (1-e^2) + Real.sqrt 7 * e) ≤
        pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩) := by
  obtain ⟨F, rfl⟩ := exists_factor ρ pos
  let ρ : StateMatrix := F*Fᴴ
  let n := denominator ρ
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let α := addressMass ρ 0/x
  let β := addressMass ρ 2/y
  let γ := addressMass ρ 4/z
  let c := z/(2*Real.sqrt (x*y))
  let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
  let d := Real.sqrt (2*(1-c))
  let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
  have hn : 0 < n := denominator_positive ρ (by
    intro eq
    change F*Fᴴ = 0 at eq
    rw [eq, Matrix.trace_zero] at traceOne
    exact zero_ne_one traceOne)
  have u0 : 0 < blockRaw ρ 0 0 := by
    change 0 < blockRaw ρ 0 0 / n at hx
    exact (div_pos_iff_of_pos_right hn).mp hx
  have v0 : 0 < blockRaw ρ 1 1 := by
    change 0 < blockRaw ρ 1 1 / n at hy
    exact (div_pos_iff_of_pos_right hn).mp hy
  have w0 : 0 < blockRaw ρ 0 1 := by
    change 0 < (blockRaw ρ 0 1 + blockRaw ρ 1 0)/n at hz
    rw [raw_cross_symm F] at hz
    linarith [(div_pos_iff_of_pos_right hn).mp hz]
  obtain ⟨uUnit,vUnit,hα,hβ,hc,hγ,hH⟩ := normalized_readout_shares F u0 v0 w0 hn
  let cornerEq : Fin 4 ≃ Corner := (finProdFinEquiv : Corner ≃ Fin 4).symm
  let S (i : Fin 4) := frameRow F 0 (cornerEq i)
  let T (i : Fin 4) := frameRow F 1 (cornerEq i)
  have pS (i : Fin 4) : (S i).PosSemidef :=
    (rowOuter_psd _).smul (by unfold sideRoot; positivity)
  have pT (i : Fin 4) : (T i).PosSemidef :=
    (rowOuter_psd _).smul (by unfold sideRoot; positivity)
  have rT (i : Fin 4) : (T i).rank ≤ 1 := by
    dsimp [T, frameRow, rowOuter]
    rw [← smul_vecMulVec]
    exact rank_vecMulVec_le _ _
  have sSum : ∑ i, S i = ∑ i : Corner, frameRow F 0 i :=
    cornerEq.sum_comp (frameRow F 0)
  have tSum : ∑ i, T i = ∑ i : Corner, frameRow F 1 i :=
    cornerEq.sum_comp (frameRow F 1)
  have aSum : (∑ i, RHLinalg.frobSq (S i)) = α :=
    (cornerEq.sum_comp (fun j => RHLinalg.frobSq (frameRow F 0 j))).trans hα
  have bSum : (∑ i, RHLinalg.frobSq (T i)) = β :=
    (cornerEq.sum_comp (fun j => RHLinalg.frobSq (frameRow F 1 j))).trans hβ
  have cSum : ((∑ i, S i) * (∑ i, T i)).trace.re = c := by rw [sSum,tSum]; exact hc
  have pairSum : (∑ i, (S i * T i).trace.re) = c*γ :=
    (cornerEq.sum_comp (fun j => (frameRow F 0 j * frameRow F 1 j).trace.re)).trans hγ
  have sUnit : RHLinalg.frobSq (∑ i, S i) = 1 := by rw [sSum]; exact uUnit
  have tUnit : RHLinalg.frobSq (∑ i, T i) = 1 := by rw [tSum]; exact vUnit
  have combinedUnit :
      RHLinalg.frobSq (Real.sqrt x • (∑ i, S i) + Real.sqrt y • (∑ i, T i)) = 1 := by
    rw [sSum, tSum]
    exact hH
  obtain ⟨psd, D0, lower⟩ := normalized_frame_bound S T t x y α β c γ ht.le ht1 hx.le hy.le
    pS pT rT sUnit tUnit aSum bSum cSum pairSum combinedUnit
  refine ⟨D0, fun eSmall => ?_⟩
  let H : Matrix (Fin 8) (Fin 8) ℂ := Real.sqrt x • (∑ i, S i) + Real.sqrt y • (∑ i, T i)
  let f : ℝ := 1/Real.sqrt n
  have ident : H = f • (Fᴴ*F) := by
    dsimp only [H]
    rw [sSum,tSum,frameRowSum,frameRowSum]
    exact sides_to_normalized_total F u0 v0 hn
  have fp : 0 < f := one_div_pos.mpr (Real.sqrt_pos.mpr hn)
  have hG : (Fᴴ*F).IsHermitian := isHermitian_conjTranspose_mul_self F
  have hscaled : ((f:ℂ) • (Fᴴ*F)).IsHermitian := hG.smul (by simp [IsSelfAdjoint])
  have GTrace : (Fᴴ*F).trace = 1 := (Matrix.trace_mul_comm Fᴴ F).trans traceOne
  have hTrace : H.trace.re = f := by
    rw [ident, Matrix.trace_smul, GTrace]
    simp [Complex.real_smul]
  have scaleEig : sortedEigen psd.isHermitian 0 = f * sortedEigen hG 0 := by
    have hident : H = (f:ℂ) • (Fᴴ*F) := ident.trans (complex_smul_eq_real _ _).symm
    exact (by simpa only [← hident] using sortedEigen_smul_at hG f fp.le hscaled 0)
  have pass := lower eSmall
  change _ ≤ sortedEigen psd.isHermitian 0 / H.trace.re at pass
  rw [scaleEig, hTrace, mul_comm f, mul_div_cancel_right₀ _ fp.ne'] at pass
  rw [← gram_sorted_equality F (pos.submatrix addressEquiv.symm).isHermitian hG] at pass
  exact pass.trans_eq (original_largest (F*Fᴴ) pos)

end


namespace NumericBounds

/-- The quantitative spectral estimate clears 0.97 at the specified
one-millionth error tolerances and parameter one half. -/
private theorem half_parameter_guarantee (x y D c : ℝ)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (sideMass : x + y ≤ 1)
    (d0 : 0 ≤ D) (d1 : D ≤ 1/1000000)
    (c0 : 1 - 1/1000000 ≤ c) (c1 : c ≤ 1) :
    let d := Real.sqrt (2*(1-c))
    let e := 2 * (Real.sqrt x + Real.sqrt y) * (2*Real.sqrt D+d) + Real.sqrt y*d
    e < 1 ∧ 97/100 < Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) := by
  dsimp
  let u := Real.sqrt x
  let v := Real.sqrt y
  let a := Real.sqrt D
  let d := Real.sqrt (2*(1-c))
  let e := 2*(u+v)*(2*a+d)+v*d
  change e < 1 ∧ 97/100 < Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have dist0 : 0 ≤ d := Real.sqrt_nonneg _
  have usq : u^2 = x := Real.sq_sqrt x0
  have vsq : v^2 = y := Real.sq_sqrt y0
  have abound : a ≤ 1/1000 := (sq_le_sq₀ a0 (by norm_num)).mp (by
    change (Real.sqrt D)^2 ≤ _
    rw [Real.sq_sqrt d0]
    linarith)
  have distBound : d ≤ 142/100000 := (sq_le_sq₀ dist0 (by norm_num)).mp (by
    change (Real.sqrt (2*(1-c)))^2 ≤ _
    rw [Real.sq_sqrt (by linarith)]
    linarith)
  have sideBound : u+v ≤ 142/100 := (sq_le_sq₀ (add_nonneg u0 v0) (by norm_num)).mp (by
    nlinarith [sq_nonneg (u-v)])
  have secondBound : v ≤ 1 := (sq_le_sq₀ v0 (by norm_num)).mp (by linarith)
  have uncertain := mul_le_mul (show 2*(u+v) ≤ 284/100 by linarith) (show 2*a+d ≤ 342/100000 by linarith)
    (by positivity : 0 ≤ 2*a+d) (by norm_num : 0 ≤ (284:ℝ)/100)
  have last := mul_le_mul secondBound distBound dist0 (by norm_num : 0 ≤ (1:ℝ))
  have e0 : 0 ≤ e := by positivity
  have eBound : e ≤ 112/10000 := by dsimp [e]; linarith
  have remain : 0 ≤ 1-e^2 := by nlinarith [mul_nonneg e0 (sub_nonneg.mpr eBound)]
  have leading : 999/1000 ≤ Real.sqrt (1-e^2) :=
    (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      rw [Real.sq_sqrt remain]
      nlinarith [mul_nonneg e0 (sub_nonneg.mpr eBound)])
  have tailConstant : Real.sqrt 7 ≤ 8/3 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]
      norm_num)
  have tail := mul_le_mul tailConstant eBound e0 (by norm_num : 0 ≤ (8:ℝ)/3)
  have positive : 0 < Real.sqrt (1-e^2)+Real.sqrt 7*e :=
    add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) e0)
  refine ⟨by linarith, (lt_div_iff₀ positive).mpr ?_⟩
  linarith

end NumericBounds

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open AddressFactor (addressEquiv)
open HermitianFrame (sortedEigen)
noncomputable section

/-- The actual six readings certify a leading eigenvalue strictly above 0.97
under the two one-part-per-million tolerances at parameter one half. -/
theorem half_parameter_certificate (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1) (hz : 0 < coarseMass ρ 2)
    (cosine : 1-1/1000000 ≤ coarseMass ρ 2/(2*Real.sqrt (coarseMass ρ 0*coarseMass ρ 1)))
    (residual :
      let α := addressMass ρ 0 / coarseMass ρ 0
      let β := addressMass ρ 2 / coarseMass ρ 1
      let γ := addressMass ρ 4 / coarseMass ρ 2
      let c := coarseMass ρ 2/(2*Real.sqrt (coarseMass ρ 0*coarseMass ρ 1))
      β-1/4+(1/2:ℝ)^2*(α-1/4)-2*(1/2:ℝ)*c*(γ-1/4) ≤ 1/1000000) :
    97/100 < pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩ := by
  let x := coarseMass ρ 0
  let y := coarseMass ρ 1
  let z := coarseMass ρ 2
  let α := addressMass ρ 0/x
  let β := addressMass ρ 2/y
  let γ := addressMass ρ 4/z
  let c := z/(2*Real.sqrt (x*y))
  let D := β-1/4+(1/2:ℝ)^2*(α-1/4)-2*(1/2:ℝ)*c*(γ-1/4)
  let d := Real.sqrt (2*(1-c))
  let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-(1/2:ℝ))+Real.sqrt y*d
  have course : coarseMass ρ = ![x,y,z] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨x0,y0,z0,mass,cSquare⟩ := (coarse_region_iff x y z).mp ⟨ρ,pos,traceOne,course⟩
  have c1 : c ≤ 1 := by
    have rootPos : 0 < Real.sqrt (x*y) := Real.sqrt_pos.mpr (mul_pos hx hy)
    unfold c
    apply (div_le_one (mul_pos (by norm_num) rootPos)).2
    apply (sq_le_sq₀ z0 (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg x0 y0)]
    nlinarith only [cSquare]
  obtain ⟨D0, bound⟩ := largest_eigenvalue_from_six_readings ρ pos traceOne (1/2)
    (by norm_num) (by norm_num) hx hy hz
  change 0 ≤ D at D0
  change D ≤ 1/1000000 at residual
  obtain ⟨small, high⟩ :=
    NumericBounds.half_parameter_guarantee x y D c x0 y0
      (by linarith) D0 residual cosine c1
  have eForm : e = 2*(Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)+Real.sqrt y*d := by
    dsimp [e]
    ring
  have eSmall : e < 1 := by rw [eForm]; exact small
  have actualBound := bound eSmall
  change Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) ≤ _ at actualBound
  have strict : 97/100 < Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) := by
    rw [eForm]
    exact high
  exact strict.trans_le actualBound

end
end
end
open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open SideSwap (swapAddress swapped_data swapped_largest)
open _root_.Matrix

/-- The same spectral bound applies with the two sides interchanged.
Both inequalities concern the largest eigenvalue of the original density. -/
theorem largest_eigenvalue_from_six_readings_swapped (ρ : StateMatrix) (pos : ρ.PosSemidef)
    (traceOne : ρ.trace = 1) (t : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hx : 0 < coarseMass ρ 0) (hy : 0 < coarseMass ρ 1) (hz : 0 < coarseMass ρ 2) :
    let x := coarseMass ρ 1
    let y := coarseMass ρ 0
    let z := coarseMass ρ 2
    let α := addressMass ρ 2 / x
    let β := addressMass ρ 0 / y
    let γ := addressMass ρ 4 / z
    let c := z/(2*Real.sqrt (x*y))
    let D := β-1/4+t^2*(α-1/4)-2*t*c*(γ-1/4)
    let d := Real.sqrt (2*(1-c))
    let e := (Real.sqrt x+Real.sqrt y)*(2*Real.sqrt D+d)/(1-t)+Real.sqrt y*d
    0 ≤ D ∧ (e < 1 →
      Real.sqrt (1-e^2)/(Real.sqrt (1-e^2)+Real.sqrt 7*e) ≤
        pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩) := by
  let σ := ρ.submatrix swapAddress swapAddress
  have posσ : σ.PosSemidef := pos.submatrix swapAddress
  have traceσ : σ.trace = 1 := by
    change (∑ i, ρ (swapAddress i) (swapAddress i)) = 1
    rw [Equiv.sum_comp swapAddress (fun i => ρ i i)]
    exact traceOne
  obtain ⟨x,y,z,a,b,c⟩ := swapped_data ρ
  change coarseMass σ 0 = coarseMass ρ 1 at x
  change coarseMass σ 1 = coarseMass ρ 0 at y
  change coarseMass σ 2 = coarseMass ρ 2 at z
  change addressMass σ 0 = addressMass ρ 2 at a
  change addressMass σ 2 = addressMass ρ 0 at b
  change addressMass σ 4 = addressMass ρ 4 at c
  have largest : posσ.isHermitian.eigenvalues₀ ⟨0, by decide⟩ =
      pos.isHermitian.eigenvalues₀ ⟨0, by decide⟩ :=
    swapped_largest ρ pos
  have bound := largest_eigenvalue_from_six_readings σ posσ traceσ t ht ht1
    (by rwa [x]) (by rwa [y]) (by rwa [z])
  change 0 ≤ _ ∧ _ at bound ⊢
  simpa only [x,y,z,a,b,c,largest] using bound

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixMassSpectralStability
