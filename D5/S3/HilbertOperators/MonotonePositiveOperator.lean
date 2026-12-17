/- GID: D5/S3/HilbertOperators/MonotonePositiveOperator
   generality: G
   mirror-B: D5/B/S3/HilbertOperators/MonotonePositiveOperator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Increasing positive contractions have a strong Loewner supremum and a diagonal error bound. -/

module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Operator.Completeness
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
Omega original.

# Strong convergence of monotone positive contractions

An increasing net of positive contractions has a pointwise strong limit. The limit is a
positive contraction and the least upper bound in the Loewner order. Each vector error is
controlled by the remaining diagonal form.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

namespace D5.S3.HilbertOperators.MonotonePositiveOperator

universe u v

/-- A family of Hilbert-space operators over an inhabited directed preorder. -/
structure Problem where
  H : Type u
  [addH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℂ H]
  [completeH : CompleteSpace H]
  ι : Type v
  [orderι : Preorder ι]
  [directedι : IsDirectedOrder ι]
  [inhabitedι : Nonempty ι]
  A : ι → H →L[ℂ] H

attribute [instance] Problem.addH Problem.innerH Problem.completeH
  Problem.orderι Problem.directedι Problem.inhabitedι

/-- Observe the real quadratic form at an index and a Hilbert vector. -/
def readout (p : Problem.{u,v}) (input : p.ι × p.H) : ℝ :=
  (⟪p.A input.1 input.2, input.2⟫_ℂ).re

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

omit [CompleteSpace H] in
private theorem diagonal_mono {S T : H →L[ℂ] H} (h : S ≤ T) (x : H) :
    (⟪S x, x⟫_ℂ).re ≤ (⟪T x, x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_left x
  change 0 ≤ (⟪(T - S) x, x⟫_ℂ).re at hpos
  simpa only [sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg] using hpos

private theorem norm_le_one {T : H →L[ℂ] H} (hn : 0 ≤ T) (hu : T ≤ 1) : ‖T‖ ≤ 1 := by
  exact (CStarAlgebra.norm_le_one_iff_of_nonneg (A := H →L[ℂ] H) T hn).2 hu

private theorem contraction_error {T : H →L[ℂ] H} (hn : 0 ≤ T) (hu : T ≤ 1) (x : H) :
    ‖T x‖ ^ 2 ≤ (⟪T x, x⟫_ℂ).re := by
  have hsq : T * T ≤ T :=
    CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one (A := H →L[ℂ] H) hn (norm_le_one hn hu)
  have h := diagonal_mono hsq x
  have hT := (ContinuousLinearMap.nonneg_iff_isPositive.mp hn).inner_left_eq_inner_right
  change (⟪T (T x), x⟫_ℂ).re ≤ _ at h
  rw [hT (T x) x] at h
  exact le_trans (le_of_eq (norm_sq_eq_re_inner (𝕜 := ℂ) (T x))) h

omit [CompleteSpace H] in
private theorem positive_limit {T : ι → H →L[ℂ] H} {S : H →L[ℂ] H}
    (hS : ∀ x, Tendsto (fun i => T i x) atTop (𝓝 (S x)))
    (hT : ∀ᶠ i in atTop, 0 ≤ T i) : 0 ≤ S := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨?_, ?_⟩
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hS x).inner tendsto_const_nhds)
      (tendsto_const_nhds.inner (hS y))
      (hT.mono fun i hi =>
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hi).inner_left_eq_inner_right x y)
  · intro x
    exact ge_of_tendsto
      (Complex.continuous_re.continuousAt.tendsto.comp ((hS x).inner tendsto_const_nhds))
      (hT.mono fun i hi =>
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hi).re_inner_nonneg_left x)

private theorem vector_cauchy (A : ι → H →L[ℂ] H) (hA : Monotone A)
    (h0 : ∀ i, 0 ≤ A i) (h1 : ∀ i, A i ≤ 1) (x : H) :
    Cauchy (map (fun i => A i x) atTop) := by
  let d : ι → ℝ := fun i => (⟪A i x, x⟫_ℂ).re
  have hd : Monotone d := fun _ _ hij => diagonal_mono (hA hij) x
  have db : BddAbove (range d) :=
    ⟨(⟪x, x⟫_ℂ).re, forall_mem_range.mpr fun i => diagonal_mono (h1 i) x⟩
  have dlim := tendsto_atTop_ciSup hd db
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have hsmall : ∀ᶠ i in atTop, dist (d i) (⨆ j, d j) < (ε / 2) ^ 2 / 2 :=
    (Metric.tendsto_nhds.mp dlim) _ (by positivity)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hsmall
  refine ⟨{y | ∃ i ≥ i₀, A i x = y}, ?_, ?_⟩
  · exact eventually_atTop.mpr ⟨i₀, fun i hi => ⟨i, hi, rfl⟩⟩
  · intro y hy z hz
    obtain ⟨i, hi, rfl⟩ := hy
    obtain ⟨j, hj, rfl⟩ := hz
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hdiff (i : ι) (hi : i₀ ≤ i) (hik : i ≤ k) : dist (A k x) (A i x) < ε / 2 := by
      have hn : 0 ≤ A k - A i := sub_nonneg.mpr (hA hik)
      have hu : A k - A i ≤ 1 := (sub_le_self _ (h0 i)).trans (h1 k)
      have herr := contraction_error hn hu x
      simp only [sub_apply, inner_sub_left, Complex.sub_re] at herr
      rw [dist_eq_norm] at *
      change ‖A k x - A i x‖ ^ 2 ≤ d k - d i at herr
      have h_i := abs_lt.mp (show |d i - ⨆ l, d l| < (ε / 2) ^ 2 / 2 from hi₀ i hi)
      have h_k := abs_lt.mp (show |d k - ⨆ l, d l| < (ε / 2) ^ 2 / 2 from hi₀ k (hi.trans hik))
      nlinarith [norm_nonneg (A k x - A i x)]
    calc
      dist (A i x) (A j x) ≤ dist (A i x) (A k x) + dist (A k x) (A j x) :=
        dist_triangle _ _ _
      _ < ε := by
        rw [dist_comm (A i x) (A k x)]
        linarith [hdiff i hi hik, hdiff j hj hjk]

/-- A monotone net in the Loewner interval `[0, 1]` converges strongly to its least upper
bound. Its diagonal is the scalar supremum, which also controls the squared pointwise error. -/
theorem exists_strong_lub (p : Problem.{u,v}) :
    let observe := readout p
    Monotone p.A → (∀ i, 0 ≤ p.A i) → (∀ i, p.A i ≤ 1) →
    ∃ S : p.H →L[ℂ] p.H, 0 ≤ S ∧ S ≤ 1 ∧ IsLUB (range p.A) S ∧
      (∀ x, Tendsto (fun i => p.A i x) atTop (𝓝 (S x))) ∧
      (∀ x, (⟪S x, x⟫_ℂ).re = ⨆ i, observe (i, x)) ∧
      ∀ i x, ‖(S - p.A i) x‖ ^ 2 ≤ (⟪(S - p.A i) x, x⟫_ℂ).re := by
  classical
  intro observe hA h0 h1
  let A := p.A
  choose f hf using fun x =>
    cauchy_map_iff_exists_tendsto.mp (vector_cauchy A hA h0 h1 x)
  have hb : Bornology.IsBounded (range A) :=
    Metric.isBounded_iff_subset_closedBall (0 : p.H →L[ℂ] p.H) |>.mpr
      ⟨1, forall_mem_range.mpr fun i => by
        simpa using norm_le_one (h0 i) (h1 i)⟩
  let S := ContinuousLinearMap.ofTendstoOfBoundedRange f A (tendsto_pi_nhds.mpr hf) hb
  have hS (x : p.H) : Tendsto (fun i => A i x) atTop (𝓝 (S x)) := hf x
  have hS0 : 0 ≤ S := positive_limit hS (Eventually.of_forall h0)
  have hup (T : p.H →L[ℂ] p.H) (hT : ∀ i, A i ≤ T) : S ≤ T :=
    ContinuousLinearMap.le_def.mpr (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (positive_limit (fun x => tendsto_const_nhds.sub (hS x))
        (Eventually.of_forall fun i =>
          ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.le_def.mp (hT i)))))
  have hl (i : p.ι) : A i ≤ S :=
    ContinuousLinearMap.le_def.mpr (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (positive_limit (fun x => (hS x).sub tendsto_const_nhds)
        (eventually_atTop.mpr ⟨i, fun j hij =>
          ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.le_def.mp (hA hij))⟩)))
  have hsdiag (x : p.H) : (⟪S x, x⟫_ℂ).re = ⨆ i, observe (i, x) := by
    exact (IsLUB.range_of_tendsto (fun i => diagonal_mono (hl i) x)
      (Complex.continuous_re.continuousAt.tendsto.comp ((hS x).inner tendsto_const_nhds))).ciSup_eq.symm
  exact ⟨S, hS0, hup 1 h1,
    ⟨forall_mem_range.mpr hl, fun _ hT => hup _ (forall_mem_range.mp hT)⟩,
    hS, hsdiag, fun i => contraction_error (sub_nonneg.mpr (hl i))
      ((sub_le_self _ (h0 i)).trans (hup 1 h1))⟩

end D5.S3.HilbertOperators.MonotonePositiveOperator
