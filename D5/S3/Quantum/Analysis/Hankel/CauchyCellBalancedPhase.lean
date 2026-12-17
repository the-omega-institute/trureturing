/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellBalancedPhase
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Cauchy cell field has a nonzero balanced phase recurring at continuity points. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellScaleMixture
import D5.S3.Quantum.Analysis.TraceClass.Compact
import D5.S3.Quantum.Analysis.CompactEigenbasis
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Omega original.

Inside one phase period the field is the uniform limit of its exponential
alias series. The balanced point has vanishing local trace on every measurable
subset of the cell, while the full operator is nonzero. Periodicity supplies
arbitrarily late evaluations of that same point with continuity at each time.
-/

open Filter Function MeasureTheory Real Set
open D5.S3.Quantum.Analysis.Hankel
open scoped Topology

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell

noncomputable section

/-- The signed phase field is trace-norm continuous in the interior of one period. -/
theorem equalCellOscillation_phase_continuousOn {b : ℝ} (hb : 0 < b) :
    ContinuousOn (equalCellOscillation b) (Ioo 0 phasePeriod) := by
  let P := phasePeriod
  have hP : 0 < P := Fact.out
  let q := exp (-P / b)
  have hq : |q| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hP) hb
  let terms (n : ℕ) (θ : ℝ) : TraceClass (Cell 1) :=
    (exp (-(θ + P * n) / b) / b) • unitCellProjection (θ + P * n)
  have hterms (n : ℕ) : Continuous (terms n) := by
    have hphase : Continuous (fun θ : ℝ => θ + P * (n : ℝ)) := by fun_prop
    change Continuous (fun θ : ℝ =>
      (exp (-(θ + P * n) / b) / b) • unitCellProjection (θ + P * n))
    exact ((Real.continuous_exp.comp (hphase.neg.div_const b)).div_const b).smul
      (unitCellProjection_lipschitz.continuous.comp hphase)
  have hbound (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo 0 P) : ‖terms n θ‖ ≤ q ^ n / b := by
    change ‖(exp (-(θ + P * n) / b) / b) • unitCellProjection (θ + P * n)‖ ≤ _
    rw [norm_smul, unitCellProjection_norm, mul_one,
      Real.norm_of_nonneg (div_nonneg (exp_pos _).le hb.le)]
    apply div_le_div_of_nonneg_right _ hb.le
    rw [show q ^ n = exp ((n : ℝ) * (-P / b)) from (exp_nat_mul _ _).symm]
    apply exp_le_exp.mpr
    rw [show -(θ + P * n) / b = -θ / b + (n : ℝ) * (-P / b) by ring]
    exact add_le_of_nonpos_left (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.1.le) hb.le)
  have hM : Summable (fun n : ℕ => q ^ n / b) :=
    (summable_geometric_of_abs_lt_one hq).div_const b
  have hc : ContinuousOn (fun θ => ∑' n, terms n θ) (Ioo 0 P) :=
    continuousOn_tsum (fun n => (hterms n).continuousOn) hM hbound
  let reference := ∫ t, density b t • unitCellProjection t
  refine ((hc.const_smul P).sub (continuousOn_const (c := reference))).congr ?_
  intro θ hθ
  have hn : Summable (fun n : ℕ => terms n θ) :=
    hM.of_norm_bounded (fun n => hbound n θ hθ)
  have hi : HasSum (Int.rec (fun n : ℕ => terms n θ)
      (fun _ => (0 : TraceClass (Cell 1)))) (∑' n, terms n θ) := by
    simpa only [add_zero] using hn.hasSum.int_rec hasSum_zero
  have hsplit (j : ℤ) :
      density b (θ + P * j) • unitCellProjection (θ + P * j) =
        Int.rec (fun n : ℕ => terms n θ) (fun _ => (0 : TraceClass (Cell 1))) j := by
    cases j with
    | ofNat n =>
      have ht : 0 < θ + P * (n : ℝ) :=
        add_pos_of_pos_of_nonneg hθ.1 (mul_nonneg hP.le (Nat.cast_nonneg n))
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, density, ite_eq_left ht, terms]
    | negSucc n =>
      have ht : ¬ 0 < θ + P * (Int.negSucc n : ℤ) := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
        linarith only [hθ.2, mul_nonneg hP.le (Nat.cast_nonneg (α := ℝ) n)]
      rw [density, ite_eq_right ht, zero_smul]
  change P • (∑' j : ℤ, density b (θ + P * j) • unitCellProjection (θ + P * j))
    - (∫ t, density b t • unitCellProjection t) =
      P • (∑' n, terms n θ) - _
  simp only [hsplit, hi.tsum_eq, reference]

/-- A positive-width signed cell field has an interior phase with vanishing localized traces
and a nonzero spectral value. -/
theorem exists_interior_balanced_eigenvalue {b : ℝ} (hb : 0 < b) :
    ∃ φ ∈ Ioo 0 phasePeriod,
      (∀ s : Set ℝ, ∀ hs : MeasurableSet s,
        TraceClass.tracePairing (localizeCell s hs) (equalCellOscillation b φ) = 0) ∧
      ∃ (w : Set (Cell 1)) (e : HilbertBasis w ℂ (Cell 1)) (a : w → ℝ),
        (∀ i, (equalCellOscillation b φ).1 (e i) = (a i : ℂ) • e i) ∧
          ∃ j, a j ≠ 0 := by
  obtain ⟨φ, ⟨hφ, hmass⟩, _⟩ := exists_unique_aliasMass_eq_one (Fact.out : 0 < phasePeriod) hb
  refine ⟨φ, hφ, ?_, ?_⟩
  · intro s hs
    simp only [localized_trace_equalCellOscillation hb φ hs, hmass,
      Complex.ofReal_one, sub_self, zero_mul]
  · let A := equalCellOscillation b φ
    have hA : IsSelfAdjoint A.1 := equalCellOscillation_selfAdjoint hb φ
    obtain ⟨w, e, a, heig⟩ := D5.S3.Quantum.Analysis.CompactEigenbasis.exists_setIndex_real_eigenbasis_rclike
      (isCompactOperator_of_isTraceClass A.2) hA.isSymmetric
    refine ⟨w, e, a, heig, ?_⟩
    by_contra! h
    apply equalCellOscillation_ne_zero hb (φ := φ)
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change A.1 x = 0
    have hv (i : w) : A.1 (e i) = 0 := by
      change (equalCellOscillation b φ).1 (e i) = 0
      rw [heig i, h i]
      exact zero_smul ℂ (e i)
    have hs : HasSum (fun i : w => A.1 ((e.repr x i) • e i)) (A.1 x) :=
      (e.hasSum_repr x).mapL A.1
    have hz : HasSum (fun _ : w => (0 : Cell 1)) (A.1 x) := by
      simpa only [map_smul, hv, smul_zero] using hs
    exact hz.unique (hasSum_zero : HasSum (fun _ : w => (0 : Cell 1)) 0)

/-- From every target phase, any fixed interior incoming phase occurs at
positive times separated by one period. The incoming field is continuous at each such time. -/
private theorem exists_positive_repeated_incoming_phase {E : Type*} [TopologicalSpace E]
    {P : ℝ} (hP : 0 < P) {F : ℝ → E} (hp : Function.Periodic F P)
    (hc : ContinuousOn F (Ioo 0 P)) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Ioo 0 P) :
    ∃ t₀ ∈ Ioc 0 P, ∀ n : ℕ,
      F (θ - (t₀ + n * P)) = F φ ∧
        ContinuousAt (fun t => F (θ - t)) (t₀ + n * P) := by
  let t₀ := toIocMod hP 0 (θ - φ)
  let d := toIocDiv hP 0 (θ - φ)
  have ht₀ : t₀ ∈ Ioc 0 P := by
    simpa only [t₀, zero_add] using toIocMod_mem_Ioc hP 0 (θ - φ)
  have hd : t₀ + (d : ℝ) * P = θ - φ := by
    simpa only [t₀, d, zsmul_eq_mul] using toIocMod_add_toIocDiv_zsmul hP 0 (θ - φ)
  refine ⟨t₀, ht₀, fun n => ?_⟩
  let j : ℤ := d - n
  let r (t : ℝ) := θ - t - (j : ℝ) * P
  have hr : r (t₀ + n * P) = φ := by
    simp only [r, j, Int.cast_sub, Int.cast_natCast]
    linarith only [hd, show ((d : ℝ) - n) * P = (d : ℝ) * P - (n : ℝ) * P by ring]
  have heq (t : ℝ) : F (θ - t) = F (r t) := by
    have hshift := hp.int_mul j (r t)
    have ht : r t + (j : ℝ) * P = θ - t := by dsimp [r]; ring
    rwa [ht] at hshift
  refine ⟨(heq _).trans (congrArg F hr), ?_⟩
  have hFc : ContinuousAt F φ := hc.continuousAt (isOpen_Ioo.mem_nhds hφ)
  rw [show (fun t => F (θ - t)) = fun t => F (r t) from funext heq]
  exact (hr ▸ hFc).comp (show ContinuousAt r (t₀ + n * P) by dsimp [r]; fun_prop)

/-- The nonzero, balanced phase can be sampled repeatedly at positive times from
any output phase. All those evaluations are at continuity points. -/
theorem exists_repeated_balanced_phase_times {b : ℝ} (hb : 0 < b)
    (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Ioo 0 phasePeriod) :
    ∃ t₀ ∈ Ioc 0 phasePeriod, ∀ n : ℕ,
      equalCellOscillation b (θ - (t₀ + n * phasePeriod)) = equalCellOscillation b φ ∧
        ContinuousAt (fun t => equalCellOscillation b (θ - t)) (t₀ + n * phasePeriod) :=
  exists_positive_repeated_incoming_phase (Fact.out : 0 < phasePeriod)
    (equalCellOscillation_periodic b) (equalCellOscillation_phase_continuousOn hb) θ hφ

/-- Equality almost everywhere for the time law extends to a positive continuity point. -/
theorem eq_at_of_exponential_ae_eq {E : Type*} [TopologicalSpace E] [T2Space E]
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) {F G : ℝ → E}
    (h : F =ᵐ[exponentialMeasure c] G) (hF : ContinuousAt F t) (hG : ContinuousAt G t) :
    F t = G t := by
  by_contra hne
  have h₁ : {x | F x ≠ G x} ∈ 𝓝 t :=
    (hF.prodMk_nhds hG) (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have h₂ : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have hgood := ae_imp_of_ae_restrict ((exponentialMeasure_ae_iff hc).1 h)
  have hbad : volume (Ioi (0 : ℝ) ∩ {x | F x ≠ G x}) = 0 := by
    simpa only [ae_iff, Classical.not_imp, Set.inter_def, Set.mem_ofPred_eq, ne_eq] using hgood
  exact (Measure.measure_pos_of_mem_nhds volume (inter_mem h₂ h₁)).ne' hbad

end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
