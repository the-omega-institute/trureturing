/- GID: D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow
   generality: G
   mirror-B: D5/B/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first paired finite length window recovers signed activity masses and actual native finite-support residual laws. -/

import D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography
import D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FourthSegmentLawRecovery
import D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.NativeConditionalControl
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow

open D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography

abbrev Weights (n : ℕ) := Fin n → ℝ

def nodes {n : ℕ} (r : Weights n) : Weights n :=
  fun i => r i * (1 - r i)

def oddCoefficients {n : ℕ} (r : Weights n) (w : Weights n × Weights n) :
    Weights n :=
  fun i => r i * w.1 i + (1-r i) * w.2 i

def evenCoefficients {n : ℕ} (r : Weights n) (w : Weights n × Weights n) :
    Weights n :=
  fun i => (1-r i)^2 * w.1 i + (r i)^2 * w.2 i

def window {n : ℕ} (r : Weights n) (w : Weights n × Weights n) :
    Weights n × Weights n :=
  (finiteMomentReadout (nodes r) (oddCoefficients r w),
   finiteMomentReadout (nodes r) (evenCoefficients r w))

private theorem nodes_inj {n : ℕ} {r : Weights n}
    (hinj : Function.Injective r) (hupper : ∀ i, r i ≤ 2/5) :
    Function.Injective (nodes r) := by
  intro i j hij
  apply hinj
  have hfac : (r i - r j) * (1 - r i - r j) = 0 := by
    change r i * (1-r i) = r j * (1-r j) at hij
    linear_combination hij
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · linarith [hupper i, hupper j]

private theorem local_recovery {r p q p' q' : ℝ}
    (hr₀ : 1/3 ≤ r) (hr₁ : r ≤ 2/5)
    (ho : r*p+(1-r)*q = r*p'+(1-r)*q')
    (he : (1-r)^2*p+r^2*q = (1-r)^2*p'+r^2*q') :
    p=p' ∧ q=q' := by
  have hd : r^3 - (1-r)^3 ≠ 0 := by
    apply ne_of_lt
    have h : r < 1-r := by linarith
    have hp : 0 ≤ r := by linarith
    have hq : 0 ≤ 1-r := by linarith
    have hz : 0 < (1-r)-r := by linarith
    have hv : 0 < (1-r)^2 + (1-r)*r + r^2 := by
      have hrpos : 0 < r := by linarith
      positivity
    have hw : 0 < ((1-r)-r) * ((1-r)^2 + (1-r)*r + r^2) := mul_pos hz hv
    nlinarith only [hw]
  have hp : (r^3-(1-r)^3)*(p-p') = 0 := by
    linear_combination r^2 * ho - (1-r)*he
  have hq : (r^3-(1-r)^3)*(q-q') = 0 := by
    linear_combination r*he - (1-r)^2*ho
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hd),
    sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hd)⟩

theorem window_injective {n : ℕ} (r : Weights n)
    (hinj : Function.Injective r)
    (hlower : ∀ i, 1/3 ≤ r i) (hupper : ∀ i, r i ≤ 2/5) :
    Function.Injective (window r) := by
  intro a b hab
  have hnodes := nodes_inj hinj hupper
  have hodd := finite_moment_readout_injective hnodes (congrArg Prod.fst hab)
  have heven := finite_moment_readout_injective hnodes (congrArg Prod.snd hab)
  have hrecovery (i : Fin n) := local_recovery (hlower i) (hupper i)
    (congrFun hodd i) (congrFun heven i)
  exact Prod.ext (funext fun i => (hrecovery i).1) (funext fun i => (hrecovery i).2)

theorem fixed_phase_odd_injective {n : ℕ} (r : Weights n) (beta : Bool)
    (hinj : Function.Injective r)
    (hlower : ∀ i, 1/3 ≤ r i) (hupper : ∀ i, r i ≤ 2/5) :
    Function.Injective (fun p : Weights n =>
      finiteMomentReadout (nodes r) (fun i => (if beta then 1-r i else r i)*p i)) := by
  intro a b h
  have hnodes := nodes_inj hinj hupper
  have hcoef := finite_moment_readout_injective hnodes h
  funext i
  have hnonzero : (if beta then 1-r i else r i) ≠ 0 := by
    cases beta <;> simp <;> linarith [hlower i, hupper i]
  exact mul_left_cancel₀ hnonzero (congrFun hcoef i)

/-- Every linear feature that determines the complete finite window on the
signed two-phase carrier must have at least twice the support cardinality. -/
theorem linear_feature_lower_bound {n k : ℕ} (r : Weights n)
    (hinj : Function.Injective r)
    (hlower : ∀ i, 1/3 ≤ r i) (hupper : ∀ i, r i ≤ 2/5)
    (f : (Weights n × Weights n) →ₗ[ℝ] (Fin k → ℝ))
    (determines : ∀ a b, f a = f b → window r a = window r b) :
    2*n ≤ k := by
  have hf : Function.Injective f := by
    intro a b hab
    exact window_injective r hinj hlower hupper (determines a b hab)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Weights, Module.finrank_prod, Module.finrank_pi, two_mul] using h

/-- The common odd/even window is a linear transformation of the signed mass. -/
def windowLinear {n : ℕ} (r : Weights n) :
    (Weights n × Weights n) →ₗ[ℝ] (Weights n × Weights n) where
  toFun := window r
  map_add' a b := by
    apply Prod.ext <;> funext j <;>
      simp only [window, finite_moment_readout_apply, oddCoefficients,
        evenCoefficients, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        mul_add, add_mul, ← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> ring
  map_smul' c a := by
    apply Prod.ext <;> funext j <;>
      simp only [window, finite_moment_readout_apply, oddCoefficients,
        evenCoefficients, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum] <;>
      apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- The full signed two-phase window has a fixed linear inverse, not
merely a set-theoretic injectivity property. -/
def windowLinearEquiv {n : ℕ} (r : Weights n)
    (hinj : Function.Injective r)
    (hlower : ∀ i, 1/3 ≤ r i) (hupper : ∀ i, r i ≤ 2/5) :
    (Weights n × Weights n) ≃ₗ[ℝ] (Weights n × Weights n) :=
  LinearEquiv.ofBijective (windowLinear r) ⟨window_injective r hinj hlower hupper,
    LinearMap.injective_iff_surjective.mp (window_injective r hinj hlower hupper)⟩

#print axioms linear_feature_lower_bound
#print axioms window_injective
#print axioms fixed_phase_odd_injective
end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow


namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open NativeConditionalControl.DepthLaw
open FourthSegmentLawRecovery.Rates FourthSegmentLawRecovery.Length FourthSegmentLawRecovery.RealAtoms FourthSegmentLawRecovery.Residual
open D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography

/-- An actual posterior has no mass outside this finite, explicitly indexed set. -/
def Supported {n : ℕ} (e : Fin n ↪ Depth) (ν : PMF Depth) : Prop :=
  ∀ k, k ∉ Set.range e → ν k = 0

def indexedRates {n : ℕ} (e : Fin n ↪ Depth) : Weights n :=
  fun i => (rate (e i) : ℝ)

def indexedMass {n : ℕ} (e : Fin n ↪ Depth) (ν : PMF Depth) (s : ActivePhase) :
    Weights n × Weights n :=
  match s with
  | .p => (fun i => (ν (e i)).toReal, 0)
  | .beta => (0, fun i => (ν (e i)).toReal)

private theorem supported_sum {n : ℕ} (e : Fin n ↪ Depth) (ν : PMF Depth)
    (hs : Supported e ν) (f : Depth → ℝ) :
    (∑' k, (ν k).toReal * f k) = ∑ i : Fin n, (ν (e i)).toReal * f (e i) := by
  classical
  rw [tsum_eq_sum (s := Finset.univ.map e)]
  · simp only [Finset.sum_map]
  · intro k hk
    have h : k ∉ Set.range e := by
      rintro ⟨i, rfl⟩
      exact hk (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [hs k h]

private theorem beta_odd (ν : PMF Depth) (j : ℕ) :
    (lengthMixture ν .beta {some (2*j+1)}).toReal =
       ∑' k, (ν k).toReal * (1-(rate k : ℝ)) * xi k^j := by
  cases j with
  | zero =>
    rw [(real_five_atoms ν 0).2.2.1]
    simp only [pow_zero, mul_one, mul_sub]
    rw [(pmf_real_summable ν).tsum_sub (mean_summable ν), pmf_real_sum]
    rfl
  | succ j =>
    rw [show 2*(j+1)+1 = 2*j+3 by omega, (real_five_atoms ν j).2.2.2.2]
    congr 1
    funext k
    rw [pow_succ]
    unfold xi
    ring

/-- Read the actual finite posterior's first n odd and n even lengths as the
algebraic paired window. This does not assert that arbitrary signed masses
are attained by positive native histories. -/
theorem actual_mixture_window {n : ℕ} (e : Fin n ↪ Depth) (ν : PMF Depth)
    (hs : Supported e ν) (s : ActivePhase) (j : Fin n) :
    (lengthMixture ν s {some (2*(j:ℕ)+1)}).toReal =
      (window (indexedRates e) (indexedMass e ν s)).1 j ∧
    (lengthMixture ν s {some (2*(j:ℕ)+2)}).toReal =
      (window (indexedRates e) (indexedMass e ν s)).2 j := by
  have hp := real_five_atoms ν (j:ℕ)
  cases s with
  | p =>
    constructor
    · rw [hp.1]
      simp only [window, finite_moment_readout_apply, oddCoefficients, nodes,
        indexedRates, indexedMass, Pi.zero_apply, mul_zero, add_zero]
      rw [show (∑' k, (ν k).toReal * (rate k:ℝ) * xi k^(j:ℕ)) =
        ∑' k, (ν k).toReal * ((rate k:ℝ) * xi k^(j:ℕ)) by simp_rw [mul_assoc]]
      rw [supported_sum e ν hs]
      apply Finset.sum_congr rfl
      intro i _
      unfold xi
      ring
    · rw [hp.2.1]
      simp only [window, finite_moment_readout_apply, evenCoefficients, nodes,
        indexedRates, indexedMass, Pi.zero_apply, mul_zero, add_zero]
      rw [show (∑' k, (ν k).toReal * (1-(rate k:ℝ))^2 * xi k^(j:ℕ)) =
        ∑' k, (ν k).toReal * ((1-(rate k:ℝ))^2 * xi k^(j:ℕ)) by simp_rw [mul_assoc]]
      rw [supported_sum e ν hs]
      apply Finset.sum_congr rfl
      intro i _
      unfold xi
      ring
  | beta =>
    constructor
    · rw [beta_odd]
      simp only [window, finite_moment_readout_apply, oddCoefficients, nodes,
        indexedRates, indexedMass, Pi.zero_apply, mul_zero, zero_add]
      rw [show (∑' k, (ν k).toReal * (1-(rate k:ℝ)) * xi k^(j:ℕ)) =
        ∑' k, (ν k).toReal * ((1-(rate k:ℝ)) * xi k^(j:ℕ)) by simp_rw [mul_assoc]]
      rw [supported_sum e ν hs]
      apply Finset.sum_congr rfl
      intro i _
      unfold xi
      ring
    · rw [hp.2.2.2.1]
      simp only [window, finite_moment_readout_apply, evenCoefficients, nodes,
        indexedRates, indexedMass, Pi.zero_apply, mul_zero, zero_add]
      rw [show (∑' k, (ν k).toReal * (rate k:ℝ)^2 * xi k^(j:ℕ)) =
        ∑' k, (ν k).toReal * ((rate k:ℝ)^2 * xi k^(j:ℕ)) by simp_rw [mul_assoc]]
      rw [supported_sum e ν hs]
      apply Finset.sum_congr rfl
      intro i _
      unfold xi
      ring

private theorem indexedMass_injective {n : ℕ} (e : Fin n ↪ Depth)
    (ν ρ : PMF Depth) (hν : Supported e ν) (hρ : Supported e ρ)
    (s t : ActivePhase) (he : indexedMass e ν s = indexedMass e ρ t) :
    s = t ∧ ν = ρ := by
  have hnonzero (ω : PMF Depth) (hw : Supported e ω) :
      (fun i => (ω (e i)).toReal) ≠ (0 : Weights n) := by
    intro hz
    have hh := supported_sum e ω hw (fun _ => 1)
    simp only [mul_one, pmf_real_sum] at hh
    have hsum : (∑ i : Fin n, (ω (e i)).toReal) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact congrFun hz i
    linarith
  have hs : s = t := by
    cases s <;> cases t
    · rfl
    · exact False.elim (hnonzero ν hν (congrArg Prod.fst he))
    · exact False.elim (hnonzero ν hν (congrArg Prod.snd he))
    · rfl
  subst t
  have hcoords : (fun i => (ν (e i)).toReal) = (fun i => (ρ (e i)).toReal) := by
    cases s
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  refine ⟨rfl, ?_⟩
  ext k
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    have h := congrFun hcoords i
    have h1 := ENNReal.ofReal_toReal (ν.apply_ne_top (e i))
    have h2 := ENNReal.ofReal_toReal (ρ.apply_ne_top (e i))
    simpa only [h1, h2] using congrArg ENNReal.ofReal h
  · rw [hν k hk, hρ k hk]

/-- The finite observable length window separates actual supported posterior
mixtures, including when their phases are not known before readout. -/
theorem finite_mixture_window_recovers {n : ℕ} (e : Fin n ↪ Depth)
    (ν ρ : PMF Depth) (hv : Supported e ν) (hw : Supported e ρ)
    (s t : ActivePhase)
    (hodd : ∀ j : Fin n,
      (lengthMixture ν s {some (2*(j:ℕ)+1)}).toReal =
      (lengthMixture ρ t {some (2*(j:ℕ)+1)}).toReal)
    (heven : ∀ j : Fin n,
      (lengthMixture ν s {some (2*(j:ℕ)+2)}).toReal =
      (lengthMixture ρ t {some (2*(j:ℕ)+2)}).toReal) :
    s = t ∧ ν = ρ := by
  have hwindows : window (indexedRates e) (indexedMass e ν s) =
      window (indexedRates e) (indexedMass e ρ t) := by
    apply Prod.ext
    · funext j
      rw [← (actual_mixture_window e ν hv s j).1, ← (actual_mixture_window e ρ hw t j).1]
      exact hodd j
    · funext j
      rw [← (actual_mixture_window e ν hv s j).2, ← (actual_mixture_window e ρ hw t j).2]
      exact heven j
  have hr : Function.Injective (indexedRates e) := rate_injective.comp e.injective
  have hm := window_injective (indexedRates e) hr
    (fun i => (rate_bounds (e i)).1) (fun i => (rate_bounds (e i)).2) hwindows
  exact indexedMass_injective e ν ρ hv hw s t hm

private theorem posterior_supported {n : ℕ} (e : Fin n ↪ Depth)
    (μ : PMF Depth) (h : List Operation) (c : AcquiredNativeState)
    (hc : run h = some c) (hμ : Supported e μ) :
    Supported e (posterior μ h c hc) := by
  intro k hk
  simp [posterior_apply, hμ k hk]

open FourthSegmentLawRecovery in
theorem native_finite_window_recovers {n : ℕ} (e : Fin n ↪ Depth)
    (μ ρ : PMF Depth) (h g : List Operation) (c d : AcquiredNativeState)
    (hc : run h = some c) (hd : run g = some d) (s t : ActivePhase)
    (hs : c.source.finiteFields.control = .fourth (.active s))
    (ht : d.source.finiteFields.control = .fourth (.active t))
    (hν : Supported e μ)
    (hρ : Supported e ρ)
    (hodd : ∀ j : Fin n,
      (lengthLaw μ h c s {some (2*(j:ℕ)+1)}).toReal =
      (lengthLaw ρ g d t {some (2*(j:ℕ)+1)}).toReal)
    (heven : ∀ j : Fin n,
      (lengthLaw μ h c s {some (2*(j:ℕ)+2)}).toReal =
      (lengthLaw ρ g d t {some (2*(j:ℕ)+2)}).toReal) :
    s = t ∧ posterior μ h c hc = posterior ρ g d hd ∧
      transcriptLaw μ h c = transcriptLaw ρ g d := by
  rw [posterior_length_law μ h c hc, posterior_length_law ρ g d hd] at hodd heven
  obtain ⟨he, hp⟩ := finite_mixture_window_recovers e _ _
    (posterior_supported e μ h c hc hν) (posterior_supported e ρ g d hd hρ) s t hodd heven
  exact ⟨he, hp, (posterior_phase_determine_both μ ρ h g c d hc hd s t hs ht ⟨he, hp⟩).2⟩

open FourthSegmentLawRecovery in
theorem native_length_window_iff_residual {n : ℕ} (e : Fin n ↪ Depth)
    (μ ρ : PMF Depth) (h g : List Operation) (c d : AcquiredNativeState)
    (hc : run h = some c) (hd : run g = some d) (s t : ActivePhase)
    (hs : c.source.finiteFields.control = .fourth (.active s))
    (ht : d.source.finiteFields.control = .fourth (.active t))
    (hμ : Supported e μ) (hρ : Supported e ρ) :
    ((∀ j : Fin n,
        (lengthLaw μ h c s {some (2*(j:ℕ)+1)}).toReal =
        (lengthLaw ρ g d t {some (2*(j:ℕ)+1)}).toReal) ∧
     (∀ j : Fin n,
        (lengthLaw μ h c s {some (2*(j:ℕ)+2)}).toReal =
        (lengthLaw ρ g d t {some (2*(j:ℕ)+2)}).toReal)) ↔
    transcriptLaw μ h c = transcriptLaw ρ g d := by
  constructor
  · rintro ⟨ho, he⟩
    exact (native_finite_window_recovers e μ ρ h g c d hc hd s t hs ht hμ hρ ho he).2.2
  · intro he
    have hL := (complete_original_recovery μ ρ h g c d hc hd s t hs ht).2.1.mpr he
    constructor <;> intro j <;> rw [hL]

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow.actual_mixture_window
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow.finite_mixture_window_recovers
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow.native_finite_window_recovers
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow.native_length_window_iff_residual

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open NativeConditionalControl.DepthLaw NativeConditionalControl.Prefix
open FourthSegmentLawRecovery.Rates FourthSegmentLawRecovery.Length FourthSegmentLawRecovery.RealAtoms
open FourthSegmentLawRecovery.Infinite FourthSegmentLawRecovery.Residual
open D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography

private theorem weighted_rows_independent {n : ℕ} (r a z : Weights n)
    (hr : Function.Injective r) (ha : ∀ k, a k ≠ 0) (hz : ∀ j, z j ≠ 0) :
    LinearIndependent ℝ (fun j : Fin n => fun k : Fin n => a k * r k^(j:ℕ) / z j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let v : Weights n := fun j => g j / z j
  have hzero : (Matrix.vandermonde r).mulVec v = 0 := by
    funext k
    have hh := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
    have hfact : a k * (∑ j : Fin n, r k^(j:ℕ) * v j) = 0 := by
      rw [Finset.mul_sum]
      calc
        _ = ∑ j : Fin n, g j * (a k * r k^(j:ℕ) / z j) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [v, div_eq_mul_inv]
          ring
        _ = 0 := hh
    exact (mul_eq_zero.mp hfact).resolve_left (ha k)
  have hv := Matrix.eq_zero_of_mulVec_eq_zero (vandermonde_det_ne_zero_of_injective hr) hzero
  intro j
  exact (div_eq_zero_iff.mp (congrFun hv j)).resolve_right (hz j)

private theorem two_block_independent {n : ℕ} (u v : Fin n → Weights n)
    (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (Sum.elim (fun j => ((u j, 0) : Weights n × Weights n))
      (fun j => (0, v j))) := by
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  have hleft := congrArg Prod.fst hg
  have hright := congrArg Prod.snd hg
  have hp : (∑ j : Fin n, g (.inl j) • u j) = 0 := by
    simpa [Prod.fst_sum] using hleft
  have hq : (∑ j : Fin n, g (.inr j) • v j) = 0 := by
    simpa [Prod.snd_sum] using hright
  intro i
  cases i with
  | inl j => exact hu _ hp j
  | inr j => exact hv _ hq j

/-- Every specified seed and three-marker tuple has a genuine no-return
third-latched starting history in active p. -/
theorem third_latched_p_cut (rho b1 b2 b3 : Letter) :
    ∃ (h : List Operation) (S : ℕ) (C : Counts),
      run h = some (atPhase 3 (markerRegisters rho [b1,b2,b3]) S C .p) := by
  let nf : PrefixForm := ⟨[], .acquired rho
    (.segment 0 b1 (.segment 0 b2 (.segment 0 b3 (.active 0 .p))))⟩
  refine ⟨render nf, (reconstruct nf).source.payloadReturns, (reconstruct nf).counts, ?_⟩
  rw [run_render]
  rfl

def survivalHistory (h : List Operation) (j : ℕ) (s : ActivePhase) : List Operation :=
  h ++ reads (loopWord j ++ phaseWord s)

def survivalState (r : Registers) (S : ℕ) (C : Counts) (j : ℕ) (s : ActivePhase) :
    AcquiredNativeState :=
  atPhase 3 r (S+j) ⟨C.alpha+j,C.beta+j+(match s with | .p => 0 | .beta => 1)⟩ s

theorem survival_history_legal (h : List Operation) (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p)) (j : ℕ) (s : ActivePhase) :
    run (survivalHistory h j s) = some (survivalState r S C j s) := by
  unfold survivalHistory run
  rw [execute_append]
  change execute initial h = some (atPhase 3 r S C .p) at h0
  rw [h0]
  exact active_cut_execute r S C j s

private theorem continuation_likelihood (h : List Operation) (k : Depth) (j : ℕ) (s : ActivePhase) :
    likelihood (survivalHistory h j s) k =
      likelihood h k * (alphaMass (rate k) * betaMass (rate k))^j *
        (match s with | .p => 1 | .beta => betaMass (rate k)) := by
  have he : readLetters (survivalHistory h j s) = readLetters h ++ (loopWord j ++ phaseWord s) := by
    have hs : readLetters (reads (loopWord j ++ phaseWord s)) = loopWord j ++ phaseWord s := by
      simpa only [List.append_nil, readLetters] using erase_reads (loopWord j ++ phaseWord s) []
    unfold survivalHistory
    rw [erasure_eq,List.filterMap_append,← erasure_eq,← erasure_eq,hs]
  unfold likelihood
  rw [he, word_mass_append, word_mass_append, loop_mass]
  cases s <;> simp [phaseWord, wordMass, betaMass, mul_assoc]

private theorem likelihood_finite (h : List Operation) (k : Depth) : likelihood h k ≠ ∞ := by
  rw [likelihood, word_counts]
  simp [alphaMass,betaMass,ENNReal.mul_ne_top]

private theorem positive_base (μ : PMF Depth) (h : List Operation) (k : Depth)
    (hk : μ k ≠ 0) : 0 < (μ k).toReal * (likelihood h k).toReal := by
  apply mul_pos
  · exact ENNReal.toReal_pos hk (μ.apply_ne_top k)
  · exact ENNReal.toReal_pos (ne_of_gt (likelihood_pos h k)) (likelihood_finite h k)

private theorem survival_posterior_formula (μ : PMF Depth) (h : List Operation)
    (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p)) (j : ℕ) (s : ActivePhase) (k : Depth) :
    (posterior μ (survivalHistory h j s) (survivalState r S C j s)
          (survival_history_legal h r S C h0 j s) k).toReal =
      (μ k).toReal * (likelihood h k).toReal * xi k^j *
        (match s with | .p => 1 | .beta => 1-(rate k : ℝ)) /
        (normalizer μ (survivalHistory h j s)).toReal := by
  rw [posterior_apply, continuation_likelihood]
  cases s <;> simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_one, alpha_real,beta_real,xi,normalizer,div_eq_mul_inv] <;> ring

/-- The actual survival-family mass vectors of one installed positive finite
prior are linearly independent. They are genuine histories from a fixed
reachable active p cut, not freely preparable signed mixtures. -/
theorem actual_survival_family_independent {n : ℕ}
    (e : Fin n ↪ Depth) (μ : PMF Depth) (h : List Operation)
    (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p))
    (hpos : ∀ i, μ (e i) ≠ 0) :
    LinearIndependent ℝ
      (Sum.elim
        (fun j : Fin n => indexedMass e
          (posterior μ (survivalHistory h j .p) (survivalState r S C j .p)
            (survival_history_legal h r S C h0 j .p)) .p)
        (fun j : Fin n => indexedMass e
          (posterior μ (survivalHistory h j .beta) (survivalState r S C j .beta)
            (survival_history_legal h r S C h0 j .beta)) .beta)) := by
  let a : Weights n := fun i => (μ (e i)).toReal * (likelihood h (e i)).toReal
  let x : Weights n := fun i => xi (e i)
  let b : Weights n := fun i => a i * (1-(rate (e i):ℝ))
  let z (s : ActivePhase) : Weights n := fun j => (normalizer μ (survivalHistory h j s)).toReal
  have hx : Function.Injective x := by
    exact xi_injective.comp e.injective
  have ha : ∀ i, a i ≠ 0 := fun i => ne_of_gt (positive_base μ h (e i) (hpos i))
  have hb : ∀ i, b i ≠ 0 := by
    intro i
    exact mul_ne_zero (ha i) (ne_of_gt (sub_pos.mpr (ratio_interior (e i)).2))
  have hz (s : ActivePhase) : ∀ j, z s j ≠ 0 := by
    intro j
    have H := normalizer_bounds μ (survivalHistory h j s) (survivalState r S C j s)
      (survival_history_legal h r S C h0 j s)
    exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt H.1) (ne_top_of_le_ne_top ENNReal.one_ne_top H.2))
  let u : Fin n → Weights n := fun j i => a i * x i^(j:ℕ) / z .p j
  let v : Fin n → Weights n := fun j i => b i * x i^(j:ℕ) / z .beta j
  have hu : ∀ j : Fin n, indexedMass e
      (posterior μ (survivalHistory h j .p) (survivalState r S C j .p)
        (survival_history_legal h r S C h0 j .p)) .p = (u j,0) := by
    intro j
    apply Prod.ext
    · funext i
      change (posterior μ _ _ _ (e i)).toReal = _
      simpa [u,a,x,z] using survival_posterior_formula μ h r S C h0 j .p (e i)
    · rfl
  have hv : ∀ j : Fin n, indexedMass e
      (posterior μ (survivalHistory h j .beta) (survivalState r S C j .beta)
        (survival_history_legal h r S C h0 j .beta)) .beta = (0,v j) := by
    intro j
    apply Prod.ext
    · rfl
    · funext i
      change (posterior μ _ _ _ (e i)).toReal = _
      rw [survival_posterior_formula μ h r S C h0 j .beta (e i)]
      simp only [v,b,a,x,z,div_eq_mul_inv]
      ring
  have heq : (Sum.elim
        (fun j : Fin n => indexedMass e (posterior μ (survivalHistory h j .p)
          (survivalState r S C j .p) (survival_history_legal h r S C h0 j .p)) .p)
        (fun j : Fin n => indexedMass e (posterior μ (survivalHistory h j .beta)
          (survivalState r S C j .beta) (survival_history_legal h r S C h0 j .beta)) .beta)) =
      Sum.elim (fun j => (u j,0)) (fun j => (0,v j)) := by
    funext i
    cases i with
    | inl j => exact hu j
    | inr j => exact hv j
  rw [heq]
  exact two_block_independent u v (weighted_rows_independent x a (z .p) hx ha (hz .p))
    (weighted_rows_independent x b (z .beta) hx hb (hz .beta))

/-- Actual conditional length-probability vector of a history, not a
consumer-selected oracle. -/
def nativePairedReadout {n : ℕ} (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (s : ActivePhase) : Weights n × Weights n :=
  (fun j => (lengthLaw μ h c s {some (2*(j:ℕ)+1)}).toReal,
   fun j => (lengthLaw μ h c s {some (2*(j:ℕ)+2)}).toReal)

/-- The real coordinate lower bound holds on actual histories of a single
fixed prior. The features themselves need not be linear in the history:
only a single fixed linear decoder must recover all of the stated
conditional length probabilities. -/
theorem actual_native_linear_decoder_lower_bound {n k : ℕ}
    (e : Fin n ↪ Depth) (μ : PMF Depth) (h : List Operation)
    (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p))
    (hpos : ∀ i, μ (e i) ≠ 0) (hμ : Supported e μ)
    (features : Sum (Fin n) (Fin n) → Fin k → ℝ)
    (decode : (Fin k → ℝ) →ₗ[ℝ] (Weights n × Weights n))
    (hp : ∀ j : Fin n, decode (features (.inl j)) =
      nativePairedReadout μ (survivalHistory h j .p) (survivalState r S C j .p) .p)
    (hb : ∀ j : Fin n, decode (features (.inr j)) =
      nativePairedReadout μ (survivalHistory h j .beta) (survivalState r S C j .beta) .beta) :
    2*n ≤ k := by
  let v : Sum (Fin n) (Fin n) → Weights n × Weights n :=
    Sum.elim
      (fun j : Fin n => indexedMass e
        (posterior μ (survivalHistory h (j:ℕ) .p) (survivalState r S C (j:ℕ) .p)
          (survival_history_legal h r S C h0 (j:ℕ) .p)) .p)
      (fun j : Fin n => indexedMass e
        (posterior μ (survivalHistory h (j:ℕ) .beta) (survivalState r S C (j:ℕ) .beta)
          (survival_history_legal h r S C h0 (j:ℕ) .beta)) .beta)
  have hi : LinearIndependent ℝ v := actual_survival_family_independent e μ h r S C h0 hpos
  have hread (j : Fin n) (s : ActivePhase) :
      nativePairedReadout (n := n) μ (survivalHistory h (j:ℕ) s)
        (survivalState r S C (j:ℕ) s) s =
      window (indexedRates e) (indexedMass e
        (posterior μ (survivalHistory h (j:ℕ) s) (survivalState r S C (j:ℕ) s)
          (survival_history_legal h r S C h0 (j:ℕ) s)) s) := by
    let ν := posterior μ (survivalHistory h (j:ℕ) s) (survivalState r S C (j:ℕ) s)
      (survival_history_legal h r S C h0 (j:ℕ) s)
    have hν : Supported e ν := posterior_supported e μ _ _ _ hμ
    apply Prod.ext
    · funext a
      change (lengthLaw μ _ _ s {some (2*(a:ℕ)+1)}).toReal = _
      rw [posterior_length_law μ _ _ (survival_history_legal h r S C h0 (j:ℕ) s)]
      exact (actual_mixture_window e ν hν s a).1
    · funext a
      change (lengthLaw μ _ _ s {some (2*(a:ℕ)+2)}).toReal = _
      rw [posterior_length_law μ _ _ (survival_history_legal h r S C h0 (j:ℕ) s)]
      exact (actual_mixture_window e ν hν s a).2
  let E := windowLinearEquiv (indexedRates e) (rate_injective.comp e.injective)
      (fun i => (rate_bounds (e i)).1) (fun i => (rate_bounds (e i)).2)
  let L := E.symm.toLinearMap.comp decode
  have hL : L ∘ features = v := by
    funext i
    cases i with
    | inl j =>
      change E.symm (decode (features (.inl j))) = _
      rw [hp j, hread j .p]
      exact E.symm_apply_apply (v (.inl j))
    | inr j =>
      change E.symm (decode (features (.inr j))) = _
      rw [hb j, hread j .beta]
      exact E.symm_apply_apply (v (.inr j))
  have hind : LinearIndependent ℝ features := LinearIndependent.of_comp L (by rw [hL]; exact hi)
  have hc := hind.fintype_card_le_finrank
  simpa [Module.finrank_pi, Fintype.card_sum, two_mul] using hc

#print axioms third_latched_p_cut
#print axioms survival_history_legal
#print axioms actual_survival_family_independent
#print axioms actual_native_linear_decoder_lower_bound
end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
