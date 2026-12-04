/- GID: D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow
   generality: G
   mirror-B: D5/B/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TwoPhaseLengthWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first paired finite length window recovers signed activity masses and actual native finite-support residual laws. -/

import D5.S3.Analytic.GoldenTomography.FiniteVandermondeTomography
import D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FourthSegmentLawRecovery
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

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
  simp [posterior, PMF.normalize_apply, hμ k hk]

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
