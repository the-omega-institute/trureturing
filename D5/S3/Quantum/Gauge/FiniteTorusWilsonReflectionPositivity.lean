/- GID: D5/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity
   generality: G
   mirror-B: D5/B/S3/Quantum/Gauge/FiniteTorusWilsonReflectionPositivity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite Wilson reflection positivity on an open time interval and spatial torus. -/

import OmegaBuild.Commands
import OmegaMath.LatticeGauge.ReflectionPositivity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Finite Wilson reflection positivity

A real Gram expansion gives reflection positivity of the finite Wilson pairing after the
crossing links are fixed to one and the observables are averaged over the cut gauges.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators ComplexConjugate
noncomputable section

namespace D5.S3.Quantum.Gauge.FiniteTorusWilsonReflectionPositivity

section Abstract

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- The pairing for reflection exchanging two copies of the half configuration space. -/
def reflectionPairing (K : X → X → ℝ) (f g : X → ℂ) : ℂ :=
  ∑ x, ∑ y, (K x y : ℂ) * (star (f y) * g x)

/-- The unperturbed pairing is a single squared norm. -/
private theorem product_reflection_positivity (w : X → ℝ) (f : X → ℂ) :
    reflectionPairing (fun x y => w x * w y) f f =
      (↑(‖∑ x, (w x : ℂ) * f x‖ ^ 2) : ℂ) := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_sum, map_mul, Complex.conj_ofReal, reflectionPairing, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def]
  ring

/-- The real part of a Hermitian finite feature kernel. -/
def interaction (A : ι → X → ℂ) (c : ι → ℝ) (x y : X) : ℝ :=
  ∑ i, c i * (A i x * star (A i y)).re

/-- The real and imaginary feature coordinates scaled by the square root of their weight. -/
def realFeature (A : ι → X → ℂ) (c : ι → ℝ) (i : ι × Bool) (x : X) : ℝ :=
  Real.sqrt (c i.1) * if i.2 then (A i.1 x).re else (A i.1 x).im

omit [Fintype X] in
private theorem interaction_gram (A : ι → X → ℂ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (x y : X) :
    interaction A c x y = ∑ i : ι × Bool, realFeature A c i x * realFeature A c i y := by
  rw [interaction, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, realFeature, Bool.false_eq_true, ite_false, ite_true,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  calc
    _ = c i * ((A i x).im * (A i y).im + (A i x).re * (A i y).re) := by ring
    _ = _ := by
      conv_lhs => rw [← Real.sq_sqrt (hc i)]
      ring

omit [Fintype X] in
private theorem interaction_symm (A : ι → X → ℂ) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (x y : X) : interaction A c x y = interaction A c y x := by
  rw [interaction_gram A c hc x y, interaction_gram A c hc y x]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem pairing_gram {J : Type*} [Fintype J] (B : J → X → ℝ)
    (w : X → ℝ) (f : X → ℂ) :
    reflectionPairing (fun x y => w x * w y * ∑ j, B j x * B j y) f f =
      ∑ j, (↑(‖∑ x, ((w x * B j x : ℝ) : ℂ) * f x‖ ^ 2) : ℂ) := by
  let term (x y : X) (j : J) :=
    (((w x * B j x) * (w y * B j y) : ℝ) : ℂ) * (star (f y) * f x)
  calc
    _ = ∑ x, ∑ y, ∑ j, term x y j := by
      unfold reflectionPairing
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [term, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ∑ x, ∑ y, term x y j := by
      have h (x : X) : (∑ y, ∑ j, term x y j) = ∑ j, ∑ y, term x y j := Finset.sum_comm
      simp_rw [h]
      exact Finset.sum_comm
    _ = _ := by simp_rw [← product_reflection_positivity, reflectionPairing, term]

/-- The weighted diagonal pairing of each power is a sum of squares of feature moments. -/
theorem factorized_interaction_pow_eq_sum_sq (w : X → ℝ) (A : ι → X → ℂ) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (n : ℕ) (f : X → ℂ) :
    reflectionPairing (fun x y => w x * w y * interaction A c x y ^ n) f f =
      ∑ p : Fin n → ι × Bool,
        (↑(‖∑ x, ((w x * ∏ i, realFeature A c (p i) x : ℝ) : ℂ) * f x‖ ^ 2) : ℂ) := by
  have h x y : interaction A c x y ^ n =
      ∑ p : Fin n → ι × Bool, (∏ i, realFeature A c (p i) x) * (∏ i, realFeature A c (p i) y) := by
    rw [interaction_gram A c hc, Fintype.sum_pow]
    simp_rw [Finset.prod_mul_distrib]
  simp_rw [h, pairing_gram]

/-- The Wilson-type Boltzmann factor built from two copies of the half action. -/
def boltzmann (S : X → ℝ) (A : ι → X → ℂ) (c : ι → ℝ) (β : ℝ) (x y : X) : ℝ :=
  Real.exp (β * (S x + S y + interaction A c x y))

/-- The exponential of a nonnegatively coupled real feature interaction is reflection positive. -/
theorem exponential_boltzmann_reflection_positivity
    (w : X → ℝ) (S : X → ℝ) (A : ι → X → ℂ) (c : ι → ℝ) (β : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hβ : 0 ≤ β) (f : X → ℂ) :
    0 ≤ (reflectionPairing (fun x y => w x * w y * boltzmann S A c β x y) f f).re ∧
      (reflectionPairing (fun x y => w x * w y * boltzmann S A c β x y) f f).im = 0 := by
  classical
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  let B := ∑ i : ι × Bool, ∑ x : X, ‖realFeature A c i x‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (i : ι × Bool) (x : X) : ‖realFeature A c i x‖ ≤ B :=
    (Finset.single_le_sum (fun y _ => norm_nonneg (realFeature A c i y)) (Finset.mem_univ x)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun y _ => norm_nonneg
        (realFeature A c j y)) (Finset.mem_univ i))
  let u (x : X) := w x * Real.exp (β * S x)
  let v (x : X) : ℂ := (u x : ℂ) * f x
  obtain ⟨r, hr, heq⟩ := Omega.LatticeGauge.expGram_diagonal
    (MeasureTheory.Measure.count : MeasureTheory.Measure X)
    (realFeature A c) (fun _ _ _ => trivial) B hB hb v
    (MeasureTheory.Integrable.of_finite) β hβ
  rw [MeasureTheory.integral_prod _ MeasureTheory.Integrable.of_finite] at heq
  simp only [MeasureTheory.integral_count] at heq
  rw [Finset.sum_comm] at heq
  have h : reflectionPairing (fun x y => w x * w y * boltzmann S A c β x y) f f =
      (r : ℂ) := by
    rw [← heq]
    unfold reflectionPairing
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [boltzmann, ← interaction_gram A c hc y x, interaction_symm A c hc y x,
      mul_add, Real.exp_add, Complex.ofReal_mul, v, u, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [h, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hr, rfl⟩

/-- On two configurations the sign observable has exactly the indicated negative pairing. -/
private theorem negative_coupling_rp_counterexample (β : ℝ) (hβ : β < 0) :
    let f : Bool → ℂ := fun x => if x then 1 else -1
    let z := reflectionPairing (boltzmann (fun _ => 0) (fun _ : Unit => f) (fun _ => 1) β) f f
    z = (↑(4 * Real.sinh β) : ℂ) ∧ (4 * Real.sinh β : ℝ) < 0 := by
  dsimp
  constructor
  · simp [reflectionPairing, boltzmann, interaction, Real.sinh_eq]
    ring
  · rw [Real.sinh_eq]
    have h := Real.exp_lt_exp.mpr (show β < -β by linarith)
    linarith

/-- The nonnegative coupling range is exact for finite feature Boltzmann kernels. -/
theorem exponential_boltzmann_rp_iff (β : ℝ) :
    (∀ (Y J : Type) [Fintype Y] [Fintype J] (w S : Y → ℝ)
      (A : J → Y → ℂ) (c : J → ℝ), (∀ i, 0 ≤ c i) → ∀ f : Y → ℂ,
        0 ≤ (reflectionPairing (fun x y => w x * w y * boltzmann S A c β x y) f f).re ∧
          (reflectionPairing (fun x y => w x * w y * boltzmann S A c β x y) f f).im = 0) ↔
      0 ≤ β := by
  constructor
  · intro pos
    by_contra! hβ
    let f : Bool → ℂ := fun x => if x then 1 else -1
    have h := (pos Bool Unit (fun _ => 1) (fun _ => 0) (fun _ => f) (fun _ => 1)
      (fun _ => zero_le_one) f).1
    simp only [one_mul] at h
    obtain ⟨heq, hneg⟩ := negative_coupling_rp_counterexample β hβ
    change reflectionPairing (boltzmann (fun _ => 0) (fun _ : Unit => f) (fun _ => 1) β) f f =
      (↑(4 * Real.sinh β) : ℂ) at heq
    rw [heq, Complex.ofReal_re] at h
    exact (not_lt_of_ge h) hneg
  · intro hβ Y J _ _ w S A c hc f
    exact exponential_boltzmann_reflection_positivity w S A c β hc hβ f

private theorem reflectionPairing_cauchy_schwarz (K : X → X → ℝ)
    (hs : ∀ x y, K x y = K y x) (hp : ∀ f, 0 ≤ (reflectionPairing K f f).re)
    (f g : X → ℂ) :
    ‖reflectionPairing K f g‖ ^ 2 ≤ (reflectionPairing K f f).re * (reflectionPairing K g g).re := by
  let core : PreInnerProductSpace.Core ℂ (X → ℂ) :=
    { inner := reflectionPairing K
      conj_inner_symm := fun u v => by
        simp only [reflectionPairing, map_sum, map_mul, Complex.conj_ofReal,
          Complex.star_def, Complex.conj_conj]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [hs y x, mul_comm (v x)]
      re_inner_nonneg := hp
      add_left := fun u v z => by
        simp only [reflectionPairing, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
      smul_left := fun u v r => by
        simp only [reflectionPairing, Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring }
  let _ : PreInnerProductSpace.Core ℂ (X → ℂ) := core
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) f g
  rw [InnerProductSpace.Core.norm_inner_symm (𝕜 := ℂ) g f] at h
  rw [pow_two]
  exact h

end Abstract

section WilsonGauge

abbrev Space3 (L : ℕ) := Fin 3 → ZMod L
abbrev HalfTime (T : ℕ) := Fin T
abbrev HalfSite (T L : ℕ) := HalfTime T × Space3 L
abbrev Site (T L : ℕ) := Bool × HalfSite T L

/-- Reflection sends a site to the same coordinates in the opposite half. -/
def reflectSite {T L : ℕ} (s : Site T L) : Site T L :=
  (!s.1, s.2)

abbrev TimeStep (T : ℕ) := {t : Fin T // t.val + 1 < T}
abbrev HalfLink (T L : ℕ) :=
  (Fin T × Space3 L × Fin 3) ⊕ (TimeStep T × Space3 L)

abbrev CrossingLink (L : ℕ) := Space3 L
abbrev HalfConfig (T L : ℕ) (G : Type*) := HalfLink T L → G
abbrev CrossingConfig (L : ℕ) (G : Type*) := CrossingLink L → G
/-- Positive half, negative half, and links directed from negative to positive. -/
abbrev GaugeConfig (T L : ℕ) (G : Type*) :=
  HalfConfig T L G × HalfConfig T L G × CrossingConfig L G

def reflectGaugeConfig {T L : ℕ} {G : Type*} [Group G]
    (U : GaugeConfig T L G) : GaugeConfig T L G :=
  (U.2.1, U.1, U.2.2⁻¹)

abbrev HalfPlaquette (T L : ℕ) :=
  (Fin T × Space3 L × {d : Fin 3 × Fin 3 // d.1 < d.2}) ⊕
    (TimeStep T × Space3 L × Fin 3)
abbrev CrossingPlaquette (L : ℕ) := CrossingLink L × Fin 3
abbrev Plaquette (T L : ℕ) := (Bool × HalfPlaquette T L) ⊕ CrossingPlaquette L

variable {T L N : ℕ} {G : Type*} [Group G]

private def spatialStep (x : Space3 L) (μ : Fin 3) : Space3 L :=
  x + Pi.single μ 1

private def timeNext (t : TimeStep T) : Fin T := ⟨t.1.val + 1, t.2⟩

/-- Endpoints of an oriented link within one half. -/
def halfEndpoints : HalfLink T L → HalfSite T L × HalfSite T L
  | .inl (t, x, μ) => ((t, x), (t, spatialStep x μ))
  | .inr (t, x) => ((t.1, x), (timeNext t, x))

variable [NeZero T]

/-- A crossing link runs between the two boundary sites at the same spatial coordinate. -/
def crossingEndpoints (x : CrossingLink L) : Site T L × Site T L :=
  ((false, 0, x), (true, 0, x))

def halfGauge (k : HalfSite T L → G) (U : HalfConfig T L G) : HalfConfig T L G :=
  fun e => k (halfEndpoints e).1 * U e * (k (halfEndpoints e).2)⁻¹

def gaugeTransform (k : Site T L → G) (U : GaugeConfig T L G) : GaugeConfig T L G :=
  (halfGauge (fun s => k (true, s)) U.1, halfGauge (fun s => k (false, s)) U.2.1,
    fun e => k (crossingEndpoints e).1 * U.2.2 e * (k (crossingEndpoints e).2)⁻¹)

private def square (a b c d : G) : G := a * b * c⁻¹ * d⁻¹

def halfPlaquetteHolonomy (U : HalfConfig T L G) : HalfPlaquette T L → G
  | .inl (t, x, ⟨(μ, ν), _⟩) => square (U (.inl (t, x, μ)))
      (U (.inl (t, spatialStep x μ, ν))) (U (.inl (t, spatialStep x ν, μ)))
      (U (.inl (t, x, ν)))
  | .inr (t, x, μ) => square (U (.inr (t, x))) (U (.inl (timeNext t, x, μ)))
      (U (.inr (t, spatialStep x μ))) (U (.inl (t.1, x, μ)))

def crossingPlaquetteHolonomy (U : GaugeConfig T L G) (p : CrossingPlaquette L) : G :=
  square (U.2.2 p.1) (U.1 (.inl (0, p.1, p.2))) (U.2.2 (spatialStep p.1 p.2))
    (U.2.1 (.inl (0, p.1, p.2)))

def plaquetteHolonomy (U : GaugeConfig T L G) : Plaquette T L → G
  | .inl (true, p) => halfPlaquetteHolonomy U.1 p
  | .inl (false, p) => halfPlaquetteHolonomy U.2.1 p
  | .inr p => crossingPlaquetteHolonomy U p

private theorem square_gauge (a b c d v w x y : G) :
    square (v * a * w⁻¹) (w * b * x⁻¹) (y * c * x⁻¹) (v * d * y⁻¹) =
      v * square a b c d * v⁻¹ := by
  simp only [square, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

variable (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)

def holonomyTrace (u : G) : ℂ := Matrix.trace (ρ u).val

private theorem holonomyTrace_conj (v u : G) :
    holonomyTrace ρ (v * u * v⁻¹) = holonomyTrace ρ u := by
  rw [holonomyTrace, holonomyTrace, map_mul, Matrix.UnitaryGroup.mul_val,
    Matrix.trace_mul_comm, ← Matrix.UnitaryGroup.mul_val, ← map_mul]
  simp [← mul_assoc]

omit [NeZero T] in
private theorem half_trace_gauge (k : HalfSite T L → G) (U : HalfConfig T L G)
    (p : HalfPlaquette T L) :
    holonomyTrace ρ (halfPlaquetteHolonomy (halfGauge k U) p) =
      holonomyTrace ρ (halfPlaquetteHolonomy U p) := by
  rcases p with ⟨t, x, ⟨⟨μ, ν⟩, h⟩⟩ | ⟨t, x, μ⟩
  · have hstep : spatialStep (spatialStep x μ) ν = spatialStep (spatialStep x ν) μ := by
      simp only [spatialStep, add_right_comm]
    simp only [halfPlaquetteHolonomy, halfGauge, halfEndpoints, ← hstep, square_gauge,
      holonomyTrace_conj]
  · simp only [halfPlaquetteHolonomy, halfGauge, halfEndpoints, square_gauge, holonomyTrace_conj]

private theorem plaquette_trace_gauge_invariant (k : Site T L → G) (U : GaugeConfig T L G)
    (p : Plaquette T L) :
    holonomyTrace ρ (plaquetteHolonomy (gaugeTransform k U) p) =
      holonomyTrace ρ (plaquetteHolonomy U p) := by
  rcases p with ⟨b, p⟩ | ⟨x, μ⟩
  · cases b
    · exact half_trace_gauge ρ (fun s => k (false, s)) U.2.1 p
    · exact half_trace_gauge ρ (fun s => k (true, s)) U.1 p
  · simp only [plaquetteHolonomy, crossingPlaquetteHolonomy, gaugeTransform, halfGauge,
      halfEndpoints, crossingEndpoints, square_gauge, holonomyTrace_conj]

def halfWilsonAction [NeZero L] (U : HalfConfig T L G) : ℝ :=
  ∑ p : HalfPlaquette T L, (holonomyTrace ρ (halfPlaquetteHolonomy U p)).re

def wilsonAction [NeZero L] (U : GaugeConfig T L G) : ℝ :=
  halfWilsonAction ρ U.1 + halfWilsonAction ρ U.2.1 +
    ∑ p : CrossingPlaquette L, (holonomyTrace ρ (crossingPlaquetteHolonomy U p)).re

private theorem wilson_action_gauge_invariant [NeZero L] (k : Site T L → G) (U : GaugeConfig T L G) :
    wilsonAction ρ (gaugeTransform k U) = wilsonAction ρ U := by
  have hc (p : CrossingPlaquette L) :
      holonomyTrace ρ (crossingPlaquetteHolonomy (gaugeTransform k U) p) =
        holonomyTrace ρ (crossingPlaquetteHolonomy U p) :=
    plaquette_trace_gauge_invariant ρ k U (.inr p)
  simp only [wilsonAction, halfWilsonAction, hc]
  congr 1
  simp only [gaugeTransform, half_trace_gauge]

/-- The boundary field extended constantly in time on the positive half. -/
def temporalGauge (c : CrossingConfig L G) : Site T L → G
  | (true, _, x) => c x
  | (false, _, _) => 1

private def cutGaugeEquiv (c : CrossingConfig L G) : HalfConfig T L G ≃ HalfConfig T L G :=
  Equiv.piCongrRight fun e =>
    (Equiv.mulLeft (c (halfEndpoints e).1.2)).trans
      (Equiv.mulRight (c (halfEndpoints e).2.2)⁻¹)

/-- Gauge fixing acts by a permutation of half fields for each fixed crossing field. -/
def temporalGaugeFiber (c : CrossingConfig L G) :
    (HalfConfig T L G × HalfConfig T L G) ≃ (HalfConfig T L G × HalfConfig T L G) :=
  Equiv.prodCongr (cutGaugeEquiv c) (Equiv.refl _)

/-- The explicit time-constant half gauge fixes all crossing links. -/
private theorem temporalGauge_transform (c : CrossingConfig L G) (h : HalfConfig T L G × HalfConfig T L G) :
    gaugeTransform (temporalGauge c) (h.1, h.2, c) =
      ((temporalGaugeFiber c h).1, (temporalGaugeFiber c h).2, 1) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext e
    simp [gaugeTransform, halfGauge, temporalGauge, temporalGaugeFiber]
  · funext e
    simp [gaugeTransform, crossingEndpoints, temporalGauge]

variable [NeZero L] [Fintype G]

local instance : DecidableEq (HalfLink T L) := Classical.decEq _

/-- Full counting sum, with the crossing configuration as the outer index. -/
def wilsonSum {M : Type*} [AddCommMonoid M] (F : GaugeConfig T L G → M) : M :=
  ∑ c : CrossingConfig L G, ∑ h : HalfConfig T L G × HalfConfig T L G, F (h.1, h.2, c)

/-- Counting in temporal gauge requires invariance under the fixing gauge of each field. -/
theorem temporal_gauge_fixing {M : Type*} [AddCommMonoid M] (F : GaugeConfig T L G → M)
    (hF : ∀ U, F (gaugeTransform (temporalGauge U.2.2) U) = F U) :
    wilsonSum F = Fintype.card G ^ (L ^ 3) •
      ∑ h : HalfConfig T L G × HalfConfig T L G, F (h.1, h.2, 1) := by
  have hfiber (c : CrossingConfig L G) :
      (∑ h : HalfConfig T L G × HalfConfig T L G, F (h.1, h.2, c)) =
        ∑ h : HalfConfig T L G × HalfConfig T L G, F (h.1, h.2, 1) := by
    calc
      _ = ∑ h : HalfConfig T L G × HalfConfig T L G,
          F ((temporalGaugeFiber c h).1, (temporalGaugeFiber c h).2, 1) := by
        apply Finset.sum_congr rfl
        intro h _
        rw [← temporalGauge_transform]
        exact (hF (h.1, h.2, c)).symm
      _ = _ := (temporalGaugeFiber c).sum_comp (fun h => F (h.1, h.2, 1))
  simp only [wilsonSum, hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

def boundaryEntry (p : CrossingPlaquette L × Fin N × Fin N)
    (U : HalfConfig T L G) : ℂ :=
  ρ (U (.inl (0, p.1.1, p.1.2))) p.2.1 p.2.2

omit [NeZero L] [Fintype G] in
private theorem crossing_plaquette_factorization (x y : HalfConfig T L G) (p : CrossingPlaquette L) :
    (holonomyTrace ρ (crossingPlaquetteHolonomy (x, y, 1) p)).re =
      ∑ i : Fin N, ∑ j : Fin N,
        (boundaryEntry ρ (p, i, j) x * star (boundaryEntry ρ (p, i, j) y)).re := by
  simp only [crossingPlaquetteHolonomy, Pi.one_apply, square, one_mul, inv_one, mul_one,
    holonomyTrace, map_mul, map_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val,
    Matrix.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  rfl

/-- Invariance under every site gauge on the chosen half. -/
def HalfGaugeInvariant (f : HalfConfig T L G → ℂ) : Prop :=
  ∀ k U, f (halfGauge k U) = f U

def wilsonWeight (β : ℝ) (U : GaugeConfig T L G) : ℝ :=
  Real.exp (β * wilsonAction ρ U)

def wilsonPartition (β : ℝ) : ℝ :=
  wilsonSum (wilsonWeight (T := T) (L := L) ρ β)

private theorem wilsonPartition_pos (β : ℝ) : 0 < wilsonPartition (T := T) (L := L) ρ β := by
  unfold wilsonPartition wilsonSum
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro c _
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro h _
  exact Real.exp_pos _

/-- Full counting Wilson pairing divided by the partition function. -/
def wilsonPairing (β : ℝ) (f g : HalfConfig T L G → ℂ) : ℂ :=
  (wilsonSum fun U : GaugeConfig T L G =>
    (wilsonWeight ρ β U : ℂ) * (star (f (reflectGaugeConfig U).1) * g U.1)) /
      (wilsonPartition (T := T) (L := L) ρ β : ℂ)

private def wilsonScale (β : ℝ) : ℝ :=
  ((Fintype.card G : ℕ) ^ (L ^ 3) : ℕ) / wilsonPartition (T := T) (L := L) ρ β

private theorem wilsonScale_nonneg (β : ℝ) : 0 ≤ wilsonScale (T := T) (L := L) ρ β :=
  div_nonneg (Nat.cast_nonneg _) (wilsonPartition_pos (T := T) (L := L) ρ β).le

/-- Uniform average of a half observable over time-constant gauges at the cut. -/
private def cutGaugeAverage (f : HalfConfig T L G → ℂ) (x : HalfConfig T L G) : ℂ :=
  (Fintype.card (CrossingConfig L G) : ℂ)⁻¹ *
    ∑ a : CrossingConfig L G, f ((cutGaugeEquiv a).symm x)

omit [Fintype G] in
private theorem wilsonWeight_cut (β : ℝ) (a b : CrossingConfig L G) (x y : HalfConfig T L G) :
    wilsonWeight ρ β (cutGaugeEquiv a x, cutGaugeEquiv b y, 1) =
      wilsonWeight ρ β (x, y, b⁻¹ * a) := by
  let k : Site T L → G := fun s => if s.1 then a s.2.2 else b s.2.2
  have hk : gaugeTransform k (x, y, b⁻¹ * a) = (cutGaugeEquiv a x, cutGaugeEquiv b y, 1) := by
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_))
    · simp [gaugeTransform, halfGauge, k, cutGaugeEquiv]
    · simp [gaugeTransform, halfGauge, k, cutGaugeEquiv]
    · simp [gaugeTransform, crossingEndpoints, k]
  rw [← hk, wilsonWeight, wilson_action_gauge_invariant]
  rfl

/-- The normalized torus pairing is the fixed-cut pairing of the two uniformly averaged observables. -/
private theorem wilsonPairing_fixed (β : ℝ) (f g : HalfConfig T L G → ℂ) :
    wilsonPairing ρ β f g = (wilsonScale (T := T) (L := L) ρ β : ℂ) *
      ∑ x : HalfConfig T L G, ∑ y : HalfConfig T L G,
        (wilsonWeight ρ β (x, y, 1) : ℂ) * (star (cutGaugeAverage f y) * cutGaugeAverage g x) := by
  classical
  let C : ℂ := Fintype.card (CrossingConfig L G)
  have hC : C ≠ 0 := by
    change (Fintype.card (CrossingConfig L G) : ℂ) ≠ 0
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (CrossingConfig L G) ≠ 0)
  let term (c : CrossingConfig L G) (x y : HalfConfig T L G) : ℂ :=
    (wilsonWeight ρ β (x, y, c) : ℂ) * (star (f y) * g x)
  let fixedTerm (x y : HalfConfig T L G) (b a : CrossingConfig L G) : ℂ :=
    (wilsonWeight ρ β (x, y, 1) : ℂ) *
      (star (f ((cutGaugeEquiv b).symm y)) * g ((cutGaugeEquiv a).symm x))
  have hreindex (a b : CrossingConfig L G) :
      (∑ x, ∑ y, fixedTerm x y b a) = ∑ x, ∑ y, term (b⁻¹ * a) x y := by
    rw [← (cutGaugeEquiv a).sum_comp (fun x => ∑ y, fixedTerm x y b a)]
    apply Finset.sum_congr rfl
    intro x _
    rw [← (cutGaugeEquiv b).sum_comp (fun y => fixedTerm (cutGaugeEquiv a x) y b a)]
    exact Finset.sum_congr rfl fun y _ => by
      simp only [fixedTerm, Equiv.symm_apply_apply, wilsonWeight_cut, term]
  let numerator := wilsonSum fun U : GaugeConfig T L G => term U.2.2 U.1 U.2.1
  have hrelative (b : CrossingConfig L G) :
      (∑ a, ∑ x, ∑ y, term (b⁻¹ * a) x y) = numerator := by
    simp only [numerator, wilsonSum, Fintype.sum_prod_type]
    exact Equiv.sum_comp (Equiv.mulLeft b⁻¹) (fun c => ∑ x, ∑ y, term c x y)
  have havg :
      (∑ x : HalfConfig T L G, ∑ y : HalfConfig T L G,
        (wilsonWeight ρ β (x, y, 1) : ℂ) *
          (star (cutGaugeAverage f y) * cutGaugeAverage g x)) = C⁻¹ * numerator := by
    calc
      _ = C⁻¹ * C⁻¹ * ∑ x, ∑ y, ∑ a, ∑ b, fixedTerm x y b a := by
        simp only [cutGaugeAverage, C, Complex.star_def, map_mul, map_inv₀, map_natCast, map_sum,
          fixedTerm, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = C⁻¹ * C⁻¹ * ∑ a, ∑ b, ∑ x, ∑ y, fixedTerm x y b a := by
        let F (xy : HalfConfig T L G × HalfConfig T L G)
            (ab : CrossingConfig L G × CrossingConfig L G) := fixedTerm xy.1 xy.2 ab.2 ab.1
        have h : (∑ xy, ∑ ab, F xy ab) = ∑ ab, ∑ xy, F xy ab := Finset.sum_comm
        simpa only [Fintype.sum_prod_type, F] using congrArg (fun z => C⁻¹ * C⁻¹ * z) h
      _ = C⁻¹ * C⁻¹ * (C * numerator) := by
        rw [show (∑ a, ∑ b, ∑ x, ∑ y, fixedTerm x y b a) =
          ∑ b, ∑ a, ∑ x, ∑ y, fixedTerm x y b a from Finset.sum_comm]
        simp only [hreindex, hrelative, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
      _ = C⁻¹ * numerator := by rw [mul_assoc, ← mul_assoc C⁻¹ C, inv_mul_cancel₀ hC, one_mul]
  have hcard : C = (Fintype.card G ^ (L ^ 3) : ℕ) := by
    simp only [C, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  change numerator / (wilsonPartition ρ β : ℂ) = _
  rw [havg, wilsonScale, Complex.ofReal_div, Complex.ofReal_natCast, ← hcard]
  calc
    _ = (C * C⁻¹) * (numerator / (wilsonPartition ρ β : ℂ)) := by
      rw [mul_inv_cancel₀ hC, one_mul]
    _ = _ := by simp only [div_eq_mul_inv]; ring

omit [Fintype G] in
private theorem wilsonWeight_fixed (β : ℝ) (x y : HalfConfig T L G) :
    wilsonWeight ρ β (x, y, 1) =
      boltzmann (halfWilsonAction ρ) (boundaryEntry ρ) (fun _ => 1) β x y := by
  simp only [wilsonWeight, wilsonAction, boltzmann, interaction, Fintype.sum_prod_type,
    one_mul, crossing_plaquette_factorization]

private theorem wilsonPairing_eq_reflectionPairing (β : ℝ) (f g : HalfConfig T L G → ℂ) :
    wilsonPairing ρ β f g = reflectionPairing (fun x y =>
      Real.sqrt (wilsonScale (T := T) (L := L) ρ β) *
      Real.sqrt (wilsonScale (T := T) (L := L) ρ β) *
      boltzmann (halfWilsonAction ρ) (boundaryEntry ρ) (fun _ => 1) β x y)
        (cutGaugeAverage f) (cutGaugeAverage g) := by
  rw [wilsonPairing_fixed]
  simp only [reflectionPairing, Real.mul_self_sqrt (wilsonScale_nonneg ρ β),
    Finset.mul_sum, wilsonWeight_fixed, Complex.ofReal_mul, mul_assoc]

/-- Finite-volume link reflection positivity for every half observable on the spatial torus. -/
theorem lattice_ym_4d_reflection_positivity (β : ℝ) (hβ : 0 ≤ β)
    (f : HalfConfig T L G → ℂ) :
    0 ≤ (wilsonPairing ρ β f f).re ∧ (wilsonPairing ρ β f f).im = 0 := by
  rw [wilsonPairing_eq_reflectionPairing]
  exact exponential_boltzmann_reflection_positivity
    (fun _ => Real.sqrt (wilsonScale (T := T) (L := L) ρ β))
    (halfWilsonAction ρ) (boundaryEntry ρ) (fun _ => 1) β
    (fun _ => zero_le_one) hβ (cutGaugeAverage f)

/-- Cauchy–Schwarz for the normalized Wilson pairing of arbitrary half observables. -/
theorem lattice_ym_4d_cauchy_schwarz (β : ℝ) (hβ : 0 ≤ β)
    (f g : HalfConfig T L G → ℂ) :
    ‖wilsonPairing ρ β f g‖ ^ 2 ≤
      (wilsonPairing ρ β f f).re * (wilsonPairing ρ β g g).re := by
  simp only [wilsonPairing_eq_reflectionPairing]
  apply reflectionPairing_cauchy_schwarz
  · intro x y
    have hv := interaction_symm (boundaryEntry ρ) (fun _ => 1) (fun _ => zero_le_one) y x
    simp only [boltzmann, hv, add_comm (halfWilsonAction ρ x) (halfWilsonAction ρ y)]
  · intro u
    exact (exponential_boltzmann_reflection_positivity
      (fun _ => Real.sqrt (wilsonScale (T := T) (L := L) ρ β))
      (halfWilsonAction ρ) (boundaryEntry ρ) (fun _ => 1) β
      (fun _ => zero_le_one) hβ u).1

end WilsonGauge

end D5.S3.Quantum.Gauge.FiniteTorusWilsonReflectionPositivity
