/- GID: D5/S3/Quantum/Analysis/NullConeGravity/WeightedTransportVariation
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/WeightedTransportVariation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: First variation of weighted transported tests under bounded L1 deformations. -/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Omega original.

A uniformly small transport and density perturbation induces the expected
first variation of its testing integral. The displacements and density
increments need only converge in L1; the test's Taylor remainder is uniform.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped Topology

universe u v

namespace D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation

/-- Pointwise inputs to a weighted transported test. -/
structure TransportPoint where
  scale : ℝ
  coordinate : ℝ
  displacement : ℝ
  mass : ℝ
  massChange : ℝ

/-- The actual shifted test multiplied by its perturbed density. -/
def weightedTest (φ : ℝ → ℝ) (p : TransportPoint) : ℝ :=
  φ (p.coordinate + p.scale * p.displacement) * (p.mass + p.scale * p.massChange)

private theorem point_error (φ φ' : ℝ → ℝ) (t z m a₀ d₀ a d M F L A D e : ℝ)
    (ht : t ≠ 0)
    (hM : 0 ≤ M) (_hF : 0 ≤ F) (hL : 0 ≤ L) (_hA : 0 ≤ A) (hD : 0 ≤ D)
    (hm : |m| ≤ M) (hf : |φ z| ≤ F) (hl : |φ' z| ≤ L)
    (ha : |a₀| ≤ A) (hd : |d₀| ≤ D)
    (he : |φ (z+t*a₀) - φ z - t*(φ' z*a₀)| ≤ |t| *e) :
    |(weightedTest φ ⟨t,z,a₀,m,d₀⟩ - φ z*m)/t -
      (m*φ' z*a + φ z*d)| ≤
      M*e + M*L* |a₀-a| + F* |d₀-d| + D*(|t| *(L*A+e)) := by
  let f := φ z
  let g := φ (z+t*a₀)
  let h := φ' z
  have ht' : 0 < |t| := abs_pos.mpr ht
  have hq : |(g-f-t*(h*a₀))/t| ≤ e := by
    rw [abs_div, div_le_iff₀ ht']
    simpa [mul_comm, f, g, h] using he
  have he0 : 0 ≤ e := (abs_nonneg _).trans hq
  have hdiff : |g-f| ≤ |t| *(L*A+e) := by
    calc
      |g-f| = |(g-f-t*(h*a₀)) + t*(h*a₀)| := by congr 1; ring
      _ ≤ |g-f-t*(h*a₀)| + |t*(h*a₀)| := abs_add_le _ _
      _ ≤ |t| *e + |t| *(L*A) := by
        rw [abs_mul, abs_mul]
        gcongr
      _ = |t| *(L*A+e) := by ring
  have hk : (weightedTest φ ⟨t,z,a₀,m,d₀⟩-f*m)/t-(m*h*a+f*d) =
      m*((g-f-t*(h*a₀))/t) + (m*h)*(a₀-a) + f*(d₀-d)+(g-f)*d₀ := by
    unfold weightedTest f g h
    dsimp only
    field_simp [ht]
    ring
  change |(weightedTest φ ⟨t,z,a₀,m,d₀⟩-f*m)/t-(m*h*a+f*d)| ≤ _
  rw [hk]
  calc
    _ ≤ |m*((g-f-t*(h*a₀))/t)| + |(m*h)*(a₀-a)| + |f*(d₀-d)| + |(g-f)*d₀| := by
      grw [abs_add_le, abs_add_le, abs_add_le]
    _ ≤ _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, mul_comm |g-f| |d₀|]
      gcongr

/-- Quantitative first variation, and its limit, for a finite weighted integral. -/
theorem weighted_transport_first_variation (φ : ℝ → ℝ) :
    let observe := weightedTest φ
    ∀ {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]
      (μ : Measure Ω) [IsFiniteMeasure μ] (l : Filter ι)
      (φ' : ℝ → ℝ) (z m a d : Ω → ℝ)
      (a₀ d₀ : ι → Ω → ℝ) (τ e : ι → ℝ) (M F L A D : ℝ),
      Measurable φ → Measurable φ' → Measurable z → Measurable m →
      Integrable a μ → Integrable d μ →
      (∀ i, Measurable (a₀ i)) → (∀ i, Measurable (d₀ i)) →
      (0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ L ∧ 0 ≤ A ∧ 0 ≤ D) →
      (∀ᵐ x ∂μ, |m x| ≤ M ∧ |φ (z x)| ≤ F ∧ |φ' (z x)| ≤ L) →
      (∀ i, ∀ᵐ x ∂μ, |a₀ i x| ≤ A ∧ |d₀ i x| ≤ D) →
      (∀ i, τ i ≠ 0) →
      (∀ i, 0 ≤ e i) →
      (∀ i, ∀ᵐ x ∂μ, |φ (z x + τ i * a₀ i x) - φ (z x) -
        τ i * (φ' (z x) * a₀ i x)| ≤ |τ i| * e i) →
      Tendsto τ l (𝓝 0) → Tendsto e l (𝓝 0) →
      Tendsto (fun i => ∫ x, |a₀ i x - a x| ∂μ) l (𝓝 0) →
      Tendsto (fun i => ∫ x, |d₀ i x - d x| ∂μ) l (𝓝 0) →
      let Q := fun i => ((∫ x, observe ⟨τ i,z x,a₀ i x,m x,d₀ i x⟩ ∂μ) -
        ∫ x, φ (z x) * m x ∂μ) / τ i
      let Q' := ∫ x, m x * φ' (z x) * a x + φ (z x) * d x ∂μ
      (∀ i, |Q i - Q'| ≤
        (μ Set.univ).toReal * (M * e i + D * (|τ i| * (L * A + e i))) +
          M * L * (∫ x, |a₀ i x - a x| ∂μ) +
          F * (∫ x, |d₀ i x - d x| ∂μ)) ∧
      Tendsto Q l (𝓝 Q') := by
  dsimp only
  intro Ω ι _ μ _ l φ' z m a d a₀ d₀ τ e M F L A D hφ hφ' hz hm ha hd
    ha₀ hd₀ ⟨hM,hF,hL,hA,hD⟩ hb hc ht he hr hτ hE haLim hdLim
  let f := φ ∘ z
  let h := φ' ∘ z
  let g := fun i x => φ (z x + τ i * a₀ i x)
  have hf : Measurable f := hφ.comp hz
  have hh : Measurable h := hφ'.comp hz
  have hg : ∀ i, Measurable (g i) := fun i =>
    hφ.comp (hz.add (measurable_const.mul (ha₀ i)))
  have hiBase : Integrable (fun x => f x*m x) μ := by
    apply Integrable.of_bound (hf.mul hm).aestronglyMeasurable (F*M)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    change |f x*m x| ≤ _
    rw [abs_mul]
    exact mul_le_mul hx.2.1 hx.1 (abs_nonneg _) hF
  have hiLimit : Integrable (fun x => m x*h x*a x+f x*d x) μ := by
    apply Integrable.add
    · apply ha.bdd_mul (hm.mul hh).aestronglyMeasurable (c := M*L)
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs]
      change |m x*h x| ≤ _
      rw [abs_mul]
      exact mul_le_mul hx.1 hx.2.2 (abs_nonneg _) hM
    · apply hd.bdd_mul hf.aestronglyMeasurable (c := F)
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs]
      change |φ (z x)| ≤ F
      exact hx.2.1
  have hiA : ∀ i, Integrable (fun x => |a₀ i x-a x|) μ := by
    intro i
    apply Integrable.abs
    exact (Integrable.of_bound (ha₀ i).aestronglyMeasurable A
      (by filter_upwards [hc i] with x hx; simpa [Real.norm_eq_abs] using hx.1)).sub ha
  have hiD : ∀ i, Integrable (fun x => |d₀ i x-d x|) μ := by
    intro i
    apply Integrable.abs
    exact (Integrable.of_bound (hd₀ i).aestronglyMeasurable D
      (by filter_upwards [hc i] with x hx; simpa [Real.norm_eq_abs] using hx.2)).sub hd
  let Q := fun i => ((∫ x, weightedTest φ ⟨τ i,z x,a₀ i x,m x,d₀ i x⟩ ∂μ) -
    ∫ x, φ (z x)*m x ∂μ) / τ i
  let Q' := ∫ x, m x*φ' (z x)*a x + φ (z x)*d x ∂μ
  let bound := fun i => (μ Set.univ).toReal *
    (M*e i+D*(|τ i| *(L*A+e i))) +
      M*L*(∫ x, |a₀ i x-a x| ∂μ) + F*(∫ x, |d₀ i x-d x| ∂μ)
  change (∀ i, |Q i - Q'| ≤ bound i) ∧ Tendsto Q l (𝓝 Q')
  have hBound : ∀ i, |Q i-Q'| ≤ bound i := by
    intro i
    let w := fun x => weightedTest φ ⟨τ i,z x,a₀ i x,m x,d₀ i x⟩
    have mw : Measurable w := (hg i).mul (hm.add (measurable_const.mul (hd₀ i)))
    have hiW : Integrable w μ := by
      apply Integrable.of_bound mw.aestronglyMeasurable
        ((F+|τ i| *(L*A+e i))*(M+|τ i| *D))
      filter_upwards [hb,hc i,hr i] with x hb₁ hc₁ hr₁
      change |g i x*(m x+τ i*d₀ i x)| ≤ _
      have hgg : |g i x| ≤ F+|τ i| *(L*A+e i) := by
        calc
          |g i x| = |(g i x - f x - τ i*(h x*a₀ i x)) + (f x+τ i*(h x*a₀ i x))| := by
            congr 1; ring
          _ ≤ |g i x-f x-τ i*(h x*a₀ i x)| + |f x+τ i*(h x*a₀ i x)| := abs_add_le _ _
          _ ≤ |τ i| *e i + (F+|τ i| *(L*A)) := by
            apply add_le_add hr₁
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul,abs_mul]
            gcongr
            · exact hb₁.2.1
            · exact hb₁.2.2
            · exact hc₁.1
          _ = _ := by ring
      rw [abs_mul]
      have hmass : |m x + τ i*d₀ i x| ≤ M+|τ i| * D := by
        calc
          _ ≤ |m x| + |τ i*d₀ i x| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul]
            exact add_le_add hb₁.1 (mul_le_mul_of_nonneg_left hc₁.2 (abs_nonneg _))
      exact mul_le_mul hgg hmass (abs_nonneg _) (hgg.trans' (abs_nonneg _))
    let diff := fun x => (w x-f x*m x)/τ i-(m x*h x*a x+f x*d x)
    have hiDiff : Integrable diff μ := ((hiW.sub hiBase).div_const _).sub hiLimit
    have hDiff : Q i-Q' = ∫ x, diff x ∂μ := by
      change ((∫ x, w x ∂μ) - ∫ x, f x*m x ∂μ) / τ i -
        (∫ x, m x*h x*a x+f x*d x ∂μ) = ∫ x, diff x ∂μ
      rw [← integral_sub hiW hiBase, ← integral_div]
      exact (integral_sub (f := fun x => (w x-f x*m x)/τ i)
        (g := fun x => m x*h x*a x+f x*d x) ((hiW.sub hiBase).div_const _) hiLimit).symm
    let major := fun x => (M*e i+D*(|τ i| *(L*A+e i))) +
      (M*L)* |a₀ i x-a x| + F* |d₀ i x-d x|
    have hiMajor : Integrable major μ :=
      ((integrable_const _).add ((hiA i).const_mul _)).add ((hiD i).const_mul _)
    rw [hDiff]
    refine (norm_integral_le_integral_norm diff).trans ?_
    change (∫ x, |diff x| ∂μ) ≤ _
    have hpoint : ∀ᵐ x ∂μ, |diff x| ≤ major x := by
      filter_upwards [hb,hc i,hr i] with x hx hx' hx''
      have hp := point_error φ φ' (τ i) (z x) (m x) (a₀ i x) (d₀ i x)
        (a x) (d x) M F L A D (e i) (ht i) hM hF hL hA hD
        hx.1 hx.2.1 hx.2.2 hx'.1 hx'.2 hx''
      change |diff x| ≤ _
      have hpeq : M*e i+M*L* |a₀ i x-a x|+F* |d₀ i x-d x|+
        D*(|τ i| * (L*A+e i)) = major x := by unfold major; ring
      rw [hpeq] at hp
      exact hp
    refine (integral_mono_ae hiDiff.abs hiMajor hpoint).trans_eq ?_
    let c := M*e i+D*(|τ i| * (L*A+e i))
    change (∫ x, c+(M*L)* |a₀ i x-a x|+F* |d₀ i x-d x| ∂μ) = bound i
    rw [integral_add (f := fun x => c+(M*L)* |a₀ i x-a x|)
          (g := fun x => F* |d₀ i x-d x|) ((integrable_const c).add ((hiA i).const_mul _)) ((hiD i).const_mul _),
        integral_add (f := fun _ : Ω => c) (g := fun x => (M*L)* |a₀ i x-a x|)
          (integrable_const c) ((hiA i).const_mul _),
        integral_const, integral_const_mul, integral_const_mul]
    simp [bound,c,measureReal_def, smul_eq_mul, mul_comm]
  refine ⟨hBound, ?_⟩
  have hAbsτ : Tendsto (fun i => |τ i|) l (𝓝 0) := by simpa using hτ.abs
  have hBoundLim : Tendsto bound l (𝓝 0) := by
    dsimp [bound]
    simpa using (((tendsto_const_nhds.mul ((tendsto_const_nhds.mul hE).add (tendsto_const_nhds.mul (hAbsτ.mul (tendsto_const_nhds.add hE))))).add
      (tendsto_const_nhds.mul haLim)).add (tendsto_const_nhds.mul hdLim))
  have hZero : Tendsto (fun i => |Q i-Q'|) l (𝓝 0) :=
    tendsto_const_nhds.squeeze hBoundLim (fun _ => abs_nonneg _) hBound
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hZero)

end D5.S3.Quantum.Analysis.NullConeGravity.WeightedTransportVariation
