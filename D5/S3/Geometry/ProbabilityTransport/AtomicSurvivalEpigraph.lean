/- GID: D5/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/AtomicSurvivalEpigraph
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: An exact finite epigraph and matching certificates for atomic survival correction. -/

import D5.S3.Geometry.ProbabilityTransport.GlobalSurvivalQuantization
import D5.S3.Analytic.Convexity.FiniteStrongDuality

/-! # A finite linear program for the uniform error of an atomic correction -/

namespace CostTransport.AtomicSurvivalEpigraph

open Finset
open scoped BigOperators

open CostTransport.GlobalSurvivalQuantization (kernel)

private theorem knotBlend {a b θ w : ℝ} (hab : a ≤ b)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hw : 0 < w) (hgap : w ≤ a ∨ b ≤ w) :
    kernel ((1 - θ) * a + θ * b) w = (1 - θ) * kernel a w + θ * kernel b w := by
  have hleft : a ≤ (1 - θ) * a + θ * b := by nlinarith [mul_nonneg hθ (sub_nonneg.mpr hab)]
  have hright : (1 - θ) * a + θ * b ≤ b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (sub_nonneg.mpr hab)]
  rcases hgap with h | h
  · have clip (t : ℝ) (ht : w ≤ t) : kernel t w = 0 := by
      apply max_eq_right
      exact sub_nonpos.mpr ((le_div_iff₀ hw).mpr (by simpa using ht))
    rw [clip _ (h.trans hleft), clip _ h, clip _ (h.trans hab)]
    ring
  · have linear (t : ℝ) (ht : t ≤ w) : kernel t w = 1 - t / w :=
      max_eq_left (sub_nonneg.mpr ((div_le_one hw).mpr ht))
    rw [linear _ (hright.trans h), linear _ (hab.trans h), linear _ h]
    ring

private theorem finite_grid_error {ι : Type*} [Fintype ι] (knots : Finset ℝ)
    (zero_knot : (0 : ℝ) ∈ knots) (w coefficients : ι → ℝ)
    (positive : ∀ i, 0 < w i) (support_knots : ∀ i, w i ∈ knots) (R : ℝ → ℝ)
    (affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (e : ℝ) :
    (∀ t, 0 ≤ t → |R t + ∑ i, coefficients i * kernel t (w i)| ≤ e) ↔
    ∀ t ∈ knots, 0 ≤ t → |R t + ∑ i, coefficients i * kernel t (w i)| ≤ e := by
  classical
  refine ⟨fun h t _ h0 => h t h0, ?_⟩
  intro h t ht
  by_cases hmem : t ∈ knots
  · exact h t hmem ht
  let low := knots.filter (· ≤ t)
  have low_ne : low.Nonempty := ⟨0, mem_filter.mpr ⟨zero_knot, ht⟩⟩
  let a := low.max' low_ne
  have amem := mem_filter.mp (max'_mem low low_ne)
  have ha0 : 0 ≤ a := le_max' low _ (mem_filter.mpr ⟨zero_knot, ht⟩)
  let high := knots.filter (t ≤ ·)
  by_cases high_ne : high.Nonempty
  · let b := high.min' high_ne
    have bmem := mem_filter.mp (min'_mem high high_ne)
    have ha : a < t := lt_of_le_of_ne amem.2 (fun eq => hmem (eq ▸ amem.1))
    have hab := ha.trans_le bmem.2
    have gap (x : ℝ) (hx : x ∈ knots) : x ≤ a ∨ b ≤ x := by
      by_cases hxt : x ≤ t
      · exact Or.inl (le_max' low _ (mem_filter.mpr ⟨hx, hxt⟩))
      · exact Or.inr (min'_le high _ (mem_filter.mpr ⟨hx, le_of_not_ge hxt⟩))
    let θ := (t - a) / (b - a)
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hab.le)
    have hθ' : θ ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right bmem.2 a)
    have ht_eq : (1-θ)*a+θ*b=t := by
      calc
        _ = a + θ * (b-a) := by ring
        _ = a + (t-a) := by rw [show θ = (t-a)/(b-a) from rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
        _ = t := by ring
    let F := fun t => R t + ∑ i, coefficients i * kernel t (w i)
    have hF : F t = (1-θ)*F a + θ*F b := by
      dsimp [F]
      rw [← ht_eq, affineOnGap a amem.1 b bmem.1 hab.le gap θ hθ hθ']
      have sumBlend : (∑ i, coefficients i * kernel ((1-θ)*a+θ*b) (w i)) =
          (1-θ) * (∑ i, coefficients i * kernel a (w i)) + θ * (∑ i, coefficients i * kernel b (w i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [knotBlend hab.le hθ hθ' (positive i) (gap _ (support_knots i))]
        ring
      rw [sumBlend]
      ring
    change |F t| ≤ e
    rw [hF]
    calc
      _ ≤ |(1-θ)*F a| + |θ*F b| := abs_add_le ..
      _ = (1-θ)*|F a| + θ*|F b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ'), abs_of_nonneg hθ]
      _ ≤ (1-θ)*e + θ*e := add_le_add
        (mul_le_mul_of_nonneg_left (h a amem.1 ha0) (sub_nonneg.mpr hθ'))
        (mul_le_mul_of_nonneg_left (h b bmem.1 (ht.trans bmem.2)) hθ)
      _ = e := by ring
  · have all_le (x : ℝ) (hx : x ∈ knots) : x ≤ a := by
      have hxt : x ≤ t := le_of_not_ge (fun hle => high_ne ⟨x, mem_filter.mpr ⟨hx, hle⟩⟩)
      exact le_max' low _ (mem_filter.mpr ⟨hx, hxt⟩)
    have zero (s w : ℝ) (hw : 0 < w) (hs : w ≤ s) : kernel s w = 0 := by
      apply max_eq_right
      exact sub_nonpos.mpr ((le_div_iff₀ hw).mpr (by simpa using hs))
    have hz_t (i : ι) : kernel t (w i) = 0 := zero _ _ (positive i) ((all_le _ (support_knots i)).trans amem.2)
    have hz_a (i : ι) : kernel a (w i) = 0 := zero _ _ (positive i) (all_le _ (support_knots i))
    simpa [hz_t, hz_a, constantTail a amem.1 all_le t amem.2] using h a amem.1 ha0

open MeasureTheory CostTransport.GlobalSurvivalQuantization CostTransport.ReciprocalMomentCorrection
open scoped NNReal ENNReal

/-- A finite atomic measure given by its sites and nonnegative masses. -/
noncomputable def atomicMeasure {ι : Type*} (w : ι → ℝ) (m : ι → ℝ≥0) : Measure ℝ :=
  Measure.sum fun i => (m i : ℝ≥0∞) • Measure.dirac (w i)

private theorem atomicIntegral {ι : Type*} [Fintype ι] (w : ι → ℝ) (m : ι → ℝ≥0)
    (f : ℝ → ℝ) : ∫ x, f x ∂atomicMeasure w m = ∑ i, (m i : ℝ) * f (w i) := by
  rw [atomicMeasure, integral_sum_dirac (fun i => ENNReal.coe_ne_top), tsum_fintype]
  simp only [ENNReal.coe_toReal, smul_eq_mul]

private theorem atomicAE {ι : Type*} [Fintype ι] (w : ι → ℝ) (m : ι → ℝ≥0)
    (hm : ∀ i, m i ≠ 0) (P : ℝ → Prop) : (∀ᵐ x ∂atomicMeasure w m, P x) ↔ ∀ i, P (w i) := by
  rw [atomicMeasure, Measure.ae_sum_iff]
  simp [hm, ae_dirac_eq]

private noncomputable def profileAtSites {ι : Type*} [Fintype ι] (w v : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, if x = w i then v i else 0

private theorem measurable_profileAtSites {ι : Type*} [Fintype ι] (w v : ι → ℝ) : Measurable (profileAtSites w v) := by
  unfold profileAtSites
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.piecewise (measurableSet_singleton _) measurable_const

private theorem profileAtSites_apply {ι : Type*} [Fintype ι] {w v : ι → ℝ}
    (hw : Function.Injective w) (i : ι) : profileAtSites w v (w i) = v i := by
  classical
  simp [profileAtSites, hw.eq_iff]

private theorem atomicEpigraph {ι : Type*} [Fintype ι] (knots : Finset ℝ)
    (zero_knot : (0 : ℝ) ∈ knots) (w : ι → ℝ) (m : ι → ℝ≥0)
    (distinct : Function.Injective w) (hm : ∀ i, m i ≠ 0)
    (positive : ∀ i, 0 < w i) (support_knots : ∀ i, w i ∈ knots) (R : ℝ → ℝ)
    (affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (Δ : ℝ≥0) (d pos neg e : ℝ) :
    (∃ h ∈ feasible (atomicMeasure w m) Δ d pos neg,
      ∀ t ≥ 0, |R t + correction (atomicMeasure w m) h t| ≤ e) ↔
    ∃ p n : ι → ℝ≥0, (∀ i, (p i : ℝ) + n i ≤ (Δ : ℝ) * m i) ∧
      (∑ i, ((p i : ℝ) - n i)) = d ∧ (∑ i, (p i : ℝ)) ≤ pos ∧
      (∑ i, (n i : ℝ)) ≤ neg ∧
      ∀ t ∈ knots, 0 ≤ t → |R t + ∑ i, ((p i : ℝ) - n i) * kernel t (w i)| ≤ e := by
  have mpos (i : ι) : 0 < (m i : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr (hm i)
  constructor
  · rintro ⟨h, ⟨_, hc, hd, hp, hn⟩, herr⟩
    let p (i : ι) : ℝ≥0 := ⟨(m i : ℝ) * max (h (w i)) 0, mul_nonneg (mpos i).le (le_max_right ..)⟩
    let n (i : ι) : ℝ≥0 := ⟨(m i : ℝ) * max (-h (w i)) 0, mul_nonneg (mpos i).le (le_max_right ..)⟩
    have hdif (i : ι) : (p i : ℝ) - n i = (m i : ℝ) * h (w i) := by
      change (m i : ℝ) * max (h (w i)) 0 - (m i : ℝ) * max (-h (w i)) 0 = _
      by_cases hx : 0 ≤ h (w i)
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), mul_zero, sub_zero]
      · have hx' := (le_of_not_ge hx)
        rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), mul_zero]
        ring
    have hsum (i : ι) : (p i : ℝ) + n i = (m i : ℝ) * |h (w i)| := by
      change (m i : ℝ) * max (h (w i)) 0 + (m i : ℝ) * max (-h (w i)) 0 = _
      by_cases hx : 0 ≤ h (w i)
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx, mul_zero, add_zero]
      · have hx' := (le_of_not_ge hx)
        rw [max_eq_right hx', max_eq_left (neg_nonneg.mpr hx'), abs_of_nonpos hx', mul_zero, zero_add]
    refine ⟨p,n,?_,?_,?_,?_,?_⟩
    · intro i
      rw [hsum, mul_comm (Δ : ℝ)]
      exact mul_le_mul_of_nonneg_left ((atomicAE w m hm _).mp hc i) (mpos i).le
    · simpa only [hdif, ← atomicIntegral] using hd
    · rw [atomicIntegral] at hp
      exact hp
    · rw [atomicIntegral] at hn
      exact hn
    · intro t _ ht
      simpa only [correction, atomicIntegral, hdif, mul_assoc, kernel] using herr t ht
  · rintro ⟨p,n,hc,hd,hp,hn,herr⟩
    let value (i : ι) : ℝ := ((p i : ℝ) - n i) / m i
    let h := profileAtSites w value
    have hv (i : ι) : h (w i) = value i := profileAtSites_apply distinct i
    have hmval (i : ι) : (m i : ℝ) * h (w i) = (p i : ℝ) - n i := by
      rw [hv, mul_comm]
      exact div_mul_cancel₀ _ (mpos i).ne'
    have hb (i : ι) : |h (w i)| ≤ Δ := by
      rw [hv, show |value i| = |(p i : ℝ) - n i| / m i by simp [value, abs_div, abs_of_nonneg (mpos i).le]]
      apply (div_le_iff₀ (mpos i)).mpr
      exact (abs_sub _ _).trans (by simpa only [NNReal.abs_eq] using hc i)
    have hpos (i : ι) : (m i : ℝ) * max (h (w i)) 0 ≤ p i := by
      rw [mul_max_of_nonneg _ _ (mpos i).le, hmval, mul_zero]
      exact max_le (sub_le_self _ (n i).coe_nonneg) (p i).coe_nonneg
    have hneg (i : ι) : (m i : ℝ) * max (-h (w i)) 0 ≤ n i := by
      rw [mul_max_of_nonneg _ _ (mpos i).le, mul_neg, hmval, mul_zero, neg_sub]
      exact max_le (sub_le_self _ (p i).coe_nonneg) (n i).coe_nonneg
    refine ⟨h, ⟨(measurable_profileAtSites w value).aemeasurable, (atomicAE w m hm _).mpr hb, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [atomicIntegral, hmval] using hd
    · exact (atomicIntegral w m _).le.trans ((Finset.sum_le_sum fun i _ => hpos i).trans hp)
    · exact (atomicIntegral w m _).le.trans ((Finset.sum_le_sum fun i _ => hneg i).trans hn)
    · have all := (finite_grid_error knots zero_knot w (fun i => (p i : ℝ) - n i)
          positive support_knots R affineOnGap constantTail e).mpr herr
      intro t ht
      have hcorr : correction (atomicMeasure w m) h t = ∑ i, ((p i : ℝ) - n i) * kernel t (w i) := by
        rw [correction, atomicIntegral]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hmval, mul_assoc]
        rfl
      rw [hcorr]
      exact all t ht

private theorem sup_le_iff_pointwise {ι : Type*} [Fintype ι] (knots : Finset ℝ)
    (zero_knot : (0 : ℝ) ∈ knots) (w : ι → ℝ) (m : ι → ℝ≥0)
    (positive : ∀ i, 0 < w i) (support_knots : ∀ i, w i ∈ knots) (R h : ℝ → ℝ)
    (affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (e : ℝ) :
    sSup ((fun t => |R t + correction (atomicMeasure w m) h t|) '' Set.Ici 0) ≤ e ↔
    ∀ t ≥ 0, |R t + correction (atomicMeasure w m) h t| ≤ e := by
  let F := fun t => |R t + correction (atomicMeasure w m) h t|
  have hf (t : ℝ) : F t = |R t + ∑ i, ((m i : ℝ) * h (w i)) * kernel t (w i)| := by
    simp only [F, correction, atomicIntegral, kernel, mul_assoc]
  have hn : (F '' Set.Ici 0).Nonempty := ⟨F 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hm : BddAbove (F '' Set.Ici 0) := by
    obtain ⟨B,hB⟩ := (knots.finite_toSet.image F).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [hf]
    apply (finite_grid_error knots zero_knot w (fun i => (m i : ℝ) * h (w i))
      positive support_knots R affineOnGap constantTail B).mpr _ t ht
    intro s hs _
    rw [← hf]
    exact hB ⟨s, hs, rfl⟩
  exact ⟨fun he t ht => (le_csSup hm ⟨t, ht, rfl⟩).trans he,
    fun he => csSup_le hn (by rintro _ ⟨t,ht,rfl⟩; exact he t ht)⟩

/-- The attainable uniform error bounds are exactly the feasible epigraph levels on the grid. -/
theorem atomic_sup_epigraph {ι : Type*} [Fintype ι] (knots : Finset ℝ)
    (zero_knot : (0 : ℝ) ∈ knots) (w : ι → ℝ) (m : ι → ℝ≥0)
    (distinct : Function.Injective w) (hm : ∀ i, m i ≠ 0)
    (positive : ∀ i, 0 < w i) (support_knots : ∀ i, w i ∈ knots) (R : ℝ → ℝ)
    (affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (Δ : ℝ≥0) (d pos neg e : ℝ) :
    (∃ h ∈ feasible (atomicMeasure w m) Δ d pos neg,
      sSup ((fun t => |R t + correction (atomicMeasure w m) h t|) '' Set.Ici 0) ≤ e) ↔
    ∃ p n : ι → ℝ≥0, (∀ i, (p i : ℝ) + n i ≤ (Δ : ℝ) * m i) ∧
      (∑ i, ((p i : ℝ) - n i)) = d ∧ (∑ i, (p i : ℝ)) ≤ pos ∧
      (∑ i, (n i : ℝ)) ≤ neg ∧
      ∀ t ∈ knots, 0 ≤ t → |R t + ∑ i, ((p i : ℝ) - n i) * kernel t (w i)| ≤ e := by
  have equivalence := atomicEpigraph knots zero_knot w m distinct hm positive support_knots R
    affineOnGap constantTail Δ d pos neg e
  constructor
  · rintro ⟨h, hfeasible, herror⟩
    exact equivalence.mp ⟨h, hfeasible,
      (sup_le_iff_pointwise knots zero_knot w m positive support_knots R h affineOnGap constantTail e).mp herror⟩
  · intro h
    obtain ⟨f, hfeasible, herror⟩ := equivalence.mpr h
    exact ⟨f, hfeasible,
      (sup_le_iff_pointwise knots zero_knot w m positive support_knots R f affineOnGap constantTail e).mpr herror⟩


open D5.S3.Analytic.Convexity.ExtendedFarkas D5.S3.Analytic.Convexity.FiniteStrongDuality
open scoped Matrix BigOperators NNReal

noncomputable section

private def embed {I J : Type*} (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) : ValidELP I J ℝ where
  toExtendedLP := ⟨fun i j => toE (A i j), toE ∘ b, toE ∘ c⟩
  hAi := by rintro ⟨i, ⟨j, hj⟩, _⟩; exact WithBot.coe_ne_bot hj
  hAj := by rintro ⟨j, ⟨i, hi⟩, _⟩; exact WithBot.coe_ne_bot hi
  hbA := by rintro ⟨i, ⟨j, hj⟩, _⟩; exact WithBot.coe_ne_bot hj
  hcA := by rintro ⟨j, ⟨i, hi⟩, _⟩; exact WithTop.coe_ne_top (WithBot.coe_inj.mp hi)
  hAb := by rintro ⟨i, ⟨j, hj⟩, _⟩; exact WithTop.coe_ne_top (WithBot.coe_inj.mp hj)
  hAc := by rintro ⟨j, ⟨i, hi⟩, _⟩; exact WithBot.coe_ne_bot hi

private theorem embed_eq_dual {I J : Type*} (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) :
    (embed A b c).dualize = embed (-Aᵀ) c b := rfl

private theorem dot_embed {J : Type*} [Fintype J] (c : J → ℝ) (x : J → NNeg ℝ) :
    (toE ∘ c) ᵥ⬝ x = toE (∑ j, (x j).val * c j) := by
  exact (map_sum (RatAddHom (F := ℝ)) (fun j => (x j).val * c j) Finset.univ).symm

private theorem embed_solution {I J : Type*} [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (x : J → NNeg ℝ) :
    (embed A b c).IsSolution x ↔ ∀ i, (∑ j, (x j).val * A i j) ≤ b i := by
  change (∀ i, (toE ∘ A i) ᵥ⬝ x ≤ toE (b i)) ↔ _
  have order {v u : ℝ} : toE v ≤ toE u ↔ v ≤ u := WithBot.coe_le_coe.trans WithTop.coe_le_coe
  simp only [dot_embed, order]

private theorem embed_reaches {I J : Type*} [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (e : ℝ) :
    (embed A b c).Reaches (toE e) ↔
      ∃ x : J → NNeg ℝ, (∀ i, (∑ j, (x j).val * A i j) ≤ b i) ∧
        (∑ j, (x j).val * c j) = e := by
  have inj : Function.Injective (toE (F := ℝ)) := fun _ _ h => WithTop.coe_inj.mp (WithBot.coe_inj.mp h)
  change (∃ x, (embed A b c).IsSolution x ∧ (toE ∘ c) ᵥ⬝ x = toE e) ↔ _
  simp only [embed_solution, dot_embed, inj.eq_iff]

private theorem embed_feasible {I J : Type*} [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (x : J → NNeg ℝ)
    (h : ∀ i, (∑ j, (x j).val * A i j) ≤ b i) : (embed A b c).IsFeasible :=
  ⟨_, (embed_reaches A b c _).mpr ⟨x, h, rfl⟩, fun he => WithTop.coe_ne_top (WithBot.coe_inj.mp he)⟩

private theorem paired_certificates {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (nonnegative : ∀ j, 0 ≤ c j)
    (hp : ∃ x : J → NNeg ℝ, ∀ i, (∑ j, (x j).val * A i j) ≤ b i) :
    ∃ e, (embed A b c).Reaches (toE e) ∧ (embed A b c).dualize.Reaches (toE (-e)) := by
  classical
  obtain ⟨x, hx⟩ := hp
  have hP := embed_feasible A b c x hx
  have hQ : (embed A b c).dualize.IsFeasible := by
    rw [embed_eq_dual]
    apply embed_feasible (-Aᵀ) c b (fun _ => ⟨0, le_rfl⟩)
    intro j
    simpa using nonnegative j
  obtain ⟨r, hr, hdual⟩ := (embed A b c).strong_duality_of_both_feasible hP hQ
  exact ⟨-r, hr, by simpa using hdual⟩

private theorem weak_real {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (x : J → NNeg ℝ) (y : I → NNeg ℝ)
    (hp : ∀ i, (∑ j, (x j).val * A i j) ≤ b i)
    (hd : ∀ j, (∑ i, (y i).val * (-Aᵀ) j i) ≤ c j) :
    -(∑ i, (y i).val * b i) ≤ ∑ j, (x j).val * c j := by
  calc
    _ = ∑ i, (y i).val * (-b i) := by simp [mul_neg, Finset.sum_neg_distrib]
    _ ≤ ∑ i, (y i).val * (-(∑ j, (x j).val * A i j)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (neg_le_neg (hp i)) (y i).property
    _ = ∑ j, (x j).val * (∑ i, (y i).val * (-Aᵀ) j i) := by
      simp only [← Finset.sum_neg_distrib, Finset.mul_sum, Matrix.neg_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd j) (x j).property

/-- Inequality rows for the finite atomic correction program. -/
inductive Row (ι τ : Type*)
  | cap (i : ι)
  | signedUpper | signedLower | positive | negative
  | errorUpper (t : τ) | errorLower (t : τ)
  deriving DecidableEq, Fintype

/-- The error level followed by the positive and negative split-mass coordinates. -/
abbrev Variable (ι : Type*) := Option (ι ⊕ ι)

/-- Coefficients of the finite correction program with kernel values `k`. -/
def coefficients {ι τ : Type*} [DecidableEq ι] (k : τ → ι → ℝ) :
    Matrix (Row ι τ) (Variable ι) ℝ := fun row slot =>
  match row, slot with
  | .cap i, some (.inl j) | .cap i, some (.inr j) => if i = j then 1 else 0
  | .signedUpper, some (.inl _) | .signedLower, some (.inr _) | .positive, some (.inl _) |
      .negative, some (.inr _) => 1
  | .signedUpper, some (.inr _) | .signedLower, some (.inl _) => -1
  | .errorUpper t, some (.inl i) | .errorLower t, some (.inr i) => k t i
  | .errorUpper t, some (.inr i) | .errorLower t, some (.inl i) => -k t i
  | .errorUpper _, none | .errorLower _, none => -1
  | _, _ => 0

/-- Upper bounds for the cap, mass, budget, and residual rows. -/
def limits {ι τ : Type*} (cap : ι → ℝ) (d pos neg : ℝ) (R : τ → ℝ) : Row ι τ → ℝ
  | .cap i => cap i
  | .signedUpper => d
  | .signedLower => -d
  | .positive => pos
  | .negative => neg
  | .errorUpper t => -R t
  | .errorLower t => R t

/-- The objective selects the error level. -/
def levelCost {ι : Type*} : Variable ι → ℝ
  | none => 1
  | some _ => 0

private def vector {ι : Type*} (e : NNeg ℝ) (p n : ι → NNeg ℝ) : Variable ι → NNeg ℝ
  | none => e
  | some (.inl i) => p i
  | some (.inr i) => n i

private theorem objective {ι : Type*} [Fintype ι] (x : Variable ι → NNeg ℝ) :
    (∑ j, (x j).val * levelCost j) = (x none).val := by
  simp [Fintype.sum_option, levelCost]

private theorem row_dot {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (k : τ → ι → ℝ) (x : Variable ι → NNeg ℝ) (row : Row ι τ) :
    (∑ j, (x j).val * coefficients k row j) =
      match row with
      | .cap i => (x (some (.inl i))).val + (x (some (.inr i))).val
      | .signedUpper => ∑ i, ((x (some (.inl i))).val - (x (some (.inr i))).val)
      | .signedLower => -(∑ i, ((x (some (.inl i))).val - (x (some (.inr i))).val))
      | .positive => ∑ i, (x (some (.inl i))).val
      | .negative => ∑ i, (x (some (.inr i))).val
      | .errorUpper t => (∑ i, ((x (some (.inl i))).val - (x (some (.inr i))).val) * k t i) - (x none).val
      | .errorLower t => -(∑ i, ((x (some (.inl i))).val - (x (some (.inr i))).val) * k t i) - (x none).val := by
  cases row <;> simp [Fintype.sum_option, Fintype.sum_sum_type, coefficients, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, sub_mul, mul_ite, eq_comm] <;> ring

private theorem rows_iff {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    (k : τ → ι → ℝ) (cap : ι → ℝ) (d pos neg : ℝ) (R : τ → ℝ)
    (x : Variable ι → NNeg ℝ) :
    (∀ row, (∑ j, (x j).val * coefficients k row j) ≤ limits cap d pos neg R row) ↔
    (∀ i, (x (some (.inl i))).val + (x (some (.inr i))).val ≤ cap i) ∧
    (∑ i, ((x (some (.inl i))).val - (x (some (.inr i))).val)) = d ∧
    (∑ i, (x (some (.inl i))).val) ≤ pos ∧ (∑ i, (x (some (.inr i))).val) ≤ neg ∧
    ∀ t, |R t + ∑ i, ((x (some (.inl i))).val - (x (some (.inr i))).val) * k t i| ≤ (x none).val := by
  constructor
  · intro h
    simp only [row_dot, limits] at h
    refine ⟨fun i => h (.cap i), le_antisymm (h .signedUpper) (neg_le_neg_iff.mp (h .signedLower)),
      h .positive, h .negative, ?_⟩
    intro t
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith [h (.errorLower t)]
    · linarith [h (.errorUpper t)]
  · rintro ⟨hc,he,hp,hn,ht⟩
    intro row
    rw [row_dot]
    cases row with
    | cap i => exact hc i
    | signedUpper => exact he.le
    | signedLower => exact (congrArg Neg.neg he).le
    | positive => exact hp
    | negative => exact hn
    | errorUpper t => dsimp [limits]; linarith [(abs_le.mp (ht t)).2]
    | errorLower t => dsimp [limits]; linarith [(abs_le.mp (ht t)).1]

private theorem real_certificates {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq ι]
    (k : τ → ι → ℝ) (cap : ι → ℝ) (d pos neg : ℝ) (R : τ → ℝ)
    (primal_feasible : ∃ v : Variable ι → NNeg ℝ,
      ∀ row, (∑ j, (v j).val * coefficients k row j) ≤ limits cap d pos neg R row) :
    ∃ x : Variable ι → NNeg ℝ, ∃ y : Row ι τ → NNeg ℝ,
      (∀ row, (∑ j, (x j).val * coefficients k row j) ≤ limits cap d pos neg R row) ∧
      (∀ j, (∑ row, (y row).val * (-(coefficients k)ᵀ) j row) ≤ levelCost j) ∧
      (x none).val = -(∑ row, (y row).val * limits cap d pos neg R row) := by
  obtain ⟨e, hp, hd⟩ := paired_certificates (coefficients k) (limits cap d pos neg R) levelCost
    (by intro j; cases j <;> simp [levelCost]) primal_feasible
  rw [embed_eq_dual] at hd
  obtain ⟨x, hx, hr⟩ := (embed_reaches (coefficients k) (limits cap d pos neg R) levelCost e).mp hp
  obtain ⟨y, hy, hrd⟩ := (embed_reaches (-(coefficients k)ᵀ) levelCost (limits cap d pos neg R) (-e)).mp hd
  rw [objective] at hr
  exact ⟨x, y, hx, hy, by linarith⟩

/-- Knots at which the epigraph inequalities are imposed. -/
abbrev NonnegativeKnot (knots : Finset ℝ) := {t : knots // 0 ≤ (t : ℝ)}

/-- A feasible atomic correction attains its best global error with a matching finite dual certificate. -/
theorem atomic_lp_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (knots : Finset ℝ) (zero_knot : (0 : ℝ) ∈ knots) (w : ι → ℝ) (m : ι → ℝ≥0)
    (distinct : Function.Injective w) (hm : ∀ i, m i ≠ 0)
    (positive : ∀ i, 0 < w i) (support_knots : ∀ i, w i ∈ knots) (R : ℝ → ℝ)
    (affineOnGap : ∀ a ∈ knots, ∀ b ∈ knots, a ≤ b →
      (∀ x ∈ knots, x ≤ a ∨ b ≤ x) → ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      R ((1-θ)*a+θ*b) = (1-θ)*R a + θ*R b)
    (constantTail : ∀ b ∈ knots, (∀ x ∈ knots, x ≤ b) → ∀ t ≥ b, R t = R b)
    (Δ : ℝ≥0) (d pos neg : ℝ) (hf : (feasible (atomicMeasure w m) Δ d pos neg).Nonempty) :
    let k := fun (t : NonnegativeKnot knots) i => kernel t.1 (w i)
    let cap := fun i => (Δ : ℝ) * m i
    let b := limits cap d pos neg (fun (t : NonnegativeKnot knots) => R t.1)
    let E := fun h => sSup ((fun t => |R t + correction (atomicMeasure w m) h t|) '' Set.Ici 0)
    ∃ h ∈ feasible (atomicMeasure w m) Δ d pos neg, ∃ y : Row ι (NonnegativeKnot knots) → NNeg ℝ,
      (∀ j, (∑ row, (y row).val * (-(coefficients k)ᵀ) j row) ≤ levelCost j) ∧
      E h = -(∑ row, (y row).val * b row) ∧
      (∀ f ∈ feasible (atomicMeasure w m) Δ d pos neg, E h ≤ E f) ∧
      ∀ y' : Row ι (NonnegativeKnot knots) → NNeg ℝ,
        (∀ j, (∑ row, (y' row).val * (-(coefficients k)ᵀ) j row) ≤ levelCost j) →
        -(∑ row, (y' row).val * b row) ≤ E h := by
  classical
  dsimp only
  let k := fun (t : NonnegativeKnot knots) i => kernel t.1 (w i)
  let cap := fun i => (Δ : ℝ) * m i
  let r := fun (t : NonnegativeKnot knots) => R t.1
  let b := limits cap d pos neg r
  let E := fun h => sSup ((fun t => |R t + correction (atomicMeasure w m) h t|) '' Set.Ici 0)
  have profile_vector (f : ℝ → ℝ) (hfeas : f ∈ feasible (atomicMeasure w m) Δ d pos neg) :
      ∃ x : Variable ι → NNeg ℝ, (∀ row, (∑ j, (x j).val * coefficients k row j) ≤ b row) ∧
        (x none).val = E f := by
    obtain ⟨p,n,hc,hmass,hp,hn,he⟩ := (atomic_sup_epigraph knots zero_knot w m distinct hm positive
      support_knots R affineOnGap constantTail Δ d pos neg (E f)).mp ⟨f,hfeas,le_rfl⟩
    have e0 : 0 ≤ E f := (abs_nonneg _).trans (he 0 zero_knot le_rfl)
    refine ⟨vector ⟨E f,e0⟩ p n, (rows_iff k cap d pos neg r _).mpr ?_, rfl⟩
    refine ⟨hc, hmass, hp, hn, fun t => ?_⟩
    exact he t.1 t.1.2 t.2
  obtain ⟨f,hf⟩ := hf
  obtain ⟨x,hx,_⟩ := profile_vector f hf
  obtain ⟨x₀,y,hp,hy,he⟩ := real_certificates k cap d pos neg r ⟨x,hx⟩
  have bound (f : ℝ → ℝ) (hfeas : f ∈ feasible (atomicMeasure w m) Δ d pos neg) :
      (x₀ none).val ≤ E f := by
    obtain ⟨v,hv,hev⟩ := profile_vector f hfeas
    rw [he, ← hev, ← objective v]
    exact weak_real (coefficients k) b levelCost v y hv hy
  obtain ⟨hc,hmass,hpos,hneg,hk⟩ := (rows_iff k cap d pos neg r _).mp hp
  let p : ι → ℝ≥0 := fun i => x₀ (some (.inl i))
  let n : ι → ℝ≥0 := fun i => x₀ (some (.inr i))
  have hk' : ∀ t ∈ knots, 0 ≤ t → |R t + ∑ i, ((p i : ℝ) - n i) * kernel t (w i)| ≤ (x₀ none).val := by
    intro t ht ht0
    exact hk ⟨⟨t,ht⟩,ht0⟩
  obtain ⟨h,hh,hopt⟩ := (atomic_sup_epigraph knots zero_knot w m distinct hm positive support_knots R
      affineOnGap constantTail Δ d pos neg (x₀ none).val).mpr ⟨p,n,hc,hmass,hpos,hneg,hk'⟩
  have eq : E h = (x₀ none).val := le_antisymm hopt (bound h hh)
  refine ⟨h, hh, y, hy, eq.trans he, fun f hf => eq.le.trans (bound f hf), ?_⟩
  intro other hother
  obtain ⟨v, hv, hev⟩ := profile_vector h hh
  change -(∑ row, (other row).val * b row) ≤ E h
  rw [← hev, ← objective v]
  exact weak_real (coefficients k) b levelCost v other hv hother

end

end CostTransport.AtomicSurvivalEpigraph
