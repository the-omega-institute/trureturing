/- GID: D5/S3/Analytic/Measure/SeparatedTranslateNorms
   generality: G
   mirror-B: D5/B/S3/Analytic/Measure/SeparatedTranslateNorms
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Norm estimates and exact absolute mass of separated translates. -/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue
import OmegaBuild.Commands

/-! # Norm estimates for separated translates -/

compile_only_with_mathlib

@[expose] public section

open MeasureTheory Set Filter Function
open scoped BigOperators SchwartzMap Topology

noncomputable section
set_option autoImplicit false

namespace D5.S3.Analytic.Measure.SeparatedTranslateNorms

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {ι : Type*} [Fintype ι]

private theorem norm_defect_le (u : ι → ℝ) (A : ι → Prop) [DecidablePred A]
    (hA : ∀ i j, A i → A j → i = j) :
    (∑ i, ‖u i‖) - ‖∑ i, u i‖ ≤ 2 * ∑ i, (if A i then 0 else ‖u i‖) := by
  classical
  by_cases h : ∃ i, A i
  · obtain ⟨i, hi⟩ := h
    have he : i ∈ Finset.univ (α := ι) := Finset.mem_univ i
    have hsum : (∑ j, u j) = (∑ j ∈ Finset.univ.erase i, u j) + u i :=
      (Finset.sum_erase_add _ _ he).symm
    have hnorm : (∑ j, ‖u j‖) = (∑ j ∈ Finset.univ.erase i, ‖u j‖) + ‖u i‖ :=
      (Finset.sum_erase_add _ _ he).symm
    have htail : (∑ j, if A j then 0 else ‖u j‖) =
        ∑ j ∈ Finset.univ.erase i, ‖u j‖ := by
      rw [← Finset.sum_erase_add _ _ he, ite_eq_left hi, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_right (fun hjA => (Finset.mem_erase.mp hj).1 (hA j i hjA hi))]
    have htri : ‖u i‖ ≤ ‖∑ j, u j‖ + ∑ j ∈ Finset.univ.erase i, ‖u j‖ := by
      have hrepr : u i = (∑ j, u j) - ∑ j ∈ Finset.univ.erase i, u j := by
        rw [hsum]
        abel
      calc
        ‖u i‖ ≤ ‖∑ j, u j‖ + ‖∑ j ∈ Finset.univ.erase i, u j‖ := by
          conv_lhs => rw [hrepr]
          exact norm_sub_le _ _
        _ ≤ _ := by
          exact add_le_add le_rfl (norm_sum_le (Finset.univ.erase i) u)
    rw [hnorm, htail]
    linarith
  · push Not at h
    simp_rw [ite_eq_right (h _)]
    have hn : 0 ≤ ∑ i, ‖u i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith [norm_nonneg (∑ i, u i)]

private theorem weighted_norm_defect (f : ι → X → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (S : ι → Set X) (hS : ∀ i, MeasurableSet (S i)) (hd : Pairwise (Disjoint on S))
    (a : ι → ℝ) :
    (∑ i, ‖a i‖ * ∫ x, ‖f i x‖ ∂μ) -
        (∫ x, ‖∑ i, a i * f i x‖ ∂μ) ≤
      2 * ∑ i, ‖a i‖ * ∫ x in (S i)ᶜ, ‖f i x‖ ∂μ := by
  classical
  have hterm (i : ι) : Integrable (fun x => a i * f i x) μ := (hf i).const_mul _
  have hsum : Integrable (fun x => ∑ i, a i * f i x) μ :=
    integrable_finsetSum _ fun i _ => hterm i
  have hnorm : Integrable (fun x => ∑ i, ‖a i * f i x‖) μ :=
    integrable_finsetSum _ fun i _ => (hterm i).norm
  have htail (i : ι) : Integrable ((S i)ᶜ.indicator fun x => ‖a i * f i x‖) μ :=
    (hterm i).norm.indicator (hS i).compl
  have hint := integral_mono (hnorm.sub hsum.norm)
    ((integrable_finsetSum Finset.univ fun i _ => htail i).const_mul 2)
    (fun x => by
      change (∑ i, ‖a i * f i x‖) - ‖∑ i, a i * f i x‖ ≤
        2 * ∑ i, (S i)ᶜ.indicator (fun y => ‖a i * f i y‖) x
      simpa only [indicator, mem_compl_iff, ite_not] using
        (norm_defect_le (fun i => a i * f i x) (fun i => x ∈ S i)
          (fun i j hi hj => by
            by_contra hij
            exact Set.disjoint_left.mp (hd hij) hi hj)))
  change (∫ x, (∑ i, ‖a i * f i x‖) - ‖∑ i, a i * f i x‖ ∂μ) ≤
    (∫ x, 2 * ∑ i, (S i)ᶜ.indicator (fun y => ‖a i * f i y‖) x ∂μ) at hint
  rw [integral_sub hnorm hsum.norm, integral_const_mul,
    integral_finsetSum _ (fun i _ => (hterm i).norm),
    integral_finsetSum _ (fun i _ => htail i)] at hint
  simpa only [integral_indicator (hS _).compl, norm_mul, integral_const_mul] using hint

private theorem norm_cross_le (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) (hd : Disjoint S T)
    (F G : ℝ) (hF : ∀ x, ‖f x‖ ≤ F) (hG : ∀ x, ‖g x‖ ≤ G) :
    ‖∫ x, f x * g x ∂μ‖ ≤
      G * (∫ x in Sᶜ, ‖f x‖ ∂μ) + F * (∫ x in Tᶜ, ‖g x‖ ∂μ) := by
  have hfG : Integrable (fun x => G * Sᶜ.indicator (fun y => ‖f y‖) x) μ :=
    (hf.norm.indicator hS.compl).const_mul _
  have hgF : Integrable (fun x => F * Tᶜ.indicator (fun y => ‖g y‖) x) μ :=
    (hg.norm.indicator hT.compl).const_mul _
  have hfg := hf.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hG)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ x, ‖f x * g x‖ ∂μ) ≤
        ∫ x, G * Sᶜ.indicator (fun y => ‖f y‖) x +
          F * Tᶜ.indicator (fun y => ‖g y‖) x ∂μ := by
      refine integral_mono hfg.norm (hfG.add hgF) fun x => ?_
      rw [norm_mul]
      by_cases hx : x ∈ S
      · have hy : x ∈ Tᶜ := fun ht => Set.disjoint_left.mp hd hx ht
        rw [indicator_of_notMem (show x ∉ Sᶜ from not_not_intro hx), indicator_of_mem hy,
          mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _)
      · rw [indicator_of_mem (show x ∈ Sᶜ from hx)]
        have hF0 := (norm_nonneg (f x)).trans (hF x)
        have hpos : 0 ≤ F * Tᶜ.indicator (fun y => ‖g y‖) x :=
          mul_nonneg hF0 (indicator_nonneg (fun _ _ => norm_nonneg _) _)
        exact (mul_comm ‖f x‖ ‖g x‖ ▸
          mul_le_mul_of_nonneg_right (hG x) (norm_nonneg (f x))).trans
          (le_add_of_nonneg_right hpos)
    _ = _ := by
      rw [integral_add hfG hgF, integral_const_mul, integral_const_mul,
        integral_indicator hS.compl, integral_indicator hT.compl]

private theorem continuous_integral_norm_mix (f g : X → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Continuous (fun t : ℝ => ∫ x, ‖(1 - t) * f x + t * g x‖ ∂μ) := by
  have heq (t : ℝ) : (∫ x, ‖(1 - t) * f x + t * g x‖ ∂μ) =
      ‖(1 - t) • hf.toL1 f + t • hg.toL1 g‖ := by
    have ht : AEStronglyMeasurable (fun x => (1 - t) * f x + t * g x) μ :=
      ((hf.const_mul (1 - t)).add (hg.const_mul t)).aestronglyMeasurable
    rw [← Integrable.toL1_smul, ← Integrable.toL1_smul, ← Integrable.toL1_add,
      Integrable.norm_toL1_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm ht]
    rfl
  simp_rw [heq]
  exact (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)).norm

private local instance : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem translated_tail (f : (ℝ × ℝ) → ℝ) (a : ℝ × ℝ) (S : Set (ℝ × ℝ))
    (hS : MeasurableSet S) :
    (∫ x in ((fun y => y - a) ⁻¹' S)ᶜ, ‖f (x - a)‖) = ∫ x in Sᶜ, ‖f x‖ := by
  have hpre : MeasurableSet (((fun y : ℝ × ℝ => y - a) ⁻¹' S)ᶜ) :=
    (hS.preimage (measurable_id.sub_const a)).compl
  rw [← integral_indicator hpre, ← integral_indicator hS.compl]
  rw [← integral_sub_right_eq_self (μ := volume) (Sᶜ.indicator fun x => ‖f x‖) a]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x - a ∈ S <;> simp [indicator, hx]

private theorem weighted_norm_upper (f : ι → X → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (a : ι → ℝ) :
    (∫ x, ‖∑ i, a i * f i x‖ ∂μ) ≤ ∑ i, ‖a i‖ * ∫ x, ‖f i x‖ ∂μ := by
  have hterm (i : ι) : Integrable (fun x => a i * f i x) μ := (hf i).const_mul _
  calc
    (∫ x, ‖∑ i, a i * f i x‖ ∂μ) ≤ ∫ x, ∑ i, ‖a i * f i x‖ ∂μ :=
      integral_mono (integrable_finsetSum _ fun i _ => hterm i).norm
        (integrable_finsetSum _ fun i _ => (hterm i).norm)
        (fun x => norm_sum_le _ _)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (hterm i).norm)]
      simp only [norm_mul, integral_const_mul]

private theorem norm_convex_weight_le_one {b c t : ℝ}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t) * b + t * c‖ ≤ 1 := by
  have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  calc
    ‖(1 - t) * b + t * c‖ ≤ ‖(1 - t) * b‖ + ‖t * c‖ := norm_add_le _ _
    _ = (1 - t) * ‖b‖ + t * ‖c‖ := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * 1 + t * 1 := add_le_add
      (mul_le_mul_of_nonneg_left hb h0) (mul_le_mul_of_nonneg_left hc ht.1)
    _ = 1 := by ring

/-- For separated translates of Schwartz functions, the absolute-mass error is bounded uniformly
along a segment of weights. A target bracketed by the initial mass and the lower bound at the
other endpoint is attained. The same windows bound each off-diagonal quadratic term. -/
theorem exact_mass_of_separated_translates
    (f : ι → 𝓢(ℝ × ℝ, ℝ)) (a : ι → ℝ × ℝ) (S : ι → Set (ℝ × ℝ))
    (hS : ∀ i, MeasurableSet (S i))
    (hd : Pairwise (Disjoint on fun i => (fun x => x - a i) ⁻¹' S i))
    (b c : ι → ℝ) (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) (N : ℝ)
    (hStart : (∫ x, ‖∑ i, b i * f i (x - a i)‖) ≤ N)
    (hEnd : N ≤ (∑ i, ‖c i‖ * ∫ x, ‖f i x‖) -
      2 * ∑ i, ∫ x in (S i)ᶜ, ‖f i x‖) :
    (∃ t ∈ Icc (0 : ℝ) 1, (∫ x, ‖∑ i, ((1 - t) * b i + t * c i) * f i (x - a i)‖) = N) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      |(∫ x, ‖∑ i, ((1 - t) * b i + t * c i) * f i (x - a i)‖) -
        ∑ i, ‖(1 - t) * b i + t * c i‖ * ∫ x, ‖f i x‖| ≤
        2 * ∑ i, ∫ x in (S i)ᶜ, ‖f i x‖) ∧
    ∀ i j, i ≠ j →
      ‖∫ x, f i (x - a i) * f j (x - a j)‖ ≤
        SchwartzMap.seminorm ℝ 0 0 (f j) * (∫ x in (S i)ᶜ, ‖f i x‖) +
        SchwartzMap.seminorm ℝ 0 0 (f i) * (∫ x in (S j)ᶜ, ‖f j x‖) := by
  let g (i : ι) (x : ℝ × ℝ) : ℝ := f i (x - a i)
  let W (i : ι) : Set (ℝ × ℝ) := (fun x => x - a i) ⁻¹' S i
  have hg (i : ι) : Integrable (g i) :=
    (measurePreserving_sub_right volume (a i)).integrable_comp_of_integrable (f i).integrable
  have hW (i : ι) : MeasurableSet (W i) := (hS i).preimage (measurable_id.sub_const _)
  have hwhole (i : ι) : (∫ x, ‖g i x‖) = ∫ x, ‖f i x‖ :=
    integral_sub_right_eq_self (fun x => ‖f i x‖) (a i)
  have htail (i : ι) : (∫ x in (W i)ᶜ, ‖g i x‖) = ∫ x in (S i)ᶜ, ‖f i x‖ :=
    translated_tail (f i) (a i) (S i) (hS i)
  let w (t : ℝ) (i : ι) : ℝ := (1 - t) * b i + t * c i
  let M (t : ℝ) : ℝ := ∫ x, ‖∑ i, w t i * g i x‖
  have hdef (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∑ i, ‖w t i‖ * ∫ x, ‖f i x‖) - M t ≤ 2 * ∑ i, ∫ x in (S i)ᶜ, ‖f i x‖ := by
    have hweight (i : ι) : ‖w t i‖ ≤ 1 :=
      norm_convex_weight_le_one (hb i) (hc i) ht
    have h := weighted_norm_defect g hg W hW hd (w t)
    simp_rw [hwhole, htail] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num))
    exact mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) (hweight i)
  have hupper (t : ℝ) : M t ≤ ∑ i, ‖w t i‖ * ∫ x, ‖f i x‖ := by
    simpa only [hwhole] using weighted_norm_upper g hg (w t)
  have hcont : Continuous M := by
    let B (x : ℝ × ℝ) := ∑ i, b i * g i x
    let C (x : ℝ × ℝ) := ∑ i, c i * g i x
    have hB : Integrable B := integrable_finsetSum _ (fun i _ => (hg i).const_mul _)
    have hC : Integrable C := integrable_finsetSum _ (fun i _ => (hg i).const_mul _)
    convert continuous_integral_norm_mix B C hB hC using 1
    ext t
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [w, B, C, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have h0 : M 0 ≤ N := by simpa [M, w, g] using hStart
  have h1 : N ≤ M 1 := by
    have hh := hdef 1 (right_mem_Icc.mpr zero_le_one)
    simp only [w, sub_self, zero_mul, one_mul, zero_add] at hh
    linarith
  refine ⟨intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0, h1⟩, ?_, ?_⟩
  · intro t ht
    change |M t - _| ≤ _
    rw [abs_of_nonpos (sub_nonpos.mpr (hupper t))]
    linarith [hdef t ht]
  · intro i j hij
    simpa only [htail] using norm_cross_le (g i) (g j) (hg i) (hg j) (W i) (W j)
      (hW i) (hW j) (hd hij) _ _
      (fun x => (f i).norm_le_seminorm ℝ (x - a i))
      (fun x => (f j).norm_le_seminorm ℝ (x - a j))

private theorem strip_tail_tendsto (f : 𝓢(ℝ × ℝ, ℝ)) :
    Tendsto (fun n : ℕ => ∫ x in {x : ℝ × ℝ | ¬ |x.1| ≤ (n : ℝ)}, ‖f x‖)
      atTop (𝓝 0) := by
  let S (n : ℕ) : Set (ℝ × ℝ) := {x | ¬ |x.1| ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le continuous_fst.abs.measurable measurable_const).compl
  have ha : Antitone S := by
    intro m n h x hx
    exact fun hm => hx (hm.trans (Nat.cast_le.mpr h))
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x.1|
    exact (mem_iInter.mp hx n) hn.le
  have h := ha.tendsto_setIntegral hs (f.integrable (μ := volume)).norm.integrableOn
  rw [he, Measure.restrict_empty, integral_zero_measure] at h
  exact h

private theorem disjoint_position_strips {n : ℕ} (R : ℕ) :
    Pairwise (Disjoint on fun i : Fin n => (fun x : ℝ × ℝ =>
      x - ((2 * (R : ℝ) + 1) * (i.val : ℝ), 0)) ⁻¹'
      {x : ℝ × ℝ | |x.1| ≤ (R : ℝ)}) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  change |x.1 - (2 * (R : ℝ) + 1) * (i.val : ℝ)| ≤ (R : ℝ) at hi
  change |x.1 - (2 * (R : ℝ) + 1) * (j.val : ℝ)| ≤ (R : ℝ) at hj
  have separated (u v : Fin n) (h : u < v) :
      2 * (R : ℝ) + 1 ≤
        (2 * (R : ℝ) + 1) * (v.val : ℝ) - (2 * (R : ℝ) + 1) * (u.val : ℝ) := by
    have hnat : u.val + 1 ≤ v.val := Nat.succ_le_of_lt h
    have hreal : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by exact_mod_cast hnat
    have hh := mul_le_mul_of_nonneg_left hreal
      (show 0 ≤ 2 * (R : ℝ) + 1 by positivity)
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [(abs_le.mp hi).2, (abs_le.mp hj).1, separated i j h]
  · linarith [(abs_le.mp hj).2, (abs_le.mp hi).1, separated j i h]

/-- Positions can be chosen to attain an exact interior mass and make every cross term small,
with a uniform absolute-mass error along the entire segment of mixing weights. The same
positions control the cross terms of any finite collection of auxiliary Schwartz families,
such as the two coordinate derivatives of the initial family. -/
theorem exact_mass_with_small_cross_terms {n : ℕ} {κ : Type*} [Finite κ]
    (f : Fin n → 𝓢(ℝ × ℝ, ℝ)) (g : κ → Fin n → 𝓢(ℝ × ℝ, ℝ)) (b c : Fin n → ℝ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) (N ε : ℝ) (hε : 0 < ε)
    (hStart : (∑ i, ‖b i‖ * ∫ x, ‖f i x‖) ≤ N)
    (hEnd : N < ∑ i, ‖c i‖ * ∫ x, ‖f i x‖) :
    ∃ d : ℝ, 0 < d ∧
      (∃ t ∈ Icc (0 : ℝ) 1,
        (∫ x, ‖∑ i, ((1 - t) * b i + t * c i) * f i (x - (d * (i.val : ℝ), 0))‖) = N) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        |(∫ x, ‖∑ i, ((1 - t) * b i + t * c i) * f i (x - (d * (i.val : ℝ), 0))‖) -
          ∑ i, ‖(1 - t) * b i + t * c i‖ * ∫ x, ‖f i x‖| < ε) ∧
      (∀ i j, i ≠ j →
        ‖∫ x, f i (x - (d * (i.val : ℝ), 0)) * f j (x - (d * (j.val : ℝ), 0))‖ < ε) ∧
      ∀ k i j, i ≠ j →
        ‖∫ x, g k i (x - (d * (i.val : ℝ), 0)) * g k j (x - (d * (j.val : ℝ), 0))‖ < ε := by
  let Tail (m : ℕ) (i : Fin n) : ℝ :=
    ∫ x in {x : ℝ × ℝ | ¬ |x.1| ≤ (m : ℝ)}, ‖f i x‖
  have hTail (i : Fin n) : Tendsto (fun m => Tail m i) atTop (𝓝 0) :=
    strip_tail_tendsto (f i)
  have hTotal : Tendsto (fun m => 2 * ∑ i, Tail m i) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_finsetSum Finset.univ fun i _ => hTail i).const_mul (2 : ℝ)
  let Exterior (m : ℕ) (p : 𝓢(ℝ × ℝ, ℝ)) : ℝ :=
    ∫ x in {x : ℝ × ℝ | ¬ |x.1| ≤ (m : ℝ)}, ‖p x‖
  let Cross (m : ℕ) (p q : 𝓢(ℝ × ℝ, ℝ)) : ℝ :=
    SchwartzMap.seminorm ℝ 0 0 q * Exterior m p +
      SchwartzMap.seminorm ℝ 0 0 p * Exterior m q
  have hCross (p q : 𝓢(ℝ × ℝ, ℝ)) : Tendsto (fun m => Cross m p q) atTop (𝓝 (0 : ℝ)) := by
    simpa [Cross, Exterior] using
      ((strip_tail_tendsto p).const_mul (SchwartzMap.seminorm ℝ 0 0 q)).add
      ((strip_tail_tendsto q).const_mul (SchwartzMap.seminorm ℝ 0 0 p))
  have hMargin : 0 < (∑ i, ‖c i‖ * ∫ x, ‖f i x‖) - N := sub_pos.mpr hEnd
  have hPairs (p : Fin n → 𝓢(ℝ × ℝ, ℝ)) :
      ∀ᶠ m in atTop, ∀ i j, Cross m (p i) (p j) < ε :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hCross (p i) (p j)).eventually (gt_mem_nhds hε)
  have hBoth := (hTotal.eventually (gt_mem_nhds (lt_min hMargin hε))).and
    ((hPairs f).and (eventually_all.mpr fun k => hPairs (g k)))
  obtain ⟨R, hR, hRcross, hRG⟩ := hBoth.exists
  have hRmargin := hR.trans_le (min_le_left _ _)
  have hRε := hR.trans_le (min_le_right _ _)
  let d := 2 * (R : ℝ) + 1
  let a (i : Fin n) : ℝ × ℝ := (d * (i.val : ℝ), 0)
  let S : Set (ℝ × ℝ) := {x | |x.1| ≤ (R : ℝ)}
  have hS : MeasurableSet S := measurableSet_le continuous_fst.abs.measurable measurable_const
  have hU : (∫ x, ‖∑ i, b i * f i (x - a i)‖) ≤ N := by
    refine le_trans (weighted_norm_upper (fun i x => f i (x - a i)) (fun i => ?_) b) ?_
    · exact (measurePreserving_sub_right volume (a i)).integrable_comp_of_integrable
        (f i).integrable
    · calc
        _ = ∑ i, ‖b i‖ * ∫ x, ‖f i x‖ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_sub_right_eq_self (μ := volume) (fun x => ‖f i x‖) (a i)]
        _ ≤ N := hStart
  have hL : N ≤ (∑ i, ‖c i‖ * ∫ x, ‖f i x‖) -
      2 * ∑ i, ∫ x in Sᶜ, ‖f i x‖ := by
    change N ≤ _ - 2 * ∑ i, Tail R i
    exact (lt_sub_comm.mp hRmargin).le
  obtain ⟨hIVT, hUniform, hF⟩ := exact_mass_of_separated_translates f a (fun _ => S)
    (fun _ => hS) (disjoint_position_strips R) b c hb hc N hU hL
  refine ⟨d, by dsimp [d]; positivity, hIVT, ?_, ?_, ?_⟩
  · intro t ht
    exact (hUniform t ht).trans_lt hRε
  · intro i j hij
    exact (hF i j hij).trans_lt (hRcross i j)
  · intro k i j hij
    let p (u : Fin n) (x : ℝ × ℝ) : ℝ := g k u (x - a u)
    let W (u : Fin n) : Set (ℝ × ℝ) := (fun x => x - a u) ⁻¹' S
    have hp (u : Fin n) : Integrable (p u) :=
      (measurePreserving_sub_right volume (a u)).integrable_comp_of_integrable (g k u).integrable
    have hW (u : Fin n) : MeasurableSet (W u) := hS.preimage (measurable_id.sub_const _)
    have hsep : Pairwise (Disjoint on W) := disjoint_position_strips R
    have h := norm_cross_le (p i) (p j) (hp i) (hp j) (W i) (W j)
      (hW i) (hW j) (hsep hij) _ _
      (fun x => (g k i).norm_le_seminorm ℝ (x - a i))
      (fun x => (g k j).norm_le_seminorm ℝ (x - a j))
    have htail (u : Fin n) : (∫ x in (W u)ᶜ, ‖p u x‖) = Exterior R (g k u) :=
      translated_tail (g k u) (a u) S hS
    rw [htail, htail] at h
    exact h.trans_lt (hRG k i j)

private theorem weighted_square_error {n : ℕ}
    (f : Fin n → X → ℝ) (hp : ∀ i j, Integrable (fun x => f i x * f j x) μ)
    (w : Fin n → ℝ) (hw : ∀ i, ‖w i‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ i j, i ≠ j → ‖∫ x, f i x * f j x ∂μ‖ ≤ δ) :
    ‖(∫ x, (∑ i, w i * f i x)^2 ∂μ) -
      ∑ i, w i ^ 2 * ∫ x, (f i x)^2 ∂μ‖ ≤ (n : ℝ)^2 * δ := by
  let term (i j : Fin n) : ℝ := w i * w j * ∫ x, f i x * f j x ∂μ
  have hInt (i j : Fin n) : Integrable (fun x => w i * w j * (f i x * f j x)) μ :=
    (hp i j).const_mul _
  have hExpand : (∫ x, (∑ i, w i * f i x)^2 ∂μ) = ∑ i, ∑ j, term i j := by
    have he (x : X) :
        (∑ i, w i * f i x)^2 = ∑ i, ∑ j, w i * w j * (f i x * f j x) := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hInt i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hInt i j)]
    simp only [term, integral_const_mul]
  have hDiag : (∑ i, ∑ j, term i j) =
      (∑ i, ∑ j ∈ Finset.univ.erase i, term i j) +
        ∑ i, w i ^ 2 * ∫ x, (f i x)^2 ∂μ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show w i ^ 2 * (∫ x, (f i x)^2 ∂μ) = term i i by simp [term, pow_two]]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [hExpand, hDiag, add_sub_cancel_right]
  calc
    ‖∑ i, ∑ j ∈ Finset.univ.erase i, term i j‖ ≤
        ∑ i, ∑ j ∈ Finset.univ.erase i, ‖term i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ i : Fin n, (n : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro i _
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_erase_le : (Finset.univ.erase i).card ≤ Finset.univ.card).trans
          (by simp)
      calc
        _ ≤ ((Finset.univ.erase i).card : ℝ) * δ := by
          rw [← nsmul_eq_mul]
          apply Finset.sum_le_card_nsmul
          intro j hj
          simp only [term, norm_mul]
          have hproduct : ‖w i‖ * ‖w j‖ ≤ 1 :=
            (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hw j)
          exact (mul_le_of_le_one_left (norm_nonneg _) hproduct).trans
            (hc i j ((Finset.mem_erase.mp hj).1.symm))
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard hδ
    _ = _ := by simp [pow_two, mul_assoc]

/-- One choice of position spacing realizes the prescribed absolute mass and approximates
the diagonal squared integrals of the profiles and of every auxiliary family, uniformly
over the segment of weights. -/
theorem exact_mass_with_uniform_quadratic_estimates {n : ℕ} {κ : Type*} [Finite κ]
    (f : Fin n → 𝓢(ℝ × ℝ, ℝ)) (g : κ → Fin n → 𝓢(ℝ × ℝ, ℝ)) (b c : Fin n → ℝ)
    (hb : ∀ i, ‖b i‖ ≤ 1) (hc : ∀ i, ‖c i‖ ≤ 1) (N ε : ℝ) (hε : 0 < ε)
    (hStart : (∑ i, ‖b i‖ * ∫ x, ‖f i x‖) ≤ N)
    (hEnd : N < ∑ i, ‖c i‖ * ∫ x, ‖f i x‖) :
    ∃ d : ℝ, 0 < d ∧
      (∃ t ∈ Icc (0 : ℝ) 1,
        (∫ x, ‖∑ i, ((1 - t) * b i + t * c i) * f i (x - (d * (i.val : ℝ), 0))‖) = N) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        ‖(∫ x, (∑ i, ((1 - t) * b i + t * c i) * f i (x - (d * (i.val : ℝ), 0)))^2) -
          ∑ i, ((1 - t) * b i + t * c i)^2 * ∫ x, (f i x)^2‖ < ε) ∧
      ∀ k t, t ∈ Icc (0 : ℝ) 1 →
        ‖(∫ x, (∑ i, ((1 - t) * b i + t * c i) * g k i (x - (d * (i.val : ℝ), 0)))^2) -
          ∑ i, ((1 - t) * b i + t * c i)^2 * ∫ x, (g k i x)^2‖ < ε := by
  let scale : ℝ := (n : ℝ)^2 + 1
  let δ := ε / scale
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hδ : 0 < δ := div_pos hε hscale
  obtain ⟨d, hd, hexact, _, hf, hg⟩ :=
    exact_mass_with_small_cross_terms f g b c hb hc N δ hδ hStart hEnd
  have herror : (n : ℝ)^2 * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ hscale]
    dsimp [scale]
    nlinarith
  have hquad (p : Fin n → 𝓢(ℝ × ℝ, ℝ)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hp : ∀ i j, i ≠ j →
        ‖∫ x, p i (x - (d * (i.val : ℝ), 0)) * p j (x - (d * (j.val : ℝ), 0))‖ < δ) :
      ‖(∫ x, (∑ i, ((1 - t) * b i + t * c i) * p i (x - (d * (i.val : ℝ), 0)))^2) -
        ∑ i, ((1 - t) * b i + t * c i)^2 * ∫ x, (p i x)^2‖ < ε := by
    let a (i : Fin n) : ℝ × ℝ := (d * (i.val : ℝ), 0)
    let P (i : Fin n) (x : ℝ × ℝ) : ℝ := p i (x - a i)
    have hi (i : Fin n) : Integrable (P i) :=
      (measurePreserving_sub_right volume (a i)).integrable_comp_of_integrable (p i).integrable
    have hprod (i j : Fin n) : Integrable (fun x => P i x * P j x) :=
      (hi i).mul_bdd (hi j).aestronglyMeasurable
        (Eventually.of_forall fun x => (p j).norm_le_seminorm ℝ (x - a j))
    have hdiag (i : Fin n) : (∫ x, (P i x)^2) = ∫ x, (p i x)^2 :=
      integral_sub_right_eq_self (fun x => (p i x)^2) (a i)
    have h := weighted_square_error P hprod (fun i => (1 - t) * b i + t * c i)
      (fun i => norm_convex_weight_le_one (hb i) (hc i) ht)
      hδ.le (fun i j hij => (hp i j hij).le)
    simp_rw [hdiag] at h
    exact h.trans_lt herror
  exact ⟨d, hd, hexact, fun t ht => hquad f t ht hf, fun k t ht => hquad (g k) t ht (hg k)⟩

/-- Thermal and packet profile identities suffice for the exact-mass and strict derivative
ratio bounds on phase space. Taking the two coordinate directions gives the gradient energy. -/
theorem thermal_packet_profile_estimate {k : ℕ} (hk : 0 < k)
    (thermal packet : 𝓢(ℝ × ℝ, ℝ))
    (direction : Fin 2 → ℝ × ℝ)
    (N E A s κ : ℝ) (hN : 1 ≤ N) (hE : 0 < E) (hA : 0 < A) (hs : 0 < s)
    (hκ : 0 ≤ κ)
    (hSmall : 1 / s + s * κ / (k : ℝ) ≤ E / 2)
    (hThermalMass : (∫ x, ‖thermal x‖) = 1)
    (hPacketMass : 2 * N - 1 < ∫ x, ‖packet x‖)
    (hThermalSq : (∫ x, (thermal x)^2) = A / s)
    (hPacketSq : (∫ x, (packet x)^2) = A)
    (hThermalDerivSq : (∑ j, ∫ x, (fderiv ℝ thermal x (direction j))^2) = 2 * A / s^2)
    (hPacketDerivSq : (∑ j, ∫ x, (fderiv ℝ packet x (direction j))^2) = 2 * A * κ) :
    let b : Fin (k + 1) → ℝ := Fin.cons 1 (fun _ => 0)
    let c : Fin (k + 1) → ℝ := Fin.cons (1 / 2) (fun _ => 1 / (2 * (k : ℝ)))
    let mix (p q : 𝓢(ℝ × ℝ, ℝ)) (d t : ℝ) (x : ℝ × ℝ) :=
      ∑ i, ((1 - t) * b i + t * c i) * Fin.cons (α := fun _ => 𝓢(ℝ × ℝ, ℝ)) p (fun _ => q) i (x - (d * (i.val : ℝ), 0))
    ∃ d : ℝ, 0 < d ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      (∫ x, ‖mix thermal packet d t x‖) = N ∧
      0 < (∫ x, (mix thermal packet d t x)^2) ∧
      (∑ j, ∫ x, (fderiv ℝ (mix thermal packet d t) x (direction j))^2) <
        2 * E * (∫ x, (mix thermal packet d t x)^2) := by
  dsimp only
  let thermalDerivative (j : Fin 2) : 𝓢(ℝ × ℝ, ℝ) := LineDeriv.lineDerivOp (direction j) thermal
  let packetDerivative (j : Fin 2) : 𝓢(ℝ × ℝ, ℝ) := LineDeriv.lineDerivOp (direction j) packet
  have hThermalDerivative (j : Fin 2) (x : ℝ × ℝ) :
      thermalDerivative j x = fderiv ℝ thermal x (direction j) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv (direction j) thermal x
  have hPacketDerivative (j : Fin 2) (x : ℝ × ℝ) :
      packetDerivative j x = fderiv ℝ packet x (direction j) :=
    SchwartzMap.lineDerivOp_apply_eq_fderiv (direction j) packet x
  let b : Fin (k + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  let c : Fin (k + 1) → ℝ := Fin.cons (1 / 2) (fun _ => 1 / (2 * (k : ℝ)))
  let f : Fin (k + 1) → 𝓢(ℝ × ℝ, ℝ) := Fin.cons thermal (fun _ => packet)
  let g (j : Fin 2) : Fin (k + 1) → 𝓢(ℝ × ℝ, ℝ) :=
    Fin.cons (thermalDerivative j) (fun _ => packetDerivative j)
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb (i : Fin (k + 1)) : ‖b i‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [b]
    · simp [b]
  have hc (i : Fin (k + 1)) : ‖c i‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · norm_num [c, Real.norm_eq_abs]
    · simp only [c, Fin.cons_succ, Real.norm_eq_abs, abs_div, abs_one, Nat.abs_cast,
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      apply (div_le_iff₀ (by positivity)).2
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  have hStart : (∑ i, ‖b i‖ * ∫ x, ‖f i x‖) ≤ N := by
    simpa only [Fin.sum_univ_succ, b, f, Fin.cons_zero, Fin.cons_succ, norm_one, norm_zero,
      one_mul, zero_mul, Finset.sum_const_zero, add_zero, hThermalMass] using hN
  have hEnd : N < ∑ i, ‖c i‖ * ∫ x, ‖f i x‖ := by
    rw [Fin.sum_univ_succ]
    simp only [c, f, Fin.cons_zero, Fin.cons_succ, hThermalMass, mul_one]
    rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp only [Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) by positivity),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcancel : (k : ℝ) * (1 / (2 * (k : ℝ)) * (∫ x, ‖packet x‖)) =
        (∫ x, ‖packet x‖) / 2 := by
      field_simp
    rw [hcancel]
    linarith
  let floor := A / (4 * s)
  have hFloor : 0 < floor := by dsimp [floor]; positivity
  let error := min (floor / 4) (E * floor / (4 * (1 + E)))
  have hError : 0 < error := lt_min (by positivity) (by positivity)
  have hErrorSmall : 2 * (1 + E) * error ≤ E * floor / 2 := by
    calc
      _ ≤ 2 * (1 + E) * (E * floor / (4 * (1 + E))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp <;> norm_num
  obtain ⟨d, hd, ⟨t, ht, hMass⟩, hSq, hDerivSq⟩ :=
    exact_mass_with_uniform_quadratic_estimates f g b c hb hc N error hError hStart hEnd
  let θ := t / 2
  let w (i : Fin (k + 1)) := (1 - t) * b i + t * c i
  let mix (p q : 𝓢(ℝ × ℝ, ℝ)) (x : ℝ × ℝ) :=
    ∑ i, w i * Fin.cons (α := fun _ => 𝓢(ℝ × ℝ, ℝ)) p (fun _ => q) i (x - (d * (i.val : ℝ), 0))
  let D := (1 - θ)^2 * (A / s) + θ^2 * A / (k : ℝ)
  let J := (1 - θ)^2 * (2 * A / s^2) + θ^2 * (2 * A * κ) / (k : ℝ)
  have hdiag (p q : 𝓢(ℝ × ℝ, ℝ)) :
      (∑ i, w i ^ 2 * ∫ x, (Fin.cons (α := fun _ => 𝓢(ℝ × ℝ, ℝ)) p (fun _ => q) i x)^2) =
        (1 - θ)^2 * (∫ x, (p x)^2) + θ^2 * (∫ x, (q x)^2) / (k : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp only [w, b, c, Fin.cons_zero, Fin.cons_succ, mul_one, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [θ]
    field_simp
    ring
  have hdiagD : (∑ i, w i ^ 2 * ∫ x, (f i x)^2) = D := by
    rw [show f = Fin.cons thermal (fun _ => packet) from rfl, hdiag, hThermalSq, hPacketSq]
  have hdiagJ : (∑ j, ∑ i, w i ^ 2 * ∫ x, (g j i x)^2) = J := by
    simp_rw [g, hdiag, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      hThermalDerivative, hPacketDerivative, hThermalDerivSq, hPacketDerivSq]
    rfl
  let B := ∫ x, (mix thermal packet x)^2
  let C := ∑ j, ∫ x, (mix (thermalDerivative j) (packetDerivative j) x)^2
  have hB : |B - D| < error := by
    rw [← Real.norm_eq_abs, ← hdiagD]
    exact hSq t ht
  have hC : C < J + 2 * error := by
    have hle (j : Fin 2) : (∫ x, (mix (thermalDerivative j) (packetDerivative j) x)^2) <
        (∑ i, w i ^ 2 * ∫ x, (g j i x)^2) + error := by
      have h := hDerivSq j t ht
      rw [Real.norm_eq_abs, abs_lt] at h
      exact sub_lt_iff_lt_add'.mp h.2
    have h := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset (Fin 2)).Nonempty)
      (fun j _ => hle j)
    simpa [C, Finset.sum_add_distrib, hdiagJ, two_mul] using h
  have hθ : 0 ≤ θ ∧ θ ≤ 1 / 2 := ⟨by dsimp [θ]; linarith [ht.1],
    by dsimp [θ]; linarith [ht.2]⟩
  have hhalf : 1 / 4 ≤ (1 - θ)^2 := by nlinarith [sq_nonneg (θ - 1 / 2), hθ.2]
  have hD : floor ≤ D := by
    have h := mul_le_mul_of_nonneg_right hhalf (show 0 ≤ A / s by positivity)
    have hpos : 0 ≤ θ^2 * A / (k : ℝ) := by positivity
    dsimp [D, floor]
    rw [show A / (4 * s) = 1 / 4 * (A / s) by ring]
    linarith
  have hJ : J ≤ E * D := by
    have hbound : 2 * (1 / s + s * κ / (k : ℝ)) ≤ E := by linarith
    have hmain := mul_le_mul_of_nonneg_right hbound
      (show 0 ≤ (1 - θ)^2 * (A / s) by positivity)
    have hθsq : θ^2 ≤ (1 - θ)^2 := by nlinarith [hθ.2]
    have hpacket := mul_le_mul_of_nonneg_right hθsq
      (show 0 ≤ (2 * A * κ) / (k : ℝ) by positivity)
    have hRearrange :
        2 * (1 / s + s * κ / (k : ℝ)) * ((1 - θ)^2 * (A / s)) =
          (1 - θ)^2 * (2 * A / s^2) + (1 - θ)^2 * ((2 * A * κ) / (k : ℝ)) := by
      field_simp
      <;> ring
    rw [hRearrange] at hmain
    calc
      J = (1 - θ)^2 * (2 * A / s^2) + θ^2 * (2 * A * κ / (k : ℝ)) := by
        dsimp [J]
        ring
      _ ≤ (1 - θ)^2 * (2 * A / s^2) + (1 - θ)^2 * (2 * A * κ / (k : ℝ)) :=
        add_le_add le_rfl hpacket
      _ ≤ E * ((1 - θ)^2 * (A / s)) := hmain
      _ ≤ E * D := by
        dsimp [D]
        rw [mul_add]
        exact le_add_of_nonneg_right (by positivity)
  have hBbelow : D - error < B := by linarith [(abs_lt.mp hB).1]
  have hBpos : 0 < B := by
    have hEr := min_le_left (floor / 4) (E * floor / (4 * (1 + E)))
    linarith
  have hResult : C < 2 * E * B := by
    have h := mul_lt_mul_of_pos_left hBbelow (show 0 < 2 * E by positivity)
    have hED := mul_le_mul_of_nonneg_left hD hE.le
    have hEF : 0 < E * floor := mul_pos hE hFloor
    nlinarith
  have hDerivative (j : Fin 2) (x : ℝ × ℝ) :
      fderiv ℝ (mix thermal packet) x (direction j) =
        mix (thermalDerivative j) (packetDerivative j) x := by
    let a (i : Fin (k + 1)) : ℝ × ℝ := (d * (i.val : ℝ), 0)
    have hi (i : Fin (k + 1)) :
        HasFDerivAt (fun y => w i * f i (y - a i))
          (w i • fderiv ℝ (f i) (x - a i)) x := by
      have h := ((f i).hasFDerivAt (x - a i)).comp x (hasFDerivAt_sub_const (𝕜 := ℝ) (a i))
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h.const_mul (w i)
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hi i).fderiv
    change fderiv ℝ (fun y => ∑ i, w i * f i (y - a i)) x (direction j) =
      ∑ i, w i * g j i (x - a i)
    rw [hsum, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [f, g, Fin.cons_zero, hThermalDerivative]
    · simp only [f, g, Fin.cons_succ, hPacketDerivative]
  refine ⟨d, hd, t, ht, hMass, hBpos, ?_⟩
  change (∑ j, ∫ x, (fderiv ℝ (mix thermal packet) x (direction j))^2) < 2 * E * B
  simp_rw [hDerivative]
  exact hResult

end D5.S3.Analytic.Measure.SeparatedTranslateNorms
