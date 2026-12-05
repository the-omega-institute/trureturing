/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions
   generality: I
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/Excursions
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Divergent pair-event masses force infinitely many excursions. -/

import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.Induction
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divergent pair-event masses force infinitely many excursions
-/


section

open Function MeasureTheory Set
open scoped ENNReal

namespace PrimeDigitProducts.GaussGeometry

private noncomputable def fractionalLinear (p s q r y : ℝ) : ℝ :=
  (p + s * y) / (q + r * y)

private theorem wordBranch_fractionalLinear :
    ∀ (w : List ℕ), (∀ a ∈ w, 0 < a) →
      ∃ p s q r : ℝ, 0 ≤ s ∧ 0 ≤ p ∧ 0 < q ∧ 0 ≤ r ∧ r ≤ q ∧
        |s * q - p * r| = 1 ∧
        (∀ y ∈ Ioo (0 : ℝ) 1, wordBranch w y = fractionalLinear p s q r y) := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    exact ⟨0, 1, 1, 0, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by simp [fractionalLinear, wordBranch]⟩
  | append_singleton w a ih =>
    intro hw
    obtain ⟨p, s, q, r, hs, hp, hq, hr, _, hdet, heq⟩ :=
      ih (fun b hb => hw b (List.mem_append_left _ hb))
    have ha : (1 : ℝ) ≤ (a : ℝ) := by
      have ha' : 0 < a := hw a (by simp)
      exact_mod_cast ha'
    have hqa : q ≤ (a : ℝ) * q + r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) hq.le]
    have hpa : p ≤ (a : ℝ) * p + s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) hp]
    refine ⟨(a : ℝ) * p + s, p, (a : ℝ) * q + r, q, hp,
      hp.trans hpa, hq.trans_le hqa, hq.le, hqa, ?_, ?_⟩
    · rw [show p * ((a : ℝ) * q + r) - ((a : ℝ) * p + s) * q =
          -(s * q - p * r) by ring, abs_neg, hdet]
    · intro y hy
      have happ (u v : List ℕ) (z : ℝ) :
          wordBranch (u ++ v) z = wordBranch u (wordBranch v z) := by
        induction u generalizing z with
        | nil => rfl
        | cons b u ih => simp only [List.cons_append, wordBranch, comp_apply, ih]
      rw [happ, heq _ (wordBranch_mem_open [a] (fun b hb => hw b (List.mem_append_right _ hb)) hy)]
      change fractionalLinear p s q r (((a : ℝ) + y)⁻¹) = _
      have hd : 0 < (a : ℝ) + y := by linarith [hy.1]
      have ht : 0 < q + r * ((a : ℝ) + y)⁻¹ := by positivity
      have hy0 := hy.1.le
      have ht' : 0 < ((a : ℝ) * q + r) + q * y :=
        add_pos_of_pos_of_nonneg (hq.trans_le hqa) (mul_nonneg hq.le hy0)
      unfold fractionalLinear
      field_simp [hd.ne', ht.ne', ht'.ne']
      <;> ring

private theorem fractionalLinear_hasDerivAt (p s : ℝ) {q r y : ℝ}
    (hq : 0 < q) (hr : 0 ≤ r) (hy : 0 ≤ y) :
    HasDerivAt (fractionalLinear p s q r) ((s * q - p * r) / (q + r * y)^2) y := by
  have hden : q + r * y ≠ 0 := (by positivity : 0 < q + r * y).ne'
  have hn := ((hasDerivAt_id y).const_mul s).const_add p
  have hd := ((hasDerivAt_id y).const_mul r).const_add q
  change HasDerivAt ((fun z : ℝ => p + s * z) / (fun z : ℝ => q + r * z)) _ y
  convert hn.div hd hden using 1 <;> simp <;> ring

/-- Uniform distortion in every cylinder. The derivative of its inverse branch
lies between a quarter of its maximum scale and that scale. -/
private theorem wordBranch_derivative_bounds {w : List ℕ} (hw : ∀ a ∈ w, 0 < a) :
    ∃ f' : ℝ → ℝ, ∃ c : ℝ, 0 < c ∧
      ∀ y ∈ Ioo 0 1, HasDerivWithinAt (wordBranch w) (f' y) (Ioo 0 1) y ∧
        c / 4 ≤ |f' y| ∧ |f' y| ≤ c := by
  obtain ⟨p, s, q, r, _, _, hq, hr, hrq, hdet, heq⟩ :=
    wordBranch_fractionalLinear w hw
  refine ⟨fun y => (s * q - p * r) / (q + r * y)^2, 1 / q ^ 2, by positivity, ?_⟩
  intro y hy
  refine ⟨(fractionalLinear_hasDerivAt p s hq hr hy.1.le).hasDerivWithinAt.congr_of_mem
      (fun z hz => heq z hz) hy, ?_, ?_⟩
  · have hy0 := hy.1.le
    have hden : 0 < q + r * y := by positivity
    have hup : q + r * y ≤ 2 * q := by
      nlinarith [mul_le_mul_of_nonneg_left hy.2.le hr]
    rw [abs_div, hdet, abs_of_nonneg (sq_nonneg _)]
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hup) (show 0 ≤ 2 * q + (q + r * y) by positivity)]
  · have hden : q ≤ q + r * y := le_add_of_nonneg_right (mul_nonneg hr hy.1.le)
    rw [abs_div, hdet, abs_of_nonneg (sq_nonneg _)]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr

/-- Pushing a measurable part of the unit interval into a cylinder loses at
most a factor four after dividing by the cylinder volume. -/
private theorem cylinder_image_volume_lower {w : List ℕ} (hw : ∀ a ∈ w, 0 < a)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Ioo 0 1) :
    (4 : ℝ≥0∞)⁻¹ * volume (cylinder w) * volume B ≤ volume (wordBranch w '' B) := by
  obtain ⟨f', c, hc, h⟩ := wordBranch_derivative_bounds hw
  have volume_jacobian (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ Ioo 0 1) :
      volume (wordBranch w '' s) = ∫⁻ y in s, ENNReal.ofReal |f' y| := by
    rw [← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun y hy => (h y (hsub hy)).1.mono hsub) ((wordBranch_injOn w hw).mono hsub)
      (fun _ => 1)]
    simp
  have hC : volume (cylinder w) ≤ ENNReal.ofReal c := by
    rw [cylinder, volume_jacobian _ measurableSet_Ioo Subset.rfl]
    calc
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal c :=
        setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal (h y hy).2.2
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioo]; norm_num
  have hCB : ENNReal.ofReal (c / 4) * volume B ≤ volume (wordBranch w '' B) := by
    rw [volume_jacobian _ hB hBsub, ← setLIntegral_const]
    exact setLIntegral_mono' hB fun y hy => ENNReal.ofReal_le_ofReal (h y (hBsub hy)).2.1
  refine le_trans ?_ hCB
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  simpa only [ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm (4 : ℝ≥0∞)⁻¹] using
    (mul_left_mono (mul_right_mono hC) :
      (4 : ℝ≥0∞)⁻¹ * volume (cylinder w) * volume B ≤
        (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal c * volume B)

end PrimeDigitProducts.GaussGeometry

end


section

open Function MeasureTheory Set
open scoped ENNReal

namespace PrimeDigitProducts.GaussGeometry

private theorem iterate_wordBranch (w : List ℕ) (hw : ∀ a ∈ w, 0 < a)
    {y : ℝ} (hy : y ∈ Ioo 0 1) :
    gauss^[w.length] (wordBranch w y) = y := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw' : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    have ht := wordBranch_mem_open w hw' hy
    rw [List.length_cons, Function.iterate_succ_apply]
    change gauss^[w.length] (gauss (branch a (wordBranch w y))) = y
    rw [gauss_branch a ⟨ht.1.le, ht.2⟩]
    exact ih hw'

private theorem matches_eq_of_length {u v : List ℕ} {x : ℝ}
    (hu : Matches u x) (hv : Matches v x) (hlen : u.length = v.length) : u = v := by
  induction u generalizing v x with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have ht : u.length = v.length := Nat.succ.inj hlen
      exact congrArg₂ List.cons (hu.2.1.symm.trans hv.2.1) (ih hu.2.2 hv.2.2 ht)

/-- Conditional on any union of equal-length digit cylinders, the mass of
a future hit is at least one quarter its unconditional Lebesgue mass. -/
private theorem prefix_union_future_lower {k : ℕ}
    {W : Set (List ℕ)} (hW : ∀ w ∈ W, w.length = k ∧ ∀ a ∈ w, 0 < a)
    {B : Set ℝ} (hB : MeasurableSet B) (hBsub : B ⊆ Ioo 0 1) :
    (4 : ℝ≥0∞)⁻¹ * volume (⋃ w : W, cylinder w.val) * volume B ≤
      volume ((⋃ w : W, cylinder w.val) ∩ (gauss^[k]) ⁻¹' B) := by
  have hmeas (w : W) : MeasurableSet (cylinder w.val) :=
    measurable_cylinder (hW w w.property).2
  have hdis : Pairwise (Disjoint on fun w : W => cylinder w.val) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    have hu := (mem_cylinder_iff _ (hW u u.property).2 _).mp hxu
    have hv := (mem_cylinder_iff _ (hW v v.property).2 _).mp hxv
    exact huv (Subtype.ext (matches_eq_of_length hu hv
      ((hW u u.property).1.trans (hW v v.property).1.symm)))
  have hinter (w : W) :
      cylinder w.val ∩ (gauss^[k]) ⁻¹' B = wordBranch w.val '' B := by
    have hiter : ∀ y ∈ Ioo 0 1, gauss^[k] (wordBranch w.val y) = y := by
      intro y hy
      rw [← (hW w w.property).1]
      exact iterate_wordBranch _ (hW w w.property).2 hy
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      change gauss^[k] (wordBranch w.val y) ∈ B at hx
      exact ⟨y, hiter y hy ▸ hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hBsub hy, rfl⟩, by
        change gauss^[k] (wordBranch w.val y) ∈ B
        rw [hiter y (hBsub hy)]
        exact hy⟩
  rw [iUnion_inter, measure_iUnion hdis hmeas,
    measure_iUnion (fun u v h => (hdis h).mono inter_subset_left inter_subset_left)
      (fun w => (hmeas w).inter ((measurable_gauss.iterate k) hB))]
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro w
  rw [hinter w]
  exact cylinder_image_volume_lower (hW w w.property).2 hB hBsub

end PrimeDigitProducts.GaussGeometry

namespace PrimeDigitProducts.GaussGeometry

/-- All earlier raw digits read off from a matching word are fixed throughout
the corresponding cylinder. -/
private theorem matches_digit_at {w : List ℕ} {x : ℝ} (hm : Matches w x) (j : Fin w.length) :
    digit (gauss^[j.val] x) = w[j] := by
  induction w generalizing x with
  | nil => exact Fin.elim0 j
  | cons a w ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact hm.2.1
    · change digit (gauss^[i.val.succ] x) = w[i]
      rw [Function.iterate_succ_apply]
      exact ih hm.2.2 i

/-- Every point whose first \(k+1\) iterates are in the open interval has a
length \(k\) cylinder with a positive digit at each position. -/
private theorem exists_matching_word (x : ℝ) (k : ℕ)
    (hx : ∀ j ≤ k, gauss^[j] x ∈ Ioo 0 1) :
    ∃ w : List ℕ, w.length = k ∧ (∀ a ∈ w, 0 < a) ∧ Matches w x := by
  induction k generalizing x with
  | zero => exact ⟨[], rfl, by simp, hx 0 (Nat.zero_le _)⟩
  | succ k ih =>
    have hx0 : x ∈ Ioo 0 1 := hx 0 (Nat.zero_le _)
    obtain ⟨w, hl, hw, hm⟩ := ih (gauss x) (fun j hj => by
      rw [← Function.iterate_succ_apply]
      exact hx (j + 1) (Nat.succ_le_succ hj))
    refine ⟨digit x :: w, congrArg Nat.succ hl, ?_, hx0, rfl, hm⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact digit_pos ⟨hx0.1, hx0.2.le⟩
    · exact hw a h

end PrimeDigitProducts.GaussGeometry

end


section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace PrimeDigitProducts

private def survivors {Ω : Type*} (E : ℕ → Set Ω) (N k : ℕ) : Set Ω :=
  {x | ∀ j < k, x ∉ E (N + j)}

private theorem survivors_succ {Ω : Type*} (E : ℕ → Set Ω) (N k : ℕ) :
    survivors E N (k + 1) = survivors E N k \ E (N + k) := by
  ext x
  constructor
  · intro h
    exact ⟨fun j hj => h j (hj.trans k.lt_succ_self), h k k.lt_succ_self⟩
  · rintro ⟨h, hk⟩ j hj
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)) with hl | rfl
    · exact h j hl
    · exact hk

/-- A uniform lower bound on the next hit on the set of survivors suffices
for infinitely many hits when the sequence of lower bounds has divergent sum. -/
private theorem ae_frequently_of_avoidance_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω} {p : ℕ → ℝ}
    (hE : ∀ j, MeasurableSet (E j)) (hp : ∀ j, 0 ≤ p j) (hdiv : ¬ Summable p)
    (hstep : ∀ N k, p (N + k) * μ.real {x | ∀ j < k, x ∉ E (N + j)} ≤
      μ.real ({x | ∀ j < k, x ∉ E (N + j)} ∩ E (N + k))) :
    ∀ᵐ x ∂μ, ∃ᶠ j in atTop, x ∈ E j := by
  have htail (N : ℕ) : ∀ᵐ x ∂μ, ∃ j : ℕ, x ∈ E (N + j) := by
    have hbound (k : ℕ) : μ.real (survivors E N k) ≤
        μ.real Set.univ * Real.exp (-∑ j ∈ Finset.range k, p (N + j)) := by
      induction k with
      | zero => simp [survivors]
      | succ k ih =>
        have hadd := measureReal_sdiff_add_inter (μ := μ) (s := survivors E N k) (hE (N + k))
        have hh := hstep N k
        change p (N + k) * μ.real (survivors E N k) ≤
          μ.real (survivors E N k ∩ E (N + k)) at hh
        have he : 1 - p (N + k) ≤ Real.exp (-p (N + k)) := by
          linarith [Real.add_one_le_exp (-p (N + k))]
        rw [Finset.sum_range_succ, neg_add, Real.exp_add]
        calc
          μ.real (survivors E N (k + 1)) ≤ μ.real (survivors E N k) * (1 - p (N + k)) := by
            rw [survivors_succ]
            linarith
          _ ≤ μ.real (survivors E N k) * Real.exp (-p (N + k)) :=
            mul_le_mul_of_nonneg_left he measureReal_nonneg
          _ ≤ _ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
    have hf : ¬ Summable (fun j => p (N + j)) := by
      intro hs
      exact hdiv ((summable_nat_add_iff N).mp (by simpa only [add_comm] using hs))
    have hsum := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j => hp (N + j))).mp hf
    have hlim := (tendsto_const_nhds (x := μ.real Set.univ) (f := atTop)).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum)
    rw [mul_zero] at hlim
    apply ae_iff.mpr
    apply (measureReal_eq_zero_iff (μ := μ)).mp
    apply le_antisymm _ measureReal_nonneg
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun k => ?_
    exact (measureReal_mono (fun x (hx : ¬ ∃ j, x ∈ E (N + j)) =>
      show x ∈ survivors E N k from fun j _ hmem => hx ⟨j, hmem⟩)).trans (hbound k)
  filter_upwards [ae_all_iff.2 htail] with x hx
  apply frequently_atTop.mpr
  intro N
  obtain ⟨j, hj⟩ := hx N
  exact ⟨N + j, Nat.le_add_right _ _, hj⟩

end PrimeDigitProducts

end


section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal

namespace PrimeDigitProducts

private theorem gauss_irrational {x : ℝ} (hx : Irrational x) :
    Irrational (gauss x) := by
  unfold gauss Int.fract
  exact irrational_sub_intCast_iff.mpr (irrational_inv_iff.mpr hx)

private theorem unitLebesgue_ae_iterates_open :
    ∀ᵐ x ∂unitLebesgue, ∀ j : ℕ, gauss^[j] x ∈ Ioo 0 1 := by
  rw [unitLebesgue_eq_irrational_restriction]
  have hmeas : MeasurableSet {x : ℝ | x ∈ Ioo 0 1 ∧ Irrational x} := by
    apply measurableSet_Ioo.inter
    change MeasurableSet (Set.range ((↑) : ℚ → ℝ))ᶜ
    exact (Set.countable_range _).measurableSet.compl
  filter_upwards [ae_restrict_mem (μ := volume) hmeas] with x hx
  have hirr (j : ℕ) : Irrational (gauss^[j] x) := by
    induction j with
    | zero => exact hx.2
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact gauss_irrational ih
  intro j
  cases j with
  | zero => exact hx.1
  | succ j =>
    rw [Function.iterate_succ_apply']
    have h := GaussGeometry.gauss_mem (gauss^[j] x)
    refine ⟨lt_of_le_of_ne h.1 ?_, h.2⟩
    intro hz
    apply hirr (j + 1)
    use 0
    simpa [Function.iterate_succ_apply'] using hz

/-- The stationary location is the start of the product, and the scale for a
zero-based product at index j is evaluated at the sum length j+1. -/
noncomputable def firstProductExceedance (t : ℝ) : Set ℝ :=
  {x ∈ Ioo 0 1 | t < (adjacentProduct 0 x : ℝ)}

private theorem measurable_firstProductExceedance (t : ℝ) :
    MeasurableSet (firstProductExceedance t) :=
  measurableSet_Ioo.inter
    (measurableSet_lt measurable_const ((measurable_of_countable ((↑) : ℕ → ℝ)).comp
      (measurable_adjacentProduct 0)))

private theorem adjacentProduct_zero_iterate (j : ℕ) (x : ℝ) :
    adjacentProduct 0 (gauss^[j] x) = adjacentProduct j x := by
  unfold adjacentProduct selectedDigit
  simp only [zero_add, Function.iterate_zero_apply, ← Function.iterate_add_apply,
    add_comm 1 j]

private theorem adjacentProduct_on_cylinder {w : List ℕ} {x y : ℝ} {i : ℕ}
    (hw : ∀ a ∈ w, 0 < a) (hx : x ∈ GaussGeometry.cylinder w)
    (hy : y ∈ GaussGeometry.cylinder w) (hi : i + 1 < w.length) :
    adjacentProduct i x = adjacentProduct i y := by
  have hx' := (GaussGeometry.mem_cylinder_iff w hw x).mp hx
  have hy' := (GaussGeometry.mem_cylinder_iff w hw y).mp hy
  have h₀ := (GaussGeometry.matches_digit_at hx' ⟨i, by omega⟩).trans
    (GaussGeometry.matches_digit_at hy' ⟨i, by omega⟩).symm
  have h₁ := (GaussGeometry.matches_digit_at hx' ⟨i + 1, hi⟩).trans
    (GaussGeometry.matches_digit_at hy' ⟨i + 1, hi⟩).symm
  change ⌊(gauss^[i] x)⁻¹⌋₊ = ⌊(gauss^[i] y)⁻¹⌋₊ at h₀
  change ⌊(gauss^[i + 1] x)⁻¹⌋₊ = ⌊(gauss^[i + 1] y)⁻¹⌋₊ at h₁
  unfold adjacentProduct selectedDigit
  rw [h₀, h₁]

/-- Divergence of the exact two-digit Lebesgue event masses forces infinitely
many hits along the disjoint even-indexed two-digit blocks. -/
theorem ae_gauss_product_frequently_of_mass_divergence {t : ℕ → ℝ}
    (hdiv : ¬ Summable (fun j => unitLebesgue.real (firstProductExceedance (t j)))) :
    ∀ᵐ x ∂unitLebesgue, ∃ᶠ j in atTop, t j < (adjacentProduct (2 * j) x : ℝ) := by
  let E (j : ℕ) := (gauss^[2 * j]) ⁻¹' firstProductExceedance (t j)
  let p (j : ℕ) := (1 / 4 : ℝ) * unitLebesgue.real (firstProductExceedance (t j))
  have hp (j : ℕ) : 0 ≤ p j := mul_nonneg (by norm_num) measureReal_nonneg
  have hpdiv : ¬ Summable p := by
    intro hs
    apply hdiv
    convert hs.mul_left (4 : ℝ) using 1
    ext j
    dsimp [p]
    ring
  have hm (j : ℕ) : MeasurableSet (E j) :=
    (GaussGeometry.measurable_gauss.iterate _) (measurable_firstProductExceedance _)
  letI : IsFiniteMeasure unitLebesgue :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; norm_num)
  have hstep (N k : ℕ) :
      p (N + k) * unitLebesgue.real {x | ∀ j < k, x ∉ E (N + j)} ≤
        unitLebesgue.real ({x | ∀ j < k, x ∉ E (N + j)} ∩ E (N + k)) := by
    let S : Set ℝ := {x | ∀ j < k, x ∉ E (N + j)}
    let L := 2 * (N + k)
    let B := firstProductExceedance (t (N + k))
    let W : Set (List ℕ) := {w | w.length = L ∧ (∀ a ∈ w, 0 < a) ∧
      ∃ x ∈ GaussGeometry.cylinder w, x ∈ S}
    let U : Set ℝ := ⋃ w : W, GaussGeometry.cylinder w.val
    have hW : ∀ w ∈ W, w.length = L ∧ ∀ a ∈ w, 0 < a :=
      fun _ hw => ⟨hw.1, hw.2.1⟩
    have hu : MeasurableSet U := MeasurableSet.iUnion fun w : W =>
      GaussGeometry.measurable_cylinder (hW w w.property).2
    have hsub : U ⊆ Ioo 0 1 := by
      intro x hx
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := hw
      exact GaussGeometry.wordBranch_mem_open w (hW w w.property).2 hy
    have hae : S =ᵐ[unitLebesgue] U := by
      filter_upwards [unitLebesgue_ae_iterates_open] with x hx
      apply propext
      constructor
      · intro hs
        obtain ⟨w, hl, hw, hmatch⟩ := GaussGeometry.exists_matching_word x L (fun j _ => hx j)
        have hmem := (GaussGeometry.mem_cylinder_iff w hw x).mpr hmatch
        exact Set.mem_iUnion.mpr ⟨⟨w, hl, hw, x, hmem, hs⟩, hmem⟩
      · intro hs j hj
        obtain ⟨w, hmem⟩ := Set.mem_iUnion.mp hs
        obtain ⟨y, hy, hyS⟩ := w.property.2.2
        have hi : 2 * (N + j) + 1 < w.val.length := by
          rw [w.property.1]
          dsimp [L]
          omega
        have hprod := adjacentProduct_on_cylinder w.property.2.1 hmem hy hi
        intro hxt
        apply hyS j hj
        refine ⟨?_, ?_⟩
        · have hy' := (GaussGeometry.mem_cylinder_iff _ w.property.2.1 _).mp hy
          have iterate_mem : ∀ (v : List ℕ) (z : ℝ), GaussGeometry.Matches v z →
              ∀ i ≤ v.length, gauss^[i] z ∈ Ioo 0 1 := by
            intro v
            induction v with
            | nil =>
              intro z hz i hi
              have hz' : i = 0 := Nat.eq_zero_of_le_zero hi
              simpa only [hz', Function.iterate_zero_apply, GaussGeometry.Matches] using hz
            | cons b v ih =>
              intro z hz i hi
              cases i with
              | zero => exact hz.1
              | succ i =>
                rw [Function.iterate_succ_apply]
                exact ih _ hz.2.2 i (Nat.le_of_succ_le_succ hi)
          exact iterate_mem _ _ hy' _ (by omega)
        · change t (N + j) < (adjacentProduct 0 (gauss^[2 * (N + j)] y) : ℝ)
          rw [adjacentProduct_zero_iterate, ← hprod]
          have h := hxt.2
          simpa only [adjacentProduct_zero_iterate] using h
    have haeInter : S ∩ E (N + k) =ᵐ[unitLebesgue] U ∩ E (N + k) :=
      hae.mono fun x hx => by
        change (x ∈ S) = (x ∈ U) at hx
        change (_ ∧ _) = (_ ∧ _)
        rw [hx]
    have hmeasB : MeasurableSet B := measurable_firstProductExceedance _
    have hBsub : B ⊆ Ioo 0 1 := fun _ hx => hx.1
    have hvol := GaussGeometry.prefix_union_future_lower hW hmeasB hBsub
    have hUeq : unitLebesgue U = volume U := by
      rw [unitLebesgue, Measure.restrict_apply hu, inter_eq_left.mpr hsub]
    have hBeq : unitLebesgue B = volume B := by
      rw [unitLebesgue, Measure.restrict_apply hmeasB, inter_eq_left.mpr hBsub]
    have hIeq : unitLebesgue (U ∩ E (N + k)) = volume (U ∩ E (N + k)) := by
      rw [unitLebesgue, Measure.restrict_apply (hu.inter (hm _)),
        inter_eq_left.mpr (inter_subset_left.trans hsub)]
    change p (N + k) * unitLebesgue.real S ≤ unitLebesgue.real (S ∩ E (N + k))
    rw [Measure.real, measure_congr hae, Measure.real, measure_congr haeInter]
    change (1 / 4 : ℝ) * (unitLebesgue B).toReal * (unitLebesgue U).toReal ≤
      (unitLebesgue (U ∩ E (N + k))).toReal
    have hvol' : (4 : ℝ≥0∞)⁻¹ * unitLebesgue U * unitLebesgue B ≤
        unitLebesgue (U ∩ E (N + k)) := by
      rw [hUeq, hBeq, hIeq]
      exact hvol
    have hre := ENNReal.toReal_mono (measure_ne_top _ _) hvol'
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div,
      mul_right_comm] using hre
  have hfreq := ae_frequently_of_avoidance_bound hm hp hpdiv hstep
  filter_upwards [hfreq] with x hx
  exact hx.mono fun j hj => by
    have h := hj.2
    change t j < (adjacentProduct 0 (gauss^[2 * j] x) : ℝ) at h
    simpa only [adjacentProduct_zero_iterate] using h

end PrimeDigitProducts

end
