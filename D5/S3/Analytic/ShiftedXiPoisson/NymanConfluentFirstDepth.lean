/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanConfluentFirstDepth
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Slope]
   utility: none
   digest: Classify first-depth singularities of odd Nyman grids. -/

import D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
import Mathlib.Analysis.Calculus.Deriv.Slope


/-! The leading interpolation coefficient has a finite Hermite limit when
the moving first depth reaches the first fixed depth. Its sign decides
whether the grid becomes singular while the two depths are still distinct. -/

set_option autoImplicit false

open Filter Polynomial Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth

open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples
  (kernel kernel_formula continuousAt_kernel contDiffAt_kernel)
open D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient (fixed_tail_slope)

private def leading (T : Finset ℝ) (t : ℝ) :=
  (Lagrange.interpolate (insert t T) id kernel).coeff T.card

private def gaps (B : Finset ℝ) (x : ℝ) : ℝ := ∏ b ∈ B, (x - b)

private theorem leading_sum (T : Finset ℝ) {t : ℝ} (ht : t ∉ T) :
    leading T t = kernel t / gaps T t +
      ∑ b ∈ T, kernel b / ((b-t) * gaps (T.erase b) b) := by
  let U := insert t T
  have hinj := Function.injective_id.injOn (s := (↑U : Set ℝ))
  have heq := Lagrange.coeff_eq_sum hinj (Lagrange.degree_interpolate_lt kernel hinj)
  have hcard : U.card - 1 = T.card := by
    simp [U, Finset.card_insert_of_notMem ht]
  rw [hcard] at heq
  change (Lagrange.interpolate U id kernel).coeff T.card = _
  have hsum : (∑ i ∈ U, (Lagrange.interpolate U id kernel).eval i /
      ∏ j ∈ U.erase i, (i-j)) = ∑ i ∈ U, kernel i / ∏ j ∈ U.erase i, (i-j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (Lagrange.interpolate U id kernel).eval i = kernel i from
      Lagrange.eval_interpolate_at_node kernel hinj hi]
  change (Lagrange.interpolate U id kernel).coeff T.card =
    ∑ i ∈ U, (Lagrange.interpolate U id kernel).eval i /
      ∏ j ∈ U.erase i, (i-j) at heq
  rw [heq, hsum]
  dsimp [U]
  rw [Finset.sum_insert ht]
  congr 1
  · simp [gaps, ht]
  · apply Finset.sum_congr rfl
    intro b hb
    have hbt : b ≠ t := fun h => ht (h ▸ hb)
    rw [Finset.erase_insert_of_ne hbt.symm, Finset.prod_insert]
    · rfl
    · exact fun hm => ht (Finset.mem_of_mem_erase hm)

private def collisionLimit (B : Finset ℝ) (a : ℝ) :=
  deriv (fun x => kernel x / gaps B x) a +
    ∑ b ∈ B, kernel b / ((b-a)^2 * gaps (B.erase b) b)

private theorem leading_pair (B : Finset ℝ) {a t : ℝ} (ha : a ∉ B)
    (ht : t ∉ B) (hta : t ≠ a) (hat : gaps B t ≠ 0) (hab : gaps B a ≠ 0) :
    leading (insert a B) t =
      ((kernel t / gaps B t) - (kernel a / gaps B a)) / (t-a) +
        ∑ b ∈ B, kernel b / ((b-t) * (b-a) * gaps (B.erase b) b) := by
  have hta' : t ∉ insert a B := by simp [hta, ht]
  rw [leading_sum _ hta', Finset.sum_insert ha, ← add_assoc]
  congr 1
  · rw [show (insert a B).erase a = B by simp [ha]]
    unfold gaps
    rw [Finset.prod_insert ha]
    unfold gaps at hat hab
    field_simp [sub_ne_zero.mpr hta, sub_ne_zero.mpr hta.symm, hat, hab]
    ring
  · apply Finset.sum_congr rfl
    intro b hb
    have hba : b ≠ a := fun h => ha (h ▸ hb)
    rw [Finset.erase_insert_of_ne hba.symm]
    unfold gaps
    rw [Finset.prod_insert (fun hm => ha (Finset.mem_of_mem_erase hm)), mul_assoc]

private theorem gaps_ne {B : Finset ℝ} {x : ℝ} (hx : x ∉ B) :
    gaps B x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hi => sub_ne_zero.mpr fun h => hx (h ▸ hi)

private theorem gaps_differentiable (B : Finset ℝ) (x : ℝ) :
    DifferentiableAt ℝ (gaps B) x := by
  unfold gaps
  fun_prop

private theorem tendsto_collision (B : Finset ℝ) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hB : ∀ x ∈ B, a < x) :
    Tendsto (leading (insert a B)) (𝓝[<] a) (𝓝 (collisionLimit B a)) := by
  have haB : a ∉ B := fun h => (lt_irrefl _ (hB a h))
  let G := fun x => kernel x / gaps B x
  have hdiff : DifferentiableAt ℝ G a :=
    ((contDiffAt_kernel (n := 1) ha).differentiableAt (by norm_num)).div
      (gaps_differentiable B a) (gaps_ne haB)
  have hG : Tendsto (fun t => (G t - G a) / (t-a)) (𝓝[<] a) (𝓝 (deriv G a)) := by
    have hEq : slope G a = fun t => (G t - G a) / (t-a) :=
      funext fun t => slope_def_field G a t
    exact hEq ▸ hdiff.hasDerivAt.tendsto_slope.mono_left (nhdsLT_le_nhdsNE a)
  have hS : Tendsto
      (fun t => ∑ b ∈ B, kernel b / ((b-t) * (b-a) * gaps (B.erase b) b))
      (𝓝[<] a) (𝓝 (∑ b ∈ B, kernel b / ((b-a)^2 * gaps (B.erase b) b))) := by
    apply tendsto_finsetSum
    intro b hb
    have hden : (b-a) * (b-a) * gaps (B.erase b) b ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hB b hb).ne')
        (sub_ne_zero.mpr (hB b hb).ne')) (gaps_ne (by simp))
    have hc : ContinuousAt (fun t : ℝ => (b-t) * (b-a) * gaps (B.erase b) b) a := by
      fun_prop
    have hterm : ContinuousAt
        (fun t : ℝ => kernel b / ((b-t) * (b-a) * gaps (B.erase b) b)) a :=
      continuousAt_const.div hc hden
    simpa only [pow_two] using hterm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio a))
  apply Tendsto.congr' _ (hG.add hS)
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < a)
  have htB : t ∉ B := fun h => (ht.trans (hB t h)).false
  exact (leading_pair B haB htB ht.ne (gaps_ne htB) (gaps_ne haB)).symm

private theorem leading_continuous (T : Finset ℝ) {t : ℝ} (ht : 0 < t)
    (hT : ∀ b ∈ T, t < b) : ContinuousAt (leading T) t := by
  have htT : t ∉ T := fun h => (lt_irrefl _ (hT _ h))
  have hf : ContinuousAt (fun u => kernel u / gaps T u +
      ∑ b ∈ T, kernel b / ((b-u) * gaps (T.erase b) b)) t := by
    apply ((continuousAt_kernel ht).div (gaps_differentiable T t).continuousAt
      (gaps_ne htT)).add
    apply tendsto_finsetSum
    intro b hb
    have hne : (b-t) * gaps (T.erase b) b ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hT b hb).ne') (gaps_ne (by simp))
    have hterm : ContinuousAt (fun u : ℝ => kernel b / ((b-u) * gaps (T.erase b) b)) t :=
      continuousAt_const.div (by fun_prop) hne
    exact hterm.tendsto
  apply hf.congr
  have hnear : ∀ᶠ u in 𝓝 t, ∀ b ∈ T, u < b :=
    (Filter.eventually_all_finset T).2 fun b hb => eventually_lt_nhds (hT b hb)
  filter_upwards [hnear] with u hu
  exact (leading_sum T (fun h => (lt_irrefl _ (hu u h)))).symm

private theorem gaps_zero_pos (T : Finset ℝ) (hEven : Even T.card)
    (hT : ∀ b ∈ T, 0 < b) : 0 < gaps T 0 := by
  rw [gaps]
  simp only [zero_sub]
  rw [show (∏ b ∈ T, -b) = (∏ _ ∈ T, (-1 : ℝ)) * ∏ b ∈ T, b by
    rw [← Finset.prod_mul_distrib]
    simp]
  rw [Finset.prod_const, hEven.neg_pow, one_pow, one_mul]
  exact Finset.prod_pos hT

private theorem leading_positive_near_zero (T : Finset ℝ) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hEven : Even T.card) (hT : ∀ b ∈ T, a ≤ b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < leading T t := by
  let F (t : ℝ) := (1 + Real.sqrt (1-t))^2 / gaps T t +
    t^2 * (∑ b ∈ T, kernel b / ((b-t) * gaps (T.erase b) b))
  have hposB : ∀ b ∈ T, 0 < b := fun b hb => ha.1.trans_le (hT b hb)
  have hq : 0 < gaps T 0 := gaps_zero_pos T hEven hposB
  have hc : ContinuousAt F 0 := by
    apply (ContinuousAt.div (by fun_prop) (gaps_differentiable T 0).continuousAt hq.ne').add
    apply (show ContinuousAt (fun t : ℝ => t^2) 0 by fun_prop).mul
    apply tendsto_finsetSum
    intro b hb
    have hne : (b-0) * gaps (T.erase b) b ≠ 0 := by
      simpa only [sub_zero] using (mul_ne_zero (hposB b hb).ne'
        (gaps_ne (by simp : b ∉ T.erase b)))
    have hterm : ContinuousAt (fun u : ℝ => kernel b / ((b-u) * gaps (T.erase b) b)) 0 :=
      continuousAt_const.div (by fun_prop) hne
    exact hterm.tendsto
  have hF : 0 < F 0 := by
    dsimp [F]
    norm_num
    positivity
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F t :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hF)
  filter_upwards [hp, Ioo_mem_nhdsGT ha.1] with t ht htI
  have hnt : t ∉ T := fun hm => (not_lt_of_ge (hT t hm) htI.2)
  rw [leading_sum T hnt, kernel_formula ⟨htI.1, htI.2.le.trans ha.2.le⟩]
  have ht2 : 0 < t^2 := sq_pos_of_pos htI.1
  apply pos_of_mul_pos_left _ ht2.le
  convert ht using 1
  dsimp [F]
  field_simp [htI.1.ne']

/-- For each odd grid with a fixed tail beginning at an interior depth, the
one-sided confluent coefficient is negative exactly when there is a unique
singular first depth. A nonnegative limit forces positivity at every
admissible first depth. -/
theorem confluent_fixed_tail (B : Finset ℝ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ b ∈ B, a < b ∧ b ≤ 1) (hOdd : Odd ((insert a B).card + 1)) :
    let D (u t : ℝ) :=
      (Lagrange.interpolate (insert t (insert u B)) id kernel).coeff (insert u B).card
    let L := deriv (fun x => kernel x / ∏ b ∈ B, (x-b)) a +
      ∑ b ∈ B, kernel b / ((b-a)^2 * ∏ z ∈ B.erase b, (b-z))
    Tendsto (D a) (𝓝[<] a) (𝓝 L) ∧
      ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ D a t = 0) ↔ L < 0) ∧
      (0 ≤ L → ∀ t ∈ Ioo (0 : ℝ) a, 0 < D a t) := by
  change Tendsto (leading (insert a B)) (𝓝[<] a) (𝓝 (collisionLimit B a)) ∧
    ((∃! t, t ∈ Ioo (0 : ℝ) a ∧ leading (insert a B) t = 0) ↔ collisionLimit B a < 0) ∧
    (0 ≤ collisionLimit B a → ∀ t ∈ Ioo (0 : ℝ) a, 0 < leading (insert a B) t)
  let T := insert a B
  let D := leading T
  let L := collisionLimit B a
  have hT (b : ℝ) (hb : b ∈ T) : a ≤ b ∧ b ≤ 1 := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨le_rfl, ha.2.le⟩
    · exact ⟨(hB b hb).1.le, (hB b hb).2⟩
  have hlim : Tendsto D (𝓝[<] a) (𝓝 L) :=
    tendsto_collision B ha (fun b hb => (hB b hb).1)
  have hsec (t s : ℝ) (ht : 0 < t) (hts : t < s) (hs : s < a) :
      D s - D t ≤ -2 * (s - t) :=
    fixed_tail_slope T hOdd ht hts (hs.le.trans ha.2.le)
      (fun b hb => ⟨hs.trans_le (hT b hb).1, (hT b hb).2⟩)
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) a) : L + 2 * (a-t) ≤ D t := by
    have htend : Tendsto (fun s => D s + 2 * (s-t)) (𝓝[<] a) (𝓝 (L + 2 * (a-t))) :=
      hlim.add <| ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
        : ContinuousAt (fun s : ℝ => (2 : ℝ) * (s-t)) a).tendsto.mono_left nhdsWithin_le_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT ht.2] with s hs
    linarith [hsec t s ht.1 hs.1 hs.2]
  refine ⟨hlim, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ⟨ht, hzero⟩, _⟩
    linarith [hbound t ht, ht.2]
  · intro hL
    have hnegative : ∀ᶠ t in 𝓝[<] a, D t < 0 := hlim.eventually (gt_mem_nhds hL)
    obtain ⟨s, hs, hDs⟩ :=
      (show ∀ᶠ t in 𝓝[<] a, t ∈ Ioo (0 : ℝ) a ∧ D t < 0 from
        (show ∀ᶠ t in 𝓝[<] a, t ∈ Ioo (0 : ℝ) a from Ioo_mem_nhdsLT ha.1).and hnegative).exists
    have hEven : Even T.card := by
      exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOdd)
    have hpositive := leading_positive_near_zero T ha hEven (fun b hb => (hT b hb).1)
    obtain ⟨r, hr, hDr⟩ :=
      (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) s ∧ 0 < D t from
        (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) s from Ioo_mem_nhdsGT hs.1).and hpositive).exists
    have hcont : ContinuousOn D (Icc r s) := by
      intro t ht
      exact (leading_continuous T (hr.1.trans_le ht.1)
        (fun b hb => ht.2.trans_lt (hs.2.trans_le (hT b hb).1))).continuousWithinAt
    obtain ⟨t, ht, hzero⟩ :=
      intermediate_value_Icc' hr.2.le hcont (show 0 ∈ Icc (D s) (D r) from ⟨hDs.le, hDr.le⟩)
    have htI : t ∈ Ioo (0 : ℝ) a := ⟨hr.1.trans_le ht.1, ht.2.trans_lt hs.2⟩
    refine ⟨t, ⟨htI, hzero⟩, ?_⟩
    rintro u ⟨hu, huz⟩
    rcases lt_trichotomy u t with h | h | h
    · have hct := hsec u t hu.1 h htI.2
      exfalso
      linarith
    · exact h
    · have hct := hsec t u htI.1 h hu.2
      exfalso
      linarith
  · intro hL t ht
    linarith [hbound t ht, ht.2]

end D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
