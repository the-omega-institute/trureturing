/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanFiniteGapMovingDepth
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.DominatedConvergence]
   utility: none
   digest: The quadratic gap-defect coefficient for the resolvent at moving depth. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
import D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A positive expansion of the mixed-rate resolvent gives a common bound for
the normalized finite-gap defect. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth

open Filter MeasureTheory Set
open scoped BigOperators Topology

open D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor nodeFactor_mem)
open D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
  (gapDefect gapDefectMass gapDefect_mul_sq_le gap_defect_mass_properties)

private noncomputable def reciprocalProduct (rates : List ℝ) (s : ℝ) : ℝ :=
  (rates.map fun rate => (1 + s * rate)⁻¹).prod

private noncomputable def positiveRemainder : List ℝ → ℕ → ℝ → ℝ
  | rates, 0, s => reciprocalProduct rates s
  | [], _ + 1, _ => 0
  | rate :: rest, order + 1, s =>
      positiveRemainder rest (order + 1) s + rate * positiveRemainder (rate :: rest) order s
termination_by rates order _ => (order, rates.length)

private theorem reciprocalProduct_nonneg (rates : List ℝ) (s : ℝ)
    (hr : ∀ rate ∈ rates, 0 ≤ rate) (hs : 0 ≤ s) : 0 ≤ reciprocalProduct rates s := by
  induction rates with
  | nil => simp [reciprocalProduct]
  | cons rate rest ih =>
    have hrate := hr rate (List.mem_cons_self ..)
    have hrest : ∀ rate ∈ rest, 0 ≤ rate := fun value hv => hr value (List.mem_cons_of_mem _ hv)
    simp only [reciprocalProduct, List.map_cons, List.prod_cons]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (ih hrest)

private theorem positiveRemainder_nonneg (rates : List ℝ) (hr : ∀ rate ∈ rates, 0 ≤ rate)
    (s : ℝ) (hs : 0 ≤ s) (order : ℕ) : 0 ≤ positiveRemainder rates order s := by
  induction rates generalizing order with
  | nil => cases order <;> simp [positiveRemainder, reciprocalProduct]
  | cons rate rest tail =>
    have hrate := hr rate (List.mem_cons_self ..)
    have hrest : ∀ rate ∈ rest, 0 ≤ rate := fun value hv => hr value (List.mem_cons_of_mem _ hv)
    induction order with
    | zero => rw [positiveRemainder]; exact reciprocalProduct_nonneg _ _ hr hs
    | succ order ih =>
      rw [positiveRemainder]
      exact add_nonneg (tail hrest (order + 1)) (mul_nonneg hrate ih)

private theorem positiveRemainder_difference (rates : List ℝ)
    (hr : ∀ rate ∈ rates, 0 ≤ rate) (s : ℝ) (hs : 0 ≤ s) (order : ℕ) :
    positiveRemainder rates order 0 - positiveRemainder rates order s =
      s * positiveRemainder rates (order + 1) s := by
  induction rates generalizing order with
  | nil => cases order <;> simp [positiveRemainder, reciprocalProduct]
  | cons rate rest tail =>
    have hrate := hr rate (List.mem_cons_self ..)
    have hrest : ∀ rate ∈ rest, 0 ≤ rate := fun value hv => hr value (List.mem_cons_of_mem _ hv)
    induction order with
    | zero =>
      have ht := tail hrest 0
      rw [positiveRemainder, positiveRemainder] at ht
      rw [positiveRemainder, positiveRemainder, positiveRemainder]
      rw [positiveRemainder]
      have hden : (1 + s * rate) ≠ 0 := (by positivity : 0 < 1 + s * rate).ne'
      have hm : reciprocalProduct (rate :: rest) s * (1 + s * rate) =
          reciprocalProduct rest s := by
        simp only [reciprocalProduct, List.map_cons, List.prod_cons]
        field_simp
      have hzero : reciprocalProduct (rate :: rest) 0 = reciprocalProduct rest 0 := by
        simp [reciprocalProduct]
      rw [hzero]
      linarith [hm]
    | succ order ih =>
      have ht := tail hrest (order + 1)
      rw [positiveRemainder, positiveRemainder, positiveRemainder]
      linear_combination ht + rate * ih



private theorem reciprocalProduct_expand (rates : List ℝ)
    (hr : ∀ rate ∈ rates, 0 ≤ rate) (s : ℝ) (hs : 0 ≤ s) (order : ℕ) :
    reciprocalProduct rates s =
      (∑ j ∈ Finset.range order, (-s)^j * positiveRemainder rates j 0) +
        (-s)^order * positiveRemainder rates order s := by
  induction order with
  | zero => simp [positiveRemainder]
  | succ order ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination ih - (-s)^order * positiveRemainder_difference rates hr s hs order

private theorem positiveRemainder_bounds (rates : List ℝ)
    (hr : ∀ rate ∈ rates, 0 ≤ rate) (s : ℝ) (hs : 0 < s) (order : ℕ) :
    0 ≤ positiveRemainder rates (order + 1) s ∧
    positiveRemainder rates (order + 1) s ≤
      min (positiveRemainder rates (order + 1) 0) (positiveRemainder rates order 0 / s) := by
  refine ⟨positiveRemainder_nonneg rates hr s hs.le _, le_min ?_ ?_⟩
  · have h := positiveRemainder_difference rates hr s hs.le (order + 1)
    exact sub_nonneg.mp (h.symm ▸ mul_nonneg hs.le (positiveRemainder_nonneg rates hr s hs.le _))
  · rw [le_div_iff₀ hs, mul_comm, ← positiveRemainder_difference rates hr s hs.le]
    exact sub_le_self _ (positiveRemainder_nonneg rates hr s hs.le _)



private theorem reciprocalProduct_tendsto {α : Type*} {l : Filter α}
    (rates : List (α → ℝ)) (limit : (α → ℝ) → ℝ)
    (hr : ∀ rate ∈ rates, Tendsto rate l (𝓝 (limit rate)))
    (hpos : ∀ rate ∈ rates, 0 ≤ limit rate)
    (z : α → ℝ) (s : ℝ) (hz : Tendsto z l (𝓝 s)) (hs : 0 ≤ s) :
    Tendsto (fun e => reciprocalProduct (rates.map fun rate => rate e) (z e)) l
      (𝓝 (reciprocalProduct (rates.map limit) s)) := by
  induction rates with
  | nil =>
    simpa [reciprocalProduct] using (tendsto_const_nhds (x := (1 : ℝ)) :
      Tendsto (fun _ : α => (1 : ℝ)) l (𝓝 1))
  | cons rate rest ih =>
    have h := (hz.mul (hr rate (List.mem_cons_self ..))).const_add 1
    have hd : 1 + s * limit rate ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hs (hpos rate (List.mem_cons_self ..)))).ne'
    have htail := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    simpa only [reciprocalProduct, List.map_cons, List.prod_cons] using (h.inv₀ hd).mul htail

private theorem positiveRemainder_tendsto {α : Type*} {l : Filter α}
    (rates : List (α → ℝ)) (limit : (α → ℝ) → ℝ)
    (hr : ∀ rate ∈ rates, Tendsto rate l (𝓝 (limit rate)))
    (hpos : ∀ rate ∈ rates, 0 ≤ limit rate)
    (z : α → ℝ) (s : ℝ) (hz : Tendsto z l (𝓝 s)) (hs : 0 ≤ s) (order : ℕ) :
    Tendsto (fun e => positiveRemainder (rates.map fun rate => rate e) order (z e)) l
      (𝓝 (positiveRemainder (rates.map limit) order s)) := by
  induction rates generalizing order with
  | nil =>
    cases order with
    | zero => simpa only [positiveRemainder] using
        reciprocalProduct_tendsto [] limit hr hpos z s hz hs
    | succ n => simpa [positiveRemainder] using (tendsto_const_nhds (x := (0 : ℝ)) :
        Tendsto (fun _ : α => (0 : ℝ)) l (𝓝 0))
  | cons rate rest tail =>
    induction order with
    | zero => simpa only [positiveRemainder] using
        reciprocalProduct_tendsto (rate :: rest) limit hr hpos z s hz hs
    | succ n ih =>
      have h := hr rate (List.mem_cons_self ..)
      have htail := tail (fun r hmem => hr r (.tail _ hmem))
        (fun r hmem => hpos r (.tail _ hmem)) (n + 1)
      simpa only [List.map_cons, positiveRemainder] using htail.add (h.mul ih)

private theorem one_add_sum_le_product {ι : Type*} (t : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    1 + ∑ i ∈ t, f i ≤ ∏ i ∈ t, (1 + f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have ht : 0 ≤ ∑ j ∈ t, f j := Finset.sum_nonneg (fun j _ => hf j)
    have hcross := mul_nonneg (hf i) ht
    calc
      _ ≤ (1 + f i) * (1 + ∑ j ∈ t, f j) := by nlinarith only [hcross]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hf i))

private theorem gapDefect_ge_normalized_mass {L : ℕ} (p : Fin L → ℝ)
    {u : ℝ} (hu : 0 < u) :
    let h := ∑ i, (p i) ^ 2 / u ^ 2
    h / (1 + h) ≤ gapDefect p u := by
  let f (i : Fin L) := (p i) ^ 2 / u ^ 2
  have hf (i : Fin L) : 0 ≤ f i := by dsimp [f]; positivity
  let h := ∑ i, f i
  change h / (1 + h) ≤ gapDefect p u
  have hp : 1 + h ≤ ∏ i, (1 + f i) := one_add_sum_le_product Finset.univ f hf
  have hh : 0 < 1 + h := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun i _ => hf i))
  have hq : nodeFactor p u = (∏ i, (1 + f i))⁻¹ := by
    rw [nodeFactor, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hd : 0 < u ^ 2 + (p i) ^ 2 := by positivity
    have hfu : 0 < 1 + f i := add_pos_of_pos_of_nonneg zero_lt_one (hf i)
    dsimp [f] at hfu ⊢
    field_simp [hu.ne', hd.ne', hfu.ne']
  calc
    h / (1 + h) = 1 - 1 / (1 + h) := by field_simp [hh.ne']; ring
    _ ≤ gapDefect p u := by
      rw [gapDefect, hq, ← one_div]
      exact sub_le_sub_left (one_div_le_one_div_of_le hh hp) 1



private theorem normalizedDefect_tendsto {α : Type*} {l : Filter α} {L : ℕ}
    (p : α → Fin L → ℝ) (hp : ∀ i, Tendsto (fun e => p e i) l (𝓝 0))
    (hS : ∀ᶠ e in l, 0 < ∑ i, (p e i) ^ 2)
    {u : ℝ} (hu : 0 < u)
    (hupper : ∀ q : Fin L → ℝ, gapDefect q u * u ^ 2 ≤ ∑ i, (q i) ^ 2) :
    Tendsto (fun e => gapDefect (p e) u * u ^ 2 / (∑ i, (p e i) ^ 2)) l (𝓝 1) := by
  let S (e : α) := ∑ i, (p e i) ^ 2
  let s := u ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hzero : Tendsto S l (𝓝 0) := by
    simpa [S] using tendsto_finsetSum (Finset.univ : Finset (Fin L))
      (fun i _ => (hp i).pow 2)
  have hlower : Tendsto (fun e => s / (s + S e)) l (𝓝 1) := by
    change Tendsto ((fun _ : α => s) / (fun e => s + S e)) l (𝓝 1)
    simpa [hs.ne'] using
      (tendsto_const_nhds (x := s)).div
        ((tendsto_const_nhds (x := s)).add hzero) (by simpa using hs.ne')
  change Tendsto (fun e => gapDefect (p e) u * s / S e) l (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hS] with e he
    change 0 < S e at he
    have hgap := gapDefect_ge_normalized_mass (p e) hu
    dsimp only at hgap
    rw [← Finset.sum_div] at hgap
    change (S e / s) / (1 + S e / s) ≤ gapDefect (p e) u at hgap
    have hden : 0 < 1 + S e / s := by positivity
    have hsum : 0 < s + S e := add_pos hs he
    have hfrac : (S e / s) / (1 + S e / s) = S e / (s + S e) := by
      field_simp [hs.ne', hsum.ne', hden.ne']
    rw [hfrac] at hgap
    apply (le_div_iff₀ he).2
    calc
      s / (s + S e) * S e = S e / (s + S e) * s := by ring
      _ ≤ gapDefect (p e) u * s := mul_le_mul_of_nonneg_right hgap hs.le
  · filter_upwards [hS] with e he
    exact div_le_one_of_le₀ (hupper (p e)) he.le



private theorem normalizedDefect_integral_tendsto {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {L : ℕ} (p : α → Fin L → ℝ)
    (hp : ∀ i, Tendsto (fun e => p e i) l (𝓝 0))
    (hS : ∀ᶠ e in l, 0 < ∑ i, (p e i) ^ 2)
    (hupper : ∀ (q : Fin L → ℝ) {u : ℝ}, 0 < u → gapDefect q u * u ^ 2 ≤ ∑ i, (q i) ^ 2)
    (kernel : α → ℝ → ℝ) (limit bound : ℝ → ℝ)
    (hmeas : ∀ e, Measurable (kernel e))
    (hb : ∀ᶠ e in l, ∀ u ∈ Ioi (0 : ℝ), kernel e u ∈ Icc 0 (bound u))
    (hi : IntegrableOn bound (Ioi 0))
    (hk : ∀ u ∈ Ioi (0 : ℝ), Tendsto (fun e => kernel e u) l (𝓝 (limit u))) :
    Tendsto (fun e => ∫ u in Ioi (0 : ℝ),
      (gapDefect (p e) u * u ^ 2 / (∑ i, (p e i) ^ 2)) * kernel e u)
      l (𝓝 (∫ u in Ioi (0 : ℝ), limit u)) := by
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hi ?_
  · exact Eventually.of_forall fun e => by
      have hm : Measurable (gapDefect (p e)) := by
        unfold gapDefect nodeFactor
        fun_prop
      exact (((hm.mul (measurable_id.pow_const 2)).div measurable_const).mul
        (hmeas e)).aestronglyMeasurable
  · filter_upwards [hS, hb] with e hs he
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have hz : 0 ≤ gapDefect (p e) u := sub_nonneg.mpr (nodeFactor_mem (p e) u).2
    have ha : 0 ≤ gapDefect (p e) u * u ^ 2 / (∑ i, (p e i) ^ 2) :=
      div_nonneg (mul_nonneg hz (sq_nonneg u)) hs.le
    have ha1 : gapDefect (p e) u * u ^ 2 / (∑ i, (p e i) ^ 2) ≤ 1 :=
      div_le_one_of_le₀ (hupper (p e) (mem_Ioi.mp hu)) hs.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha (he u hu).1)]
    exact (mul_le_of_le_one_left (he u hu).1 ha1).trans (he u hu).2
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    have h := normalizedDefect_tendsto p hp hS (mem_Ioi.mp hu)
      (fun q => hupper q (mem_Ioi.mp hu))
    simpa only [one_mul] using h.mul (hk u hu)

private theorem reciprocalProduct_measurable (rates : List ℝ) :
    Measurable (reciprocalProduct rates) := by
  induction rates with
  | nil => exact measurable_const
  | cons rate rest ih =>
    have hf : Measurable (fun s : ℝ => (1 + s * rate)⁻¹) := by fun_prop
    change Measurable (fun s => (1 + s * rate)⁻¹ * reciprocalProduct rest s)
    exact hf.mul ih

private theorem positiveRemainder_measurable (rates : List ℝ) (order : ℕ) :
    Measurable (positiveRemainder rates order) := by
  induction rates generalizing order with
  | nil =>
    cases order with
    | zero =>
      rw [show positiveRemainder [] 0 = reciprocalProduct [] by
        funext s; rw [positiveRemainder]]
      exact reciprocalProduct_measurable []
    | succ n =>
      rw [show positiveRemainder [] (n + 1) = fun _ => 0 by
        funext s; rw [positiveRemainder]]
      exact measurable_const
  | cons rate rest tail =>
    induction order with
    | zero =>
      rw [show positiveRemainder (rate :: rest) 0 = reciprocalProduct (rate :: rest) by
        funext s; rw [positiveRemainder]]
      exact reciprocalProduct_measurable (rate :: rest)
    | succ n ih =>
      rw [show positiveRemainder (rate :: rest) (n + 1) =
          fun s => positiveRemainder rest (n + 1) s +
            rate * positiveRemainder (rate :: rest) n s by
        funext s; rw [positiveRemainder]]
      exact (tail (n + 1)).add (measurable_const.mul ih)

private noncomputable def depthRates (m : ℕ) (a : ℝ) : List ℝ := 1 :: 1 :: List.replicate m a⁻¹

private theorem depthRates_nonneg (m : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ rate ∈ depthRates m a, 0 ≤ rate := by
  intro rate hrate
  simp only [depthRates, List.mem_cons] at hrate
  rcases hrate with h | h | h
  · rw [h]; exact zero_le_one
  · rw [h]; exact zero_le_one
  · rw [List.eq_of_mem_replicate h]; exact inv_nonneg.mpr ha.le

/-- The positive signed Taylor remainder of the resolvent at depth parameter $a$. -/
noncomputable def depthRemainder (m order : ℕ) (a s : ℝ) : ℝ :=
  (a ^ m)⁻¹ * positiveRemainder (depthRates m a) order s

private theorem depthRemainder_measurable (m order : ℕ) (a : ℝ) :
    Measurable (depthRemainder m order a) := by
  exact measurable_const.mul (positiveRemainder_measurable _ _)

private theorem depthRemainder_tendsto {α : Type*} {l : Filter α}
    (m order : ℕ) (a : α → ℝ) {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 0 < a₀)
    {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun e => depthRemainder m order (a e) s) l (𝓝 (depthRemainder m order a₀ s)) := by
  let rates : List (ℝ → ℝ) := (fun _ => 1) :: (fun _ => 1) :: List.replicate m Inv.inv
  have hmap (b : ℝ) : rates.map (fun f => f b) = depthRates m b := by
    simp [rates, depthRates, List.map_replicate]
  have hfun : ∀ f ∈ rates, Tendsto f (𝓝 a₀) (𝓝 (f a₀)) := by
    intro f hf
    simp only [rates, List.mem_cons] at hf
    rcases hf with h | h | h
    · rw [h]; exact tendsto_const_nhds
    · rw [h]; exact tendsto_const_nhds
    · rw [List.eq_of_mem_replicate h]
      exact tendsto_id.inv₀ ha₀.ne'
  have hsign : ∀ f ∈ rates, 0 ≤ f a₀ := by
    intro f hf
    apply depthRates_nonneg m ha₀
    rw [← hmap]
    exact List.mem_map_of_mem hf
  have hconst : Tendsto (fun _ : ℝ => s) (𝓝 a₀) (𝓝 s) := tendsto_const_nhds
  have h := positiveRemainder_tendsto rates (fun f => f a₀) hfun hsign _ s hconst hs order
  simp only [hmap] at h
  exact ((ha.pow m).inv₀ (pow_ne_zero m ha₀.ne')).mul (h.comp ha)

private theorem depthRemainder_difference (m order : ℕ) {a : ℝ} (ha : 0 < a)
    {s : ℝ} (hs : 0 ≤ s) :
    depthRemainder m order a 0 - depthRemainder m order a s =
      s * depthRemainder m (order + 1) a s := by
  unfold depthRemainder
  linear_combination (a ^ m)⁻¹ * positiveRemainder_difference (depthRates m a)
    (depthRates_nonneg m ha) s hs order

private theorem depthRemainder_bound (m order : ℕ) {a : ℝ} (ha : 0 < a)
    {s : ℝ} (hs : 0 < s) :
    0 ≤ depthRemainder m (order + 1) a s ∧
    depthRemainder m (order + 1) a s ≤
      (depthRemainder m (order + 1) a 0 + depthRemainder m order a 0) / (1 + s) := by
  obtain ⟨h0, hmin⟩ := positiveRemainder_bounds (depthRates m a) (depthRates_nonneg m ha) s hs order
  have hpow : 0 ≤ (a ^ m)⁻¹ := by positivity
  refine ⟨mul_nonneg hpow h0, (le_div_iff₀ (by positivity)).2 ?_⟩
  have hfirst := mul_le_mul_of_nonneg_left ((le_min_iff.mp hmin).1) hpow
  have hsecond := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).1 ((le_min_iff.mp hmin).2)) hpow
  unfold depthRemainder
  nlinarith only [hfirst, hsecond]

private theorem depthMajorant_integrable (c : ℝ) :
    IntegrableOn (fun u : ℝ => c / (1 + u ^ 2)) (Ioi 0) := by
  simp_rw [div_eq_mul_inv]
  exact (integrable_inv_one_add_sq.const_mul _).integrableOn

private theorem integrable_depthRemainder (m order : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => depthRemainder m (order + 1) a (u ^ 2)) (Ioi 0) := by
  refine (depthMajorant_integrable
    (depthRemainder m (order + 1) a 0 + depthRemainder m order a 0)).mono'
    ((depthRemainder_measurable m (order + 1) a).comp (measurable_id.pow_const 2)
      |>.aestronglyMeasurable) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have h := depthRemainder_bound m order ha (by positivity : 0 < u ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

private theorem weightedDepthRemainder_tendsto {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] {L : ℕ} (m order : ℕ) (p : α → Fin L → ℝ)
    (hp : ∀ i, Tendsto (fun e => p e i) l (𝓝 0))
    (hS : ∀ᶠ e in l, 0 < ∑ i, (p e i) ^ 2)
    (hupper : ∀ (q : Fin L → ℝ) {u : ℝ}, 0 < u → gapDefect q u * u ^ 2 ≤ ∑ i, (q i) ^ 2)
    (a : α → ℝ) {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 0 < a₀) :
    Tendsto (fun e => ∫ u in Ioi (0 : ℝ),
      (gapDefect (p e) u * u ^ 2 / (∑ i, (p e i) ^ 2)) *
        depthRemainder m (order + 1) (a e) (u ^ 2))
      l (𝓝 (∫ u in Ioi (0 : ℝ), depthRemainder m (order + 1) a₀ (u ^ 2))) := by
  let c := depthRemainder m (order + 1) a₀ 0 + depthRemainder m order a₀ 0
  have hc : Tendsto (fun e => depthRemainder m (order + 1) (a e) 0 +
      depthRemainder m order (a e) 0) l (𝓝 c) :=
    (depthRemainder_tendsto m (order + 1) a ha ha₀ le_rfl).add
      (depthRemainder_tendsto m order a ha ha₀ le_rfl)
  let bound (u : ℝ) := (c + 1) / (1 + u ^ 2)
  refine normalizedDefect_integral_tendsto p hp hS hupper
    (fun e u => depthRemainder m (order + 1) (a e) (u ^ 2))
    (fun u => depthRemainder m (order + 1) a₀ (u ^ 2)) bound ?_ ?_
    (depthMajorant_integrable _) ?_
  · intro e
    exact (depthRemainder_measurable m (order + 1) (a e)).comp (measurable_id.pow_const 2)
  · filter_upwards [ha.eventually (Ioi_mem_nhds ha₀),
      hc.eventually (Iio_mem_nhds (lt_add_one c))] with e he hce u hu
    have hu0 : 0 < u := hu
    obtain ⟨h0, h1⟩ := depthRemainder_bound m order he (by positivity : 0 < u ^ 2)
    exact ⟨h0, h1.trans (div_le_div_of_nonneg_right hce.le (by positivity))⟩
  · intro u _
    exact depthRemainder_tendsto m (order + 1) a ha ha₀ (sq_nonneg u)

/-- The integral of the signed remainder with no gaps present. -/
noncomputable def depthRemainderMass (m order : ℕ) (a : ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), depthRemainder m order a (u ^ 2)

/-- The same remainder weighted by the finite-gap rational product. -/
noncomputable def depthWeightedMass {L : ℕ} (m order : ℕ) (a : ℝ) (p : Fin L → ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), nodeFactor p u * depthRemainder m order a (u ^ 2)

/-- The difference between the linear gap-mass term and the compensated loss. -/
noncomputable def depthQuadraticDefect {L : ℕ} (m : ℕ) (a : ℝ) (p : Fin L → ℝ) : ℝ :=
  2 * depthRemainder m L a 0 * gapDefectMass p -
    (depthRemainderMass m L a - depthWeightedMass m L a p)

private theorem depthQuadraticDefect_eq_integral (m n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    depthQuadraticDefect m a p = (4 / Real.pi) * ∫ u in Ioi (0 : ℝ),
      gapDefect p u * u ^ 2 * depthRemainder m (n + 2) a (u ^ 2) := by
  let R (u : ℝ) := depthRemainder m (n + 1) a (u ^ 2)
  let C := depthRemainder m (n + 1) a 0
  have hD : IntegrableOn (gapDefect p) (Ioi 0) := (gap_defect_mass_properties n p).1
  have hR : IntegrableOn R (Ioi 0) := integrable_depthRemainder m n ha
  have hQ : IntegrableOn (fun u => nodeFactor p u * R u) (Ioi 0) := by
    refine hR.mono' ?_ ?_
    · have hm : Measurable (nodeFactor p) := by unfold nodeFactor; fun_prop
      exact (hm.mul ((depthRemainder_measurable m (n + 1) a).comp
        (measurable_id.pow_const 2))).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have h0 : 0 ≤ R u := (depthRemainder_bound m n ha (by positivity : 0 < u ^ 2)).1
      have hQ := nodeFactor_mem p u
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hQ.1 h0)]
      exact mul_le_of_le_one_left h0 hQ.2
  unfold depthQuadraticDefect depthRemainderMass depthWeightedMass gapDefectMass
  change 2 * C * ((2 / Real.pi) * ∫ u in Ioi (0 : ℝ), gapDefect p u) -
    ((4 / Real.pi) * (∫ u in Ioi (0 : ℝ), R u) -
      (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), nodeFactor p u * R u) = _
  calc
    _ = (4 / Real.pi) * ((∫ u in Ioi (0 : ℝ), C * gapDefect p u) -
          ((∫ u in Ioi (0 : ℝ), R u) - ∫ u in Ioi (0 : ℝ), nodeFactor p u * R u)) := by
      rw [integral_const_mul]
      ring
    _ = _ := by
      have hdiff : IntegrableOn (fun u => R u - nodeFactor p u * R u) (Ioi 0) :=
        hR.sub hQ
      rw [← integral_sub hR hQ, ← integral_sub (hD.const_mul C) hdiff]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro u hu
      have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
      have h := depthRemainder_difference m (n + 1) ha hu0
      change C - R u = u ^ 2 * depthRemainder m (n + 2) a (u ^ 2) at h
      change C * gapDefect p u - (R u - nodeFactor p u * R u) =
        gapDefect p u * (u ^ 2) * depthRemainder m (n + 2) a (u ^ 2)
      unfold gapDefect
      linear_combination (1 - nodeFactor p u) * h

/-- The quadratic coefficient is the integral of the next positive remainder. -/
theorem finite_gap_quadratic_limit {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated] (m n : ℕ) (p : α → Fin (n + 1) → ℝ)
    (hp : ∀ i, Tendsto (fun e => p e i) l (𝓝 0))
    (hS : ∀ᶠ e in l, 0 < ∑ i, (p e i) ^ 2)
    (a : α → ℝ) {a₀ : ℝ} (ha : Tendsto a l (𝓝 a₀)) (ha₀ : 0 < a₀) :
    Tendsto (fun e => depthQuadraticDefect m (a e) (p e) / (∑ i, (p e i) ^ 2))
      l (𝓝 (depthRemainderMass m (n + 2) a₀)) := by
  have h := weightedDepthRemainder_tendsto m (n + 1) p hp hS
    (fun q _ hu => gapDefect_mul_sq_le q hu) a ha ha₀
  apply (h.const_mul (4 / Real.pi)).congr'
  filter_upwards [ha.eventually (Ioi_mem_nhds ha₀)] with e he
  rw [depthQuadraticDefect_eq_integral m n he]
  simp only [div_eq_mul_inv, mul_assoc]
  rw [← integral_mul_const]
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  ring

/-- The next remainder mass bounds the quadratic error at every fixed depth. -/
theorem finite_gap_quadratic_bound (m n : ℕ) {a : ℝ} (ha : 0 < a)
    (p : Fin (n + 1) → ℝ) :
    0 ≤ depthQuadraticDefect m a p ∧
      depthQuadraticDefect m a p ≤ depthRemainderMass m (n + 2) a * (∑ i, (p i) ^ 2) := by
  let S : ℝ := ∑ i, (p i) ^ 2
  let R (u : ℝ) := depthRemainder m (n + 2) a (u ^ 2)
  let F (u : ℝ) := gapDefect p u * u ^ 2 * R u
  have hR : IntegrableOn R (Ioi 0) := integrable_depthRemainder m (n + 1) ha
  have hB : IntegrableOn (fun u => S * R u) (Ioi 0) := hR.const_mul S
  have hpoint (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : F u ∈ Icc 0 (S * R u) := by
    have hu0 : 0 < u := hu
    have hR0 : 0 ≤ R u := (depthRemainder_bound m (n + 1) ha (by positivity : 0 < u ^ 2)).1
    have hD0 : 0 ≤ gapDefect p u := sub_nonneg.mpr (nodeFactor_mem p u).2
    exact ⟨mul_nonneg (mul_nonneg hD0 (sq_nonneg u)) hR0,
      mul_le_mul_of_nonneg_right (gapDefect_mul_sq_le p hu0) hR0⟩
  have hF : IntegrableOn F (Ioi 0) := by
    refine hB.mono' ?_ ?_
    · have hm : Measurable (gapDefect p) := by unfold gapDefect nodeFactor; fun_prop
      exact ((hm.mul (measurable_id.pow_const 2)).mul
        ((depthRemainder_measurable m (n + 2) a).comp
          (measurable_id.pow_const 2))).aestronglyMeasurable
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint u hu).1]
      exact (hpoint u hu).2
  have hpos : 0 ≤ (4 / Real.pi) := by positivity
  rw [depthQuadraticDefect_eq_integral m n ha, depthRemainderMass]
  change 0 ≤ (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) ∧
    (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), F u) ≤
      (4 / Real.pi) * (∫ u in Ioi (0 : ℝ), R u) * S
  constructor
  · exact mul_nonneg hpos (setIntegral_nonneg measurableSet_Ioi (fun u hu => (hpoint u hu).1))
  · have h := setIntegral_mono_on hF hB measurableSet_Ioi (fun u hu => (hpoint u hu).2)
    rw [integral_const_mul] at h
    calc
      _ ≤ (4 / Real.pi) * (S * ∫ u in Ioi (0 : ℝ), R u) := mul_le_mul_of_nonneg_left h hpos
      _ = _ := by ring

open D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection (smoothFactor)

private theorem depthRemainder_zero_order (m : ℕ) {a : ℝ} (ha : 0 < a)
    {s : ℝ} (hs : 0 ≤ s) : depthRemainder m 0 a s = smoothFactor m a s := by
  have hsum : 0 < a + s := add_pos_of_pos_of_nonneg ha hs
  have hinv : (1 + s * a⁻¹)⁻¹ = a * (a + s)⁻¹ := by
    have hden : 0 < 1 + s * a⁻¹ := by positivity
    field_simp [ha.ne', hsum.ne', hden.ne']
  have hcancel : (a ^ m)⁻¹ * a ^ m = 1 := inv_mul_cancel₀ (pow_ne_zero _ ha.ne')
  simp only [depthRemainder, positiveRemainder, reciprocalProduct, depthRates,
    List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate, mul_one, hinv,
    mul_pow]
  change _ = ((1 + s)⁻¹) ^ 2 * ((a + s)⁻¹) ^ m
  calc
    _ = ((a ^ m)⁻¹ * a ^ m) * (((1 + s)⁻¹) ^ 2 * ((a + s)⁻¹) ^ m) := by ring
    _ = _ := by simp [hcancel]

/-- The remainder is the tail of the Taylor expansion of the two-rate resolvent. -/
theorem depth_remainder_expansion (m order : ℕ) {a : ℝ} (ha : 0 < a) {s : ℝ} (hs : 0 ≤ s) :
    smoothFactor m a s =
      (∑ j ∈ Finset.range order, (-s) ^ j * depthRemainder m j a 0) +
        (-s) ^ order * depthRemainder m order a s := by
  rw [← depthRemainder_zero_order m ha hs]
  unfold depthRemainder
  rw [positiveRemainder]
  rw [reciprocalProduct_expand (depthRates m a) (depthRates_nonneg m ha) s hs order,
    mul_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · ring

end D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
