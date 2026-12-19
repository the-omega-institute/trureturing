/- GID: D5/S3/Weil/ZetaTail/TailOrdinateBandGrid
   generality: G
   mirror-B: D5/B/S3/Weil/ZetaTail/TailOrdinateBandGrid
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Weighted dyadic bands select a measurable finite grid from the allowed set. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Construct one finite measurable assignment from logarithmic cells and an outer anchor. -/

namespace D5.S3.Weil.ZetaTail.TailOrdinateBandGrid

open Finset MeasureTheory Set

private theorem log_cell_exists {b d y : ℝ} (hd : 0 < d) (hy : y ∈ Ioc b (2 * b)) :
    ∃ j < ⌈b / d⌉₊,
      y ∈ Ioc (b + (j : ℝ) * d) (min (2 * b) (b + ((j : ℝ) + 1) * d)) := by
  let u := (y - b) / d
  have hu : 0 < u := div_pos (sub_pos.mpr hy.1) hd
  have hmax : u ≤ b / d := by
    apply div_le_div_of_nonneg_right _ hd.le
    linarith [hy.2]
  let n := ⌈u⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr hu
  have hNm : n ≤ ⌈b / d⌉₊ := Nat.ceil_mono hmax
  let j := n - 1
  have hjN : j + 1 = n := Nat.sub_add_cancel (by omega)
  have hj : (j : ℝ) < u := (Nat.lt_ceil).mp (by omega : j < ⌈u⌉₊)
  have hncast : (j : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hjN
  have hjy : (j : ℝ) * d < y - b := (lt_div_iff₀ hd).mp hj
  have hyj : y - b ≤ (n : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil u)
  refine ⟨j, by omega, by linarith, le_min hy.2 ?_⟩
  rw [hncast]
  linarith

variable {α ι : Type*} [MeasurableSpace α]

open Classical in
private theorem choose_from_finite_cells (S : Set α) (anchor : α) (hanchor : anchor ∈ S)
    (cells : ι → Set α) (hCells : ∀ i, MeasurableSet (cells i)) (indices : Finset ι) :
    ∃ (map : α → α) (sites : Finset α), Measurable map ∧
      (∀ a, map a ∈ sites ∧ map a ∈ S) ∧
      sites.card ≤ indices.card + 1 ∧
      (∀ a ∈ S, (∃ i ∈ indices, a ∈ cells i) →
        ∃ i ∈ indices, a ∈ cells i ∧ map a ∈ cells i) ∧
      (∀ a, (∀ i ∈ indices, a ∉ cells i) → map a = anchor) := by
  induction indices using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => anchor, {anchor}, measurable_const, ?_, by simp, ?_, by simp⟩
    · intro a
      simp [hanchor]
    · intro a ha h
      simp at h
  | @insert i indices hi ih =>
    obtain ⟨map, sites, hmap, hval, hCard, hinside, houtside⟩ := ih
    by_cases hex : (S ∩ cells i).Nonempty
    · obtain ⟨v, hvS, hvCell⟩ := hex
      refine ⟨(cells i).piecewise (fun _ => v) map, insert v sites,
        measurable_const.piecewise (hCells i) hmap, ?_, ?_, ?_, ?_⟩
      · intro a
        by_cases ha : a ∈ cells i
        · simp [Set.piecewise_eq_of_mem (cells i) _ _ ha, hvS]
        · rw [Set.piecewise_eq_of_notMem _ _ _ ha]
          exact ⟨Finset.mem_insert_of_mem (hval a).1, (hval a).2⟩
      · rw [Finset.card_insert_of_notMem hi]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · intro a haS hSome
        by_cases ha : a ∈ cells i
        · refine ⟨i, Finset.mem_insert_self _ _, ha, ?_⟩
          simpa [Set.piecewise_eq_of_mem _ _ _ ha] using hvCell
        · obtain ⟨k, hk, hka⟩ := hSome
          have hki : k ≠ i := by rintro rfl; exact ha hka
          obtain ⟨m, hm, ham, hqm⟩ := hinside a haS
            ⟨k, (Finset.mem_insert.mp hk).resolve_left hki, hka⟩
          exact ⟨m, Finset.mem_insert_of_mem hm, ham,
            (Set.piecewise_eq_of_notMem _ _ _ ha).symm ▸ hqm⟩
      · intro a hOut
        rw [Set.piecewise_eq_of_notMem _ _ _ (hOut i (Finset.mem_insert_self _ _))]
        exact houtside a (fun j hj => hOut j (Finset.mem_insert_of_mem hj))
    · refine ⟨map, sites, hmap, hval, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        omega
      · intro a haS hSome
        obtain ⟨k, hk, hka⟩ := hSome
        have hki : k ≠ i := by rintro rfl; exact hex ⟨a, haS, hka⟩
        obtain ⟨m, hm, ham, hqm⟩ := hinside a haS
          ⟨k, (Finset.mem_insert.mp hk).resolve_left hki, hka⟩
        exact ⟨m, Finset.mem_insert_of_mem hm, ham, hqm⟩
      · intro a hOut
        exact houtside a (fun j hj => hOut j (Finset.mem_insert_of_mem hj))

private theorem log_readout_increment {s x y : ℝ} (hs : 0 < s)
    (hx : s ≤ x) (hxy : x ≤ y) :
    0 ≤ (y - s * Real.log y) - (x - s * Real.log x) ∧
      (y - s * Real.log y) - (x - s * Real.log x) ≤ y - x := by
  have hx0 := hs.trans_le hx
  have hy0 := hx0.trans_le hxy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hprod : (Real.log y - Real.log x) * x ≤ y - x := by
    apply (le_div_iff₀ hx0).mp
    convert hlog using 1
    field_simp [hx0.ne']
  have hnonneg : 0 ≤ Real.log y - Real.log x :=
    sub_nonneg.mpr (Real.log_le_log hx0 hxy)
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx hnonneg]
  · linarith [mul_nonneg hs.le hnonneg]

private theorem exp_increment_le {d : ℝ} (hd : 0 ≤ d) (h1 : d ≤ 1) :
    Real.exp d - 1 ≤ 2 * d := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - d by linarith) hd (show 1 - d + d = 1 by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hd]

private theorem readout_exp_log {s u : ℝ} (hu : 1 < u) :
    u / Real.log u ^ s = Real.exp (Real.log u - s * Real.log (Real.log u)) := by
  rw [Real.exp_sub, Real.exp_log (zero_lt_one.trans hu),
    Real.rpow_def_of_pos (Real.log_pos hu), mul_comm s]

private theorem readout_relative_cell {s u v d : ℝ} (hs : 0 < s)
    (hu : s ≤ Real.log u) (hv : s ≤ Real.log v) (hu0 : 0 < u) (hv0 : 0 < v)
    (hd1 : d ≤ 1) (hspan : |Real.log u - Real.log v| ≤ d) :
    |u / Real.log u ^ s - v / Real.log v ^ s| ≤ 2 * d * (u / Real.log u ^ s) := by
  have hu1 : 1 < u := (Real.log_pos_iff hu0.le).mp (hs.trans_le hu)
  have hv1 : 1 < v := (Real.log_pos_iff hv0.le).mp (hs.trans_le hv)
  rw [readout_exp_log hu1, readout_exp_log hv1]
  let x := Real.log u - s * Real.log (Real.log u)
  let y := Real.log v - s * Real.log (Real.log v)
  change |Real.exp x - Real.exp y| ≤ 2 * d * Real.exp x
  have hspan' := abs_le.mp hspan
  have hd := (abs_nonneg _).trans hspan
  have he := exp_increment_le hd hd1
  have hxy : x ≤ y + d ∧ y ≤ x + d := by
    rcases le_total (Real.log u) (Real.log v) with h | h
    · have hinc := log_readout_increment hs hu h
      constructor <;> dsimp [x, y] <;> linarith [hinc.1, hinc.2, hspan'.1]
    · have hinc := log_readout_increment hs hv h
      constructor <;> dsimp [x, y] <;> linarith [hinc.1, hinc.2, hspan'.2]
  have hupper := Real.exp_le_exp.mpr hxy.2
  rw [Real.exp_add] at hupper
  have hlower := Real.exp_le_exp.mpr hxy.1
  rw [Real.exp_add] at hlower
  have hbound : Real.exp d ≤ 1 + 2 * d := by linarith
  have hdpos : 0 ≤ 2 * d := by positivity
  have hE := mul_le_mul_of_nonneg_left hbound (Real.exp_pos x).le
  apply abs_le.mpr
  constructor
  · nlinarith
  · rcases le_total (Real.exp x) (Real.exp y) with h | h
    · have := mul_nonneg hdpos (Real.exp_pos x).le
      linarith
    · have hE' := mul_le_mul_of_nonneg_left hbound (Real.exp_pos y).le
      have hswap := mul_le_mul_of_nonneg_left h hdpos
      nlinarith

private theorem exists_dyadic_band {b y : ℝ} {N : ℕ}
    (hy : y ∈ Ioc b (b * (2 : ℝ) ^ N)) :
    ∃ j < N, y ∈ Ioc (b * (2 : ℝ) ^ j) (2 * (b * (2 : ℝ) ^ j)) := by
  have hex : ∃ k : ℕ, y ≤ b * (2 : ℝ) ^ k := ⟨N, hy.2⟩
  let k := Nat.find hex
  have hkN : k ≤ N := Nat.find_min' hex hy.2
  have hk0 : 0 < k := by
    by_contra! hk
    have h := Nat.find_spec hex
    change y ≤ b * (2 : ℝ) ^ k at h
    rw [show k = 0 by omega, pow_zero, mul_one] at h
    exact hy.1.not_ge h
  let j := k - 1
  have hjk : j + 1 = k := by omega
  refine ⟨j, by omega, lt_of_not_ge (Nat.find_min hex (by omega : j < k)), ?_⟩
  have h := Nat.find_spec hex
  change y ≤ b * (2 : ℝ) ^ k at h
  rw [← hjk, pow_succ, ← mul_assoc, mul_comm _ (2 : ℝ)] at h
  exact h

private theorem log_cell_bounds {b d x v : ℝ} {k : ℕ}
    (hx : x ∈ Ioc (Real.exp (b + (k : ℝ) * d))
      (Real.exp (min (2 * b) (b + ((k : ℝ) + 1) * d))))
    (hv : v ∈ Ioc (Real.exp (b + (k : ℝ) * d))
      (Real.exp (min (2 * b) (b + ((k : ℝ) + 1) * d)))) (hd : 0 < d) :
    0 < x ∧ 0 < v ∧ b < Real.log x ∧ b < Real.log v ∧
      |Real.log x - Real.log v| ≤ d := by
  have hx0 := (Real.exp_pos _).trans hx.1
  have hv0 := (Real.exp_pos _).trans hv.1
  have hxl := (Real.lt_log_iff_exp_lt hx0).mpr hx.1
  have hvl := (Real.lt_log_iff_exp_lt hv0).mpr hv.1
  have hxu := (Real.log_le_iff_le_exp hx0).mpr hx.2
  have hvu := (Real.log_le_iff_le_exp hv0).mpr hv.2
  have hkd := mul_nonneg (Nat.cast_nonneg k) hd.le
  refine ⟨hx0, hv0, by linarith, by linarith, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hvu.trans (min_le_right _ _)]
  · linarith [hxu.trans (min_le_right _ _)]

private theorem integrate_cell_budget {μ : Measure ℝ}
    {N : ℕ} {H T v : ℝ} [IsFiniteMeasure (μ.restrict (Ioi H))] (F Q : ℝ → ℝ) (hF : Measurable F) (hQ : Measurable Q)
    (sites : Finset ℝ) (hsite : ∀ x, Q x ∈ sites)
    (cut width : ℕ → ℝ) (hcut : ∀ j ∈ range N, H ≤ cut j)
    (hwidth : ∀ j ∈ range N, 0 ≤ width j) (hHT : H ≤ T)
    (hFi : IntegrableOn F (Ioi H) μ) (hFpos : ∀ x ∈ Ioi H, 0 ≤ F x)
    (hout : ∀ x ∈ Ioi T, Q x = v)
    (hcell : ∀ᵐ x ∂(μ.restrict (Ioi H)),
      x ≤ T → ∃ j ∈ range N, cut j < x ∧ |F x - F (Q x)| ≤ (2 * width j) * F x) :
    (∫ x in Ioi H, |F x - F (Q x)| ∂μ) ≤
      (∑ j ∈ range N, (2 * width j) * ∫ x in Ioi (cut j), F x ∂μ) +
        ∫ x in Ioi T, |F x - F v| ∂μ := by
  classical
  let ν := μ.restrict (Ioi H)
  let : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (μ.restrict (Ioi H)))
  let g (j : ℕ) : ℝ → ℝ := (Ioi (cut j)).indicator (fun x => (2 * width j) * F x)
  let outer : ℝ → ℝ := (Ioi T).indicator (fun x => |F x - F v|)
  have hg (j : ℕ) (_ : j ∈ range N) : Integrable (g j) ν :=
    (hFi.const_mul _).indicator measurableSet_Ioi
  have houter : Integrable outer ν :=
    ((hFi.sub (integrable_const _)).abs).indicator measurableSet_Ioi
  have hQF : Integrable (F ∘ Q) ν := by
    apply Integrable.of_bound (hF.comp hQ).aestronglyMeasurable (∑ v ∈ sites, |F v|)
    exact ae_of_all _ fun x => by
      rw [Function.comp_apply, Real.norm_eq_abs]
      exact Finset.single_le_sum (fun z _ => abs_nonneg (F z)) (hsite x)
  have hp : ∀ᵐ x ∂ν, |F x - F (Q x)| ≤ (∑ j ∈ range N, g j x) + outer x := by
    filter_upwards [hcell, ae_restrict_mem (μ := μ) (s := Ioi H) measurableSet_Ioi]
      with x hx hxH
    have hgs (j : ℕ) (hj : j ∈ range N) : 0 ≤ g j x := by
      by_cases hc : x ∈ Ioi (cut j)
      · simp only [g, Set.indicator_of_mem hc]
        exact mul_nonneg (mul_nonneg (by norm_num) (hwidth j hj)) (hFpos x hxH)
      · simp only [g, Set.indicator_of_notMem hc, le_refl]
    by_cases hxt : x ≤ T
    · obtain ⟨j, hj, hcx, hcost⟩ := hx hxt
      have hterm : |F x - F (Q x)| ≤ g j x := by
        simpa only [g, Set.indicator_of_mem (show x ∈ Set.Ioi (cut j) from hcx)] using hcost
      have ho : outer x = 0 := Set.indicator_of_notMem (not_lt_of_ge hxt) _
      rw [ho, add_zero]
      exact hterm.trans (Finset.single_le_sum hgs hj)
    · have hxt' : x ∈ Ioi T := lt_of_not_ge hxt
      rw [hout x hxt']
      have ho : outer x = |F x - F v| := Set.indicator_of_mem hxt' _
      rw [ho]
      exact le_add_of_nonneg_left (Finset.sum_nonneg hgs)
  have hsum := integrable_finsetSum (range N) hg
  have hbd := integral_mono_ae (hFi.sub hQF).abs (hsum.add houter) hp
  change (∫ x, |F x - F (Q x)| ∂ν) ≤
    ∫ x, (∑ j ∈ range N, g j x) + outer x ∂ν at hbd
  rw [integral_add hsum houter, integral_finsetSum _ hg] at hbd
  have hRestr (a : ℝ) (ha : H ≤ a) : ν.restrict (Ioi a) = μ.restrict (Ioi a) := by
    dsimp [ν]
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ha)]
  have harg (j : ℕ) (hj : j ∈ range N) :
      (∫ x, g j x ∂ν) = (2 * width j) * ∫ x in Ioi (cut j), F x ∂μ := by
    unfold g
    rw [integral_indicator measurableSet_Ioi, hRestr _ (hcut j hj), integral_const_mul]
  have houtIntegral : (∫ x, outer x ∂ν) = ∫ x in Ioi T, |F x - F v| ∂μ := by
    unfold outer
    rw [integral_indicator measurableSet_Ioi, hRestr _ hHT]
  rw [Finset.sum_congr rfl harg, houtIntegral] at hbd
  exact hbd

open Classical in
/-- The measurable grid for prescribed logarithmic widths is controlled by a
rounded cell count, a weighted sum of band moments, and one outer anchor. -/
theorem construct_ordinate_band_grid {μ : Measure ℝ} {s H A B : ℝ} (N : ℕ) (d : ℕ → ℝ)
    (hs : 2 < s) (hH : 0 < H) (hsH : s ≤ Real.log H)
    (hd : ∀ j < N, 0 < d j ∧ d j ≤ 1)
    (S : Set ℝ) (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hMoment : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      IntegrableOn F (Ioi t) μ ∧ (∫ x in Ioi t, F x ∂μ) ≤ A * Real.log t ^ (2 - s))
    (hAnchor : ∀ t ≥ H, let F := fun x : ℝ => x / Real.log x ^ s
      ∃ v ∈ S ∩ Ioi t, (∫ x in Ioi t, |F x - F v| ∂μ) ≤ B * Real.log t ^ (2 - s)) :
    let b := fun j : ℕ => Real.log H * (2 : ℝ) ^ j
    let F := fun x : ℝ => x / Real.log x ^ s
    ∃ (Q : ℝ → ℝ) (sites : Finset ℝ), Measurable Q ∧
      (∀ x, Q x ∈ sites) ∧ (∀ x ∈ sites, x ∈ S ∩ Ioi H) ∧
      sites.card ≤ (∑ j ∈ range N, ⌈b j / d j⌉₊) + 1 ∧
      (∫ x in Ioi H, |F x - F (Q x)| ∂μ) ≤
        2 * A * (∑ j ∈ range N, d j * b j ^ (2 - s)) + B * b N ^ (2 - s) := by
  dsimp only
  let F := fun x : ℝ => x / Real.log x ^ s
  have hF : Measurable F := by unfold F; fun_prop
  have hH1 : 1 ≤ Real.log H := by linarith
  have hHlog := zero_lt_one.trans_le hH1
  let b (j : ℕ) := Real.log H * (2 : ℝ) ^ j
  let n (j : ℕ) := ⌈b j / d j⌉₊
  let cut (j : ℕ) := Real.exp (b j)
  let T := cut N
  let indices : Finset (Σ _ : ℕ, ℕ) := (range N).sigma (fun j => range (n j))
  let cell (i : Σ _ : ℕ, ℕ) : Set ℝ :=
    Ioc (Real.exp (b i.1 + (i.2 : ℝ) * d i.1))
      (Real.exp (min (2 * b i.1) (b i.1 + ((i.2 : ℝ) + 1) * d i.1)))
  have hCut (j : ℕ) : H ≤ cut j := by
    rw [← Real.exp_log hH]
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_right hHlog.le (one_le_pow₀ (by norm_num)))
  have hLog (j : ℕ) : Real.log (cut j) = b j := Real.log_exp _
  have hb (j : ℕ) : s ≤ b j := by
    rw [← hLog]
    exact hsH.trans (Real.log_le_log hH (hCut j))
  have hbc (j : ℕ) : 2 * b j = b (j + 1) := by simp [b, pow_succ]; ring
  have hEnd {j : ℕ} (hj : j < N) : 2 * b j ≤ b N := by
    rw [hbc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hHlog.le
  obtain ⟨v, hv, hvCost⟩ := hAnchor T (hCut N)
  let allowed := S ∩ Ioi H
  have hvAllowed : v ∈ allowed := ⟨hv.1, (hCut N).trans_lt hv.2⟩
  obtain ⟨Q, sites, hQ, hQval, hCard, hinside, houtside⟩ :=
    choose_from_finite_cells allowed v hvAllowed cell (fun _ => measurableSet_Ioc) indices
  let selected := sites.filter (· ∈ allowed)
  have hSelected x : Q x ∈ selected := Finset.mem_filter.mpr (hQval x)
  have hCount : selected.card ≤ (∑ j ∈ range N, n j) + 1 := by
    have hc : selected.card ≤ indices.card + 1 := (Finset.card_filter_le _ _).trans hCard
    simpa [indices] using hc
  have hOut (x : ℝ) (hx : x ∈ Ioi T) : Q x = v := by
    apply houtside
    intro i hi hxi
    have hj := Finset.mem_range.mp (Finset.mem_sigma.mp hi).1
    exact (not_le_of_gt hx) (hxi.2.trans (Real.exp_le_exp.mpr ((min_le_left _ _).trans (hEnd hj))))
  have hCell : ∀ᵐ x ∂μ.restrict (Ioi H), x ≤ T →
      ∃ j ∈ range N, cut j < x ∧ |F x - F (Q x)| ≤ 2 * d j * F x := by
    filter_upwards [ae_restrict_of_ae hS, ae_restrict_mem (μ := μ) (s := Ioi H) measurableSet_Ioi]
      with x hxS hxH
    intro hxt
    have hx0 := hH.trans hxH
    have hlogx : Real.log x ∈ Ioc (Real.log H) (b N) :=
      ⟨Real.log_lt_log hH hxH, (Real.log_le_iff_le_exp hx0).mpr hxt⟩
    obtain ⟨j, hj, hjx⟩ := exists_dyadic_band hlogx
    obtain ⟨k, hk, hkx⟩ := log_cell_exists (hd j hj).1 hjx
    have hxc : x ∈ cell ⟨j, k⟩ := ⟨(Real.lt_log_iff_exp_lt hx0).mp hkx.1,
      (Real.log_le_iff_le_exp hx0).mp hkx.2⟩
    have hi : (⟨j, k⟩ : Σ _ : ℕ, ℕ) ∈ indices :=
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hk⟩
    obtain ⟨i, hi, hxi, hqi⟩ := hinside x ⟨hxS, hxH⟩ ⟨_, hi, hxc⟩
    have hj' := Finset.mem_range.mp (Finset.mem_sigma.mp hi).1
    obtain ⟨hx0, hq0, hxl, hql, hspan⟩ := log_cell_bounds hxi hqi (hd i.1 hj').1
    exact ⟨i.1, Finset.mem_range.mpr hj', (Real.lt_log_iff_exp_lt hx0).mp hxl,
      readout_relative_cell (by linarith) ((hb i.1).trans hxl.le)
        ((hb i.1).trans hql.le) hx0 hq0 (hd i.1 hj').2 hspan⟩
  have hFpos (x : ℝ) (hx : x ∈ Ioi H) : 0 ≤ F x := by
    have hlt : H < x := hx
    exact div_nonneg (hH.trans hlt).le
      (Real.rpow_nonneg (zero_le_one.trans (hH1.trans (Real.log_le_log hH hlt.le))) _)
  refine ⟨Q, selected, hQ, hSelected,
    fun x hx => (Finset.mem_filter.mp (show x ∈ sites.filter (· ∈ allowed) from hx)).2,
    hCount, ?_⟩
  have hHone : 1 < H := (Real.log_pos_iff hH.le).mp (by linarith)
  have hFH : 0 < F H := div_pos hH (Real.rpow_pos_of_pos (Real.log_pos hHone) _)
  have hConst : Integrable (fun _ : ℝ => F H) (μ.restrict (Ioi H)) := by
    apply (hMoment H le_rfl).1.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem (μ := μ) (s := Ioi H) measurableSet_Ioi] with x hx
    have hlt : H < x := hx
    have hx1 := hHone.trans hlt
    have hLogs := log_readout_increment (show 0 < s by linarith) hsH
      (Real.log_le_log hH hlt.le)
    rw [Real.norm_of_nonneg hFH.le]
    change H / Real.log H ^ s ≤ x / Real.log x ^ s
    rw [readout_exp_log hHone, readout_exp_log hx1]
    exact Real.exp_le_exp.mpr (sub_nonneg.mp hLogs.1)
  let : IsFiniteMeasure (μ.restrict (Ioi H)) :=
    (integrable_const_iff_isFiniteMeasure hFH.ne').mp hConst
  have hbd := integrate_cell_budget F Q hF hQ selected hSelected cut d (fun j _ => hCut j)
    (fun j hj => (hd j (Finset.mem_range.mp hj)).1.le) (hCut N)
    (hMoment H le_rfl).1 hFpos hOut hCell
  have hCentral : (∑ j ∈ range N, (2 * d j) * ∫ x in Ioi (cut j), F x ∂μ) ≤
      2 * A * (∑ j ∈ range N, d j * b j ^ (2 - s)) := by
    calc
      _ ≤ ∑ j ∈ range N, (2 * d j) * (A * b j ^ (2 - s)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hM := (hMoment (cut j) (hCut j)).2
        rw [hLog] at hM
        exact mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num) (hd j (Finset.mem_range.mp hj)).1.le)
      _ = (2 * A) * (∑ j ∈ range N, d j * b j ^ (2 - s)) := by rw [Finset.mul_sum]; congr 1; ext j; ring
  change (∫ x in Ioi T, |F x - F v| ∂μ) ≤ B * Real.log (cut N) ^ (2 - s) at hvCost
  rw [hLog] at hvCost
  exact hbd.trans (add_le_add hCentral hvCost)

end D5.S3.Weil.ZetaTail.TailOrdinateBandGrid
