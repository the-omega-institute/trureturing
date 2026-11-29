/- GID: D5/S3/Observer/Hilbert/NymanGramTailPhase
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanGramTailPhase
   mirror-E: none(waiver:universal-quadrature-bound)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Module]
   utility: none
   digest: Periodic prefix sums give a cubic remainder for omitted Nyman Gram entries. -/

module

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.GCongr
import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Phase-dependent certified bounds for the omitted zero-tail Nyman Gram integral. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanGramTailPhase

open Finset

private theorem abel_bound (n : ℕ) (w g : ℕ → ℝ) (B : ℝ)
    (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i)
    (hg : ∀ j, |∑ i ∈ range j, g i| ≤ B) :
    |∑ i ∈ range (n + 1), w i * g i| ≤ B * w 0 := by
  let G (j : ℕ) := ∑ i ∈ range j, g i
  have hparts : (∑ i ∈ range (n + 1), w i * g i) =
      w n * G (n + 1) + ∑ i ∈ range n, (w i - w (i + 1)) * G (i + 1) := by
    have h := sum_range_by_parts w g (n + 1)
    simp only [Nat.add_sub_cancel, smul_eq_mul] at h
    rw [h, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hv (i : ℕ) : 0 ≤ w i - w (i + 1) :=
    sub_nonneg.mpr (hw (Nat.le_succ i))
  have ht : ∀ m : ℕ, (∑ i ∈ range m, (w i - w (i + 1))) = w 0 - w m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      ring
  rw [hparts]
  calc
    _ ≤ |w n * G (n + 1)| +
        ∑ i ∈ range n, |(w i - w (i + 1)) * G (i + 1)| :=
      (abs_add_le ..).trans (add_le_add le_rfl (abs_sum_le_sum_abs ..))
    _ ≤ w n * B + ∑ i ∈ range n, (w i - w (i + 1)) * B := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hw₀ n)]
        exact mul_le_mul_of_nonneg_left (hg _) (hw₀ n)
      · apply sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hv i)]
        exact mul_le_mul_of_nonneg_left (hg _) (hv i)
    _ = _ := by rw [← sum_mul, ht]; ring

@[expose] def partialSum (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i

private theorem shifted_period_sum (f : ℕ → ℝ) {p : ℕ} (hf : Function.Periodic f p)
    (M : ℕ) : (∑ i ∈ range p, f (M + i)) = partialSum f p := by
  have hleft := sum_range_add f p M
  have hright := sum_range_add f M p
  have hrotate : (∑ i ∈ range M, f (p + i)) = partialSum f M := by
    exact sum_congr rfl fun i _ ↦ by simpa [Nat.add_comm] using hf i
  rw [hrotate, Nat.add_comm p M, hright] at hleft
  change partialSum f M + (∑ i ∈ range p, f (M + i)) =
    partialSum f p + partialSum f M at hleft
  linarith

private theorem prefix_periodic (f : ℕ → ℝ) {p : ℕ} (hf : Function.Periodic f p)
    (hf₀ : partialSum f p = 0) : Function.Periodic (partialSum f) p := by
  intro n
  unfold partialSum at *
  rw [sum_range_add, shifted_period_sum f hf]
  change (∑ i ∈ range n, f i) + (∑ i ∈ range p, f i) = _
  rw [hf₀, add_zero]

private theorem centered_prefix_periodic (f : ℕ → ℝ) {p : ℕ}
    (hp : 0 < p) (hf : Function.Periodic f p) :
    Function.Periodic (partialSum (fun i ↦ f i - partialSum f p / p)) p := by
  apply prefix_periodic
  · intro i
    exact congrArg (fun x : ℝ ↦ x - partialSum f p / p) (hf i)
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
    unfold partialSum
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
    simp

open Filter Topology

private theorem two_step_bound
    (f w : ℕ → ℝ) (mean drift bound firstBound total mass : ℝ)
    (hw₀ : Tendsto w atTop (𝓝 0))
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hweights : HasSum w mass)
    (hweighted : HasSum (fun i ↦ w i * f i) total)
    (hΔ : Antitone (fun i ↦ w i - w (i + 1)))
    (hΔ₀ : ∀ i, 0 ≤ w i - w (i + 1))
    (hS : ∀ m, |partialSum (fun i ↦ f i - mean) m| ≤ firstBound)
    (hT : ∀ m, |partialSum (fun i ↦
      partialSum (fun j ↦ f j - mean) (i + 1) - drift) m| ≤ bound) :
    |total - mean * mass - drift * w 0| ≤ bound * (w 0 - w 1) := by
  let g (i : ℕ) := f i - mean
  let δ (i : ℕ) := w i - w (i + 1)
  let residual (n : ℕ) :=
    partialSum (fun i ↦ w i * f i) (n + 2) -
      mean * partialSum w (n + 2) -
      drift * (w 0 - w (n + 1)) -
      w (n + 1) * partialSum g (n + 2)
  have hbound (n : ℕ) : |residual n| ≤ bound * δ 0 := by
    have hfirst := sum_range_by_parts w g (n + 2)
    rw [show n + 2 - 1 = n + 1 by omega] at hfirst
    simp only [smul_eq_mul] at hfirst
    have hleft : (∑ i ∈ range (n + 2), w i * g i) =
        partialSum (fun i ↦ w i * f i) (n + 2) -
        mean * partialSum w (n + 2) := by
      simp only [g, partialSum, mul_sub, sum_sub_distrib, mul_sum, mul_comm]
    have hright : (∑ i ∈ range (n + 1), δ i *
        (partialSum g (i + 1) - drift)) =
        -(∑ i ∈ range (n + 1), (w (i + 1) - w i) * partialSum g (i + 1)) -
        drift * (w 0 - w (n + 1)) := by
      simp only [mul_sub, sum_sub_distrib]
      congr 1
      · rw [← sum_neg_distrib]
        exact sum_congr rfl fun i _ ↦ by dsimp [δ]; ring
      · rw [← sum_mul, mul_comm, show (∑ i ∈ range (n + 1), δ i) =
            w 0 - w (n + 1) from sum_range_sub' w (n + 1)]
        ring
    have hb := abel_bound n δ (fun i ↦ partialSum g (i + 1) - drift) bound hΔ hΔ₀ hT
    rw [hright] at hb
    have heq : residual n =
        -(∑ i ∈ range (n + 1), (w (i + 1) - w i) * partialSum g (i + 1)) -
        drift * (w 0 - w (n + 1)) := by
      rw [hleft] at hfirst
      change _ = w (n + 1) * partialSum g (n + 2) -
        ∑ i ∈ range (n + 1), (w (i + 1) - w i) * partialSum g (i + 1) at hfirst
      dsimp [residual]
      rw [hfirst]
      ring
    simpa only [heq] using hb
  have hshift := hw₀.comp (tendsto_add_atTop_nat 1)
  have hboundary : Tendsto (fun n ↦ w (n + 1) * partialSum g (n + 2)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n ↦ w (n + 1) * firstBound)
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg (n + 1))]
      exact mul_le_mul_of_nonneg_left (hS _) (hw_nonneg _)
    · simpa using hshift.mul_const firstBound
  have ht : Tendsto residual atTop (𝓝 (total - mean * mass - drift * w 0)) := by
    have hv := hweighted.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    have hm := hweights.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    have hd := (tendsto_const_nhds (x := w 0)).sub hshift
    simpa [residual, partialSum] using ((hv.sub (hm.const_mul mean)).sub
      (hd.const_mul drift)).sub hboundary
  exact le_of_tendsto ht.abs (Eventually.of_forall hbound)

@[expose] noncomputable def periodMax (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  (range (p + 1)).sup' (⟨0, mem_range.mpr (Nat.succ_pos _)⟩) (fun i ↦ |f i|)

private theorem abs_le_periodMax (f : ℕ → ℝ) {p : ℕ} (hp : 0 < p)
    (hf : Function.Periodic f p) (i : ℕ) : |f i| ≤ periodMax f p := by
  rw [← hf.map_mod_nat i]
  exact le_sup' (fun n : ℕ ↦ |f n|) (mem_range.mpr ((Nat.mod_lt _ hp).trans (Nat.lt_succ_self p)))

private noncomputable def reciprocalCellWeight (M i : ℕ) : ℝ :=
  let x : ℝ := (M : ℝ) + i
  1 / (x * (x + 1))

private theorem reciprocalCellWeight_sub {M : ℕ} (hM : 0 < M) (i : ℕ) :
    reciprocalCellWeight M i - reciprocalCellWeight M (i + 1) =
      let x : ℝ := (M : ℝ) + i
      2 / (x * (x + 1) * (x + 2)) := by
  have hx : 0 < (M : ℝ) + i := by positivity
  simp only [reciprocalCellWeight, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem reciprocalCellWeight_sums {M : ℕ} (hM : 0 < M) :
    HasSum (reciprocalCellWeight M) (1 / (M : ℝ)) := by
  have hw (i : ℕ) : 0 ≤ reciprocalCellWeight M i := by
    unfold reciprocalCellWeight
    positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg hw _).mpr
  let r (i : ℕ) : ℝ := 1 / ((M : ℝ) + i)
  have heq (i : ℕ) : reciprocalCellWeight M i = r i - r (i + 1) := by
    have hx : 0 < (M : ℝ) + i := by positivity
    simp only [r, reciprocalCellWeight, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  simp_rw [heq, sum_range_sub']
  have hr : Tendsto r atTop (𝓝 0) := by
    unfold r
    apply tendsto_const_nhds.div_atTop
    simpa [Function.comp_def, Nat.cast_add, add_comm] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat M)
  simpa [r] using (tendsto_const_nhds (x := r 0)).sub hr

private theorem periodic_reciprocalCell_tail {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (f : ℕ → ℝ) (hf : Function.Periodic f p) (hf₀ : ∀ i, 0 ≤ f i)
    (hf₁ : ∀ i, f i ≤ 1) :
    let mean := partialSum f p / p
    let S := partialSum (fun i ↦ f i - mean)
    let drift := partialSum (fun i ↦ S (i + 1)) p / p
    let T := partialSum (fun i ↦ S (i + 1) - drift)
    |(∑' i, reciprocalCellWeight M i * f i) - mean / M -
      drift / ((M : ℝ) * ((M : ℝ) + 1))| ≤
      2 * periodMax T p / ((M : ℝ) * ((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  intro mean S drift T
  let w := reciprocalCellWeight M
  have hS : Function.Periodic S p := centered_prefix_periodic f hp hf
  have hS' : Function.Periodic (fun i ↦ S (i + 1)) p := by
    intro i
    change S (i + p + 1) = S (i + 1)
    simpa only [Nat.add_right_comm i p 1] using hS (i + 1)
  have hT : Function.Periodic T p := centered_prefix_periodic _ hp hS'
  have hw₀ (i : ℕ) : 0 ≤ w i := by
    dsimp [w, reciprocalCellWeight]
    positivity
  have hdelta₀ (i : ℕ) : 0 ≤ w i - w (i + 1) := by
    dsimp [w]
    rw [reciprocalCellWeight_sub hM]
    positivity
  have hdelta : Antitone (fun i ↦ w i - w (i + 1)) := by
    intro i j hij
    dsimp [w]
    rw [reciprocalCellWeight_sub hM, reciprocalCellWeight_sub hM]
    have hc : (i : ℝ) ≤ j := by exact_mod_cast hij
    dsimp
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr
  have hweights := reciprocalCellWeight_sums hM
  have hweighted : Summable (fun i ↦ w i * f i) :=
    hweights.summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw₀ i) (hf₀ i))
      (fun i ↦ mul_le_of_le_one_right (hw₀ i) (hf₁ i))
  have h := two_step_bound f w mean drift (periodMax T p) (periodMax S p)
    (∑' i, w i * f i) (1 / M) hweights.summable.tendsto_atTop_zero hw₀
    hweights hweighted.hasSum hdelta hdelta₀
    (abs_le_periodMax S hp hS) (abs_le_periodMax T hp hT)
  change _ ≤ periodMax T p * (reciprocalCellWeight M 0 - reciprocalCellWeight M (0 + 1)) at h
  rw [reciprocalCellWeight_sub hM] at h
  simpa [w, reciprocalCellWeight, div_eq_mul_inv, mul_left_comm, mul_comm, mul_assoc] using h

open Set MeasureTheory

@[expose] noncomputable def centeredFractional (k : ℕ) (x : ℝ) : ℝ :=
  Int.fract (x⁻¹ / k) - Int.fract x⁻¹ / k

@[expose] noncomputable def residueFraction (k j : ℕ) : ℝ := (j % k : ℕ) / (k : ℝ)

private noncomputable def reciprocalCell (j : ℕ) : Set ℝ :=
  Ioc (((j : ℝ) + 1)⁻¹) ((j : ℝ)⁻¹)

private theorem centeredFractional_on_cell {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    {x : ℝ} (hx : x ∈ reciprocalCell j) :
    centeredFractional k x = residueFraction k j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hx' : 0 < x := (inv_pos.mpr (by positivity : 0 < (j : ℝ) + 1)).trans hx.1
  have hlow : (j : ℝ) ≤ x⁻¹ :=
    (inv_le_inv₀ (inv_pos.mpr hx') hj').mp (by simpa using hx.2)
  have hhigh : x⁻¹ < (j : ℝ) + 1 :=
    (inv_lt_inv₀ (by positivity : 0 < (j : ℝ) + 1) (inv_pos.mpr hx')).mp
      (by simpa using hx.1)
  have hfloor : ⌊x⁻¹⌋ = (j : ℤ) :=
    Int.floor_eq_iff.mpr (by simpa using And.intro hlow hhigh)
  have hdiv : ⌊x⁻¹ / (k : ℝ)⌋ = ((j / k : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, hfloor, Int.natCast_ediv]
  have hmod : ((j % k : ℕ) : ℝ) = (j : ℝ) - (j / k : ℕ) * (k : ℝ) := by
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.mod_add_div j k)
    push_cast at h
    linarith
  unfold centeredFractional residueFraction
  rw [Int.fract, Int.fract, hdiv, hfloor, Int.cast_natCast, Int.cast_natCast, hmod]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

private theorem reciprocalCell_cover {M : ℕ} (hM : 0 < M) :
    (⋃ i : ℕ, reciprocalCell (M + i)) = Ioc 0 ((M : ℝ)⁻¹) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    refine ⟨(inv_pos.mpr (by positivity : 0 < ((M + i : ℕ) : ℝ) + 1)).trans hi.1, ?_⟩
    exact hi.2.trans ((inv_le_inv₀ (by positivity : 0 < ((M + i : ℕ) : ℝ)) hM').mpr
      (by exact_mod_cast Nat.le_add_right M i))
  · intro hx
    let j := ⌊x⁻¹⌋₊
    have hxin : 0 < x⁻¹ := inv_pos.mpr hx.1
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hMle : (M : ℝ) ≤ x⁻¹ :=
      (inv_le_inv₀ hxin hM').mp (by simpa using hx.2)
    have hMj : M ≤ j := (Nat.le_floor_iff hxin.le).mpr hMle
    have hj : 0 < j := hM.trans_le hMj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hlo : (j : ℝ) ≤ x⁻¹ := Nat.floor_le hxin.le
    have hhi : x⁻¹ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcell : x ∈ reciprocalCell j := by
      constructor
      · exact (inv_lt_inv₀ (by positivity : 0 < (j : ℝ) + 1) hxin).mpr hhi |>.trans_eq
          (inv_inv x)
      · simpa using (inv_le_inv₀ hxin hj').mpr hlo
    exact mem_iUnion.mpr ⟨j - M, by simpa [Nat.add_comm M, Nat.sub_add_cancel hMj] using hcell⟩

private theorem reciprocalCell_disjoint {M : ℕ} (hM : 0 < M) :
    Pairwise (fun i j : ℕ ↦ Disjoint (reciprocalCell (M + i)) (reciprocalCell (M + j))) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this (Ne.symm hij) (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hij))).symm
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hle : (M + i : ℕ) + 1 ≤ M + j := by omega
  have hle' : ((M + i : ℕ) : ℝ) + 1 ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast hle
  have hInv := (inv_le_inv₀ (by positivity : 0 < ((M + j : ℕ) : ℝ))
    (by positivity : 0 < ((M + i : ℕ) : ℝ) + 1)).mpr hle'
  exact (not_lt_of_ge (hxj.2.trans hInv)) hxi.1

private theorem gram_integral_as_series {M k l : ℕ} (hM : 0 < M) (hk : 0 < k) (hl : 0 < l) :
    (∫ x in Ioc (0 : ℝ) ((M : ℝ)⁻¹), centeredFractional k x * centeredFractional l x) =
      ∑' i, reciprocalCellWeight M i * (residueFraction k (M + i) * residueFraction l (M + i)) := by
  let F (x : ℝ) := centeredFractional k x * centeredFractional l x
  have hf (r : ℕ) : Measurable (centeredFractional r) := by
    unfold centeredFractional
    exact (measurable_fract.comp (measurable_id.inv.div_const _)).sub
      ((measurable_fract.comp measurable_id.inv).div_const _)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hb (r : ℕ) (hr : (1 : ℝ) ≤ r) (x : ℝ) : |centeredFractional r x| ≤ 2 := by
    have hdiv : Int.fract x⁻¹ / (r : ℝ) ≤ 1 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith [Int.fract_lt_one x⁻¹])
    have hn : 0 ≤ Int.fract x⁻¹ / (r : ℝ) := div_nonneg (Int.fract_nonneg _) (by linarith)
    unfold centeredFractional
    exact abs_le.mpr ⟨by linarith [Int.fract_nonneg (x⁻¹ / (r : ℝ))],
      by linarith [Int.fract_lt_one (x⁻¹ / (r : ℝ))]⟩
  have hint : IntegrableOn F (Ioc (0 : ℝ) ((M : ℝ)⁻¹)) := by
    apply Measure.integrableOn_of_bounded (M := 4) measure_Ioc_lt_top.ne
      ((hf k).mul (hf l)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    change |centeredFractional k x * centeredFractional l x| ≤ (4 : ℝ)
    rw [abs_mul]
    calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul (hb k hk' x) (hb l hl' x) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  change (∫ x in Ioc (0 : ℝ) ((M : ℝ)⁻¹), F x) = _
  rw [← reciprocalCell_cover hM] at hint ⊢
  rw [integral_iUnion (s := fun i : ℕ ↦ reciprocalCell (M + i))
    (fun _ ↦ measurableSet_Ioc) (reciprocalCell_disjoint hM) hint]
  apply tsum_congr
  intro i
  have hj : 0 < M + i := hM.trans_le (Nat.le_add_right M i)
  rw [setIntegral_congr_fun (s := reciprocalCell (M + i)) measurableSet_Ioc
    (f := F) (g := fun _ ↦ residueFraction k (M + i) * residueFraction l (M + i))
    (fun x hx ↦ by
      unfold F
      rw [centeredFractional_on_cell hk hj hx, centeredFractional_on_cell hl hj hx])]
  rw [setIntegral_const]
  have hmass : volume.real (reciprocalCell (M + i)) = reciprocalCellWeight M i := by
    simp only [Measure.real, reciprocalCell, Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr
      ((inv_le_inv₀ (by positivity : 0 < ((M + i : ℕ) : ℝ) + 1)
        (by positivity : 0 < ((M + i : ℕ) : ℝ))).mpr (by linarith)))]
    simp only [reciprocalCellWeight, Nat.cast_add]
    field_simp
    ring
  rw [hmass, smul_eq_mul]

private theorem residueFraction_nonneg (k j : ℕ) : 0 ≤ residueFraction k j := by
  unfold residueFraction
  positivity

private theorem residueFraction_le_one {k : ℕ} (hk : 0 < k) (j : ℕ) :
    residueFraction k j ≤ 1 := by
  unfold residueFraction
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply (div_le_one hk').mpr
  exact_mod_cast (Nat.mod_lt j hk).le

@[expose] noncomputable def omittedGram (M k l : ℕ) : ℝ :=
  ∫ x in Ioc (0 : ℝ) ((M : ℝ)⁻¹), centeredFractional k x * centeredFractional l x

@[expose] noncomputable def phaseEstimate (M k l : ℕ) : ℝ × ℝ :=
    let p := k.lcm l
    let profile := fun j ↦ residueFraction k j * residueFraction l j
    let mean := partialSum profile p / p
    let S := partialSum (fun i ↦ profile (M + i) - mean)
    let drift := partialSum (fun i ↦ S (i + 1)) p / p
    let E := periodMax (partialSum (fun i ↦ S (i + 1) - drift)) p
    (mean / M + drift / ((M : ℝ) * ((M : ℝ) + 1)),
      2 * E / ((M : ℝ) * ((M : ℝ) + 1) * ((M : ℝ) + 2)))

/-- The omitted Gram entry differs from the phase correction by a cubic remainder. -/
theorem actual_gram_tail_bound (M k l : ℕ) (hM : 0 < M) (hk : 0 < k) (hl : 0 < l) :
    |omittedGram M k l - (phaseEstimate M k l).1| ≤ (phaseEstimate M k l).2 := by
  dsimp only [omittedGram, phaseEstimate, Prod.fst, Prod.snd]
  rw [← sub_sub]
  generalize hp_eq : k.lcm l = p
  let profile (j : ℕ) := residueFraction k j * residueFraction l j
  let mean := partialSum profile p / p
  let S := partialSum (fun i ↦ profile (M + i) - mean)
  let drift := partialSum (fun i ↦ S (i + 1)) p / p
  have hp : 0 < p := hp_eq ▸ Nat.lcm_pos hk hl
  have hprofile : Function.Periodic profile p := by
    intro j
    have hmod (r : ℕ) (hr : r ∣ p) : (j + p) % r = j % r := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hr, Nat.add_zero, Nat.mod_mod]
    simp only [profile, residueFraction, hmod k (hp_eq ▸ Nat.dvd_lcm_left k l),
      hmod l (hp_eq ▸ Nat.dvd_lcm_right k l)]
  let f (i : ℕ) := profile (M + i)
  have hf : Function.Periodic f p := by
    intro i
    simpa only [f, Nat.add_assoc] using hprofile (M + i)
  have hf₀ (i : ℕ) : 0 ≤ f i :=
    mul_nonneg (residueFraction_nonneg _ _) (residueFraction_nonneg _ _)
  have hf₁ (i : ℕ) : f i ≤ 1 := by
    simpa only [f, profile, one_mul] using
      mul_le_mul (residueFraction_le_one hk (M + i)) (residueFraction_le_one hl (M + i))
        (residueFraction_nonneg _ _) zero_le_one
  have hmean : partialSum f p / p = mean := by
    dsimp only [mean]
    congr 1
    exact shifted_period_sum profile hprofile M
  rw [gram_integral_as_series hM hk hl]
  have h := periodic_reciprocalCell_tail hp hM f hf hf₀ hf₁
  dsimp only at h
  rw [hmean] at h
  exact h


end D5.S3.Observer.Hilbert.NymanGramTailPhase
