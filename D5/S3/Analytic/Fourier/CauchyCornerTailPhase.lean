/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailPhase
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact open cyclic phase range of the physical half-line Cauchy tail. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact cyclic phase range of the half-line Cauchy tail -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace D5.S3.Analytic.Fourier.CauchyCornerTailPhase

private def edge (b s x y : ℝ) : ℝ :=
  Real.arctan (b / (s + x)) - Real.arctan (b / (s + y))

private theorem edge_eq_arctan {b s x y : ℝ} (hb : 0 < b)
    (hx : 0 < s + x) (hy : 0 < s + y) :
    edge b s x y = Real.arctan (b * (y - x) / (b ^ 2 + (s + x) * (s + y))) := by
  have hp : b / (s + x) * -(b / (s + y)) < 1 :=
    (mul_neg_of_pos_of_neg (div_pos hb hx) (neg_neg_of_pos (div_pos hb hy))).trans
      zero_lt_one
  have hden : 0 < b ^ 2 + (s + x) * (s + y) :=
    add_pos_of_nonneg_of_pos (sq_nonneg b) (mul_pos hx hy)
  have hden' : 0 < 1 - b / (s + x) * -(b / (s + y)) :=
    sub_pos.mpr hp
  have hadd := Real.arctan_add hp
  rw [Real.arctan_neg, ← sub_eq_add_neg] at hadd
  unfold edge
  rw [hadd]
  congr 1
  apply (div_eq_div_iff hden'.ne' hden.ne').mpr
  field_simp [hx.ne', hy.ne']
  ring

private theorem edge_pos_lt {b N s x y : ℝ} (hb : 0 < b) (hx : 0 < N + x)
    (hxy : x < y) (hs : N < s) :
    0 < edge b s x y ∧ edge b s x y < edge b N x y := by
  have hy : 0 < N + y := by linarith
  have hsx : 0 < s + x := by linarith
  have hsy : 0 < s + y := by linarith
  have hn := mul_pos hb (sub_pos.mpr hxy)
  rw [edge_eq_arctan hb hsx hsy, edge_eq_arctan hb hx hy]
  refine ⟨Real.arctan_pos.mpr (div_pos hn (by positivity)), Real.arctan_strictMono ?_⟩
  apply div_lt_div_of_pos_left hn (by positivity)
  exact add_lt_add_right ((mul_lt_mul_of_pos_right (by linarith : N + x < s + x) hy).trans
    (mul_lt_mul_of_pos_left (by linarith : N + y < s + y) hsx)) _

private theorem sum_edge_const {k : ℕ} (b s : ℝ) (u : Fin k → ℝ) :
    (∑ i, edge b s (u i) (u (finRotate k i))) = 0 := by
  simp only [edge, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp (finRotate k) (fun i => Real.arctan (b / (s + u i))), sub_self]

private theorem balanced_variation {k : ℕ} (F E : Fin k → ℝ) {R : ℝ}
    (hF : (∑ i, F i) = 0) (hR : 0 < R) (hk : 2 ≤ k)
    (hbound : ∀ i, F i ≤ R ∧ -F i ≤ R)
    (hE : ∀ i, (F i = 0 ∧ E i = 0) ∨ (min 0 (F i) < E i ∧ E i < max 0 (F i))) :
    -((k / 2 : ℕ) : ℝ) * R < ∑ i, E i ∧ (∑ i, E i) < ((k / 2 : ℕ) : ℝ) * R := by
  classical
  by_cases hzero : ∀ i, E i = 0
  · have hq : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k / 2 by omega)
    refine ⟨?_, ?_⟩ <;> simp [hzero, neg_mul, mul_pos hq hR]
  push Not at hzero
  obtain ⟨j, hj⟩ := hzero
  let P := Finset.univ.filter fun i => 0 < F i
  let M := Finset.univ.filter fun i => F i < 0
  let T := ∑ i, max 0 (F i)
  have hneg : (∑ i, min 0 (F i)) = -T := by
    have hsum : (∑ i, min 0 (F i)) + T = ∑ i, F i := by
      rw [show T = ∑ i, max 0 (F i) by rfl, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp
    linarith
  have hTP : T = ∑ i ∈ P, F i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : 0 < F i
      · simp [hi, max_eq_right hi.le]
      · simp [hi, max_eq_left (le_of_not_gt hi)]
  have hTM : T = ∑ i ∈ M, -F i := by
    rw [← neg_neg T, ← hneg, ← Finset.sum_neg_distrib, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : F i < 0
      · simp [hi, min_eq_right hi.le]
      · simp [hi, min_eq_left (le_of_not_gt hi)]
  have hP : T ≤ (P.card : ℝ) * R := by
    rw [hTP]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ P) => (hbound i).1)
  have hM : T ≤ (M.card : ℝ) * R := by
    rw [hTM]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ M) => (hbound i).2)
  have hdis : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro i hi hm
    exact (Finset.mem_filter.mp hm).2.not_gt (Finset.mem_filter.mp hi).2
  have hcard : P.card + M.card ≤ k := by
    rw [← Finset.card_union_of_disjoint hdis]
    exact (P ∪ M).card_le_univ.trans_eq (Fintype.card_fin k)
  have hT : T ≤ ((k / 2 : ℕ) : ℝ) * R := by
    have hsmall : P.card ≤ k / 2 ∨ M.card ≤ k / 2 := by omega
    rcases hsmall with h | h
    · exact hP.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hR.le)
    · exact hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hR.le)
  have hle (i : Fin k) : min 0 (F i) ≤ E i ∧ E i ≤ max 0 (F i) := by
    rcases hE i with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [h, h']
    · exact ⟨h.le, h'.le⟩
  have hj' := (hE j).resolve_left (fun h => hj h.2)
  have hlo : (∑ i, min 0 (F i)) < ∑ i, E i :=
    Finset.sum_lt_sum (fun i _ => (hle i).1) ⟨j, Finset.mem_univ j, hj'.1⟩
  have hhi : (∑ i, E i) < T :=
    Finset.sum_lt_sum (fun i _ => (hle i).2) ⟨j, Finset.mem_univ j, hj'.2⟩
  rw [hneg] at hlo
  exact ⟨by linarith, hhi.trans_le hT⟩

private def selected {k : ℕ} (i : Fin k) : Prop :=
  i.val % 2 = 0 ∧ i.val + 1 < k

private instance {k : ℕ} (i : Fin k) : Decidable (selected i) :=
  inferInstanceAs (Decidable (i.val % 2 = 0 ∧ i.val + 1 < k))

private def alternatingOutput {k : ℕ} (x y : ℝ) (i : Fin k) : ℝ :=
  if i.val % 2 = 0 then x else y

private def alternatingInput {k : ℕ} (L H : ℝ) (i : Fin k) : ℝ :=
  if selected i then L else H

private theorem selected_card (k : ℕ) :
    (Finset.univ.filter (selected (k := k))).card = k / 2 := by
  let evenIndex : Fin (k / 2) ↪ Fin k :=
    ⟨fun j => ⟨2 * j.val, by have := j.isLt; omega⟩, by
      intro i j h
      apply Fin.ext
      have hv := congrArg Fin.val h
      change 2 * i.val = 2 * j.val at hv
      omega⟩
  have hmap : Finset.univ.map evenIndex = Finset.univ.filter selected := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, selected]
    constructor
    · rintro ⟨j, rfl⟩
      change (2 * j.val) % 2 = 0 ∧ 2 * j.val + 1 < k
      have := j.isLt
      omega
    · rintro ⟨heven, hnext⟩
      refine ⟨⟨i.val / 2, by omega⟩, Fin.ext ?_⟩
      change 2 * (i.val / 2) = i.val
      omega
  rw [← hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem alternating_sum (k : ℕ) (b x y L H : ℝ) :
    (∑ i : Fin k, edge b (alternatingInput L H i)
      (alternatingOutput x y i) (alternatingOutput x y (finRotate k i))) =
        ((k / 2 : ℕ) : ℝ) * (edge b L x y - edge b H x y) := by
  classical
  let u : Fin k → ℝ := alternatingOutput x y
  have hsum :
      (∑ i : Fin k, (edge b (alternatingInput L H i) (u i) (u (finRotate k i)) -
        edge b H (u i) (u (finRotate k i)))) =
          ∑ i ∈ Finset.univ.filter (selected (k := k)), (edge b L x y - edge b H x y) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : selected i
    · have hi' : i.val % 2 = 0 ∧ i.val + 1 < k := hi
      have hrot : (finRotate k i).val = i.val + 1 := by
        let := i.neZero
        rw [finRotate_apply, Fin.val_add]
        change (i.val + 1 % k) % k = i.val + 1
        rw [Nat.mod_eq_of_lt (show 1 < k by omega), Nat.mod_eq_of_lt hi'.2]
      have hodd : (finRotate k i).val % 2 ≠ 0 := by omega
      simp only [alternatingInput, hi, ite_true, u, alternatingOutput, hi'.1, hodd, ite_false]
    · simp [alternatingInput, hi]
  rw [Finset.sum_sub_distrib, sum_edge_const, sub_zero, Finset.sum_const, selected_card,
    nsmul_eq_mul] at hsum
  exact hsum

private def chart (b N w r : ℝ) : ℝ :=
  Real.arctan (b * r / (N + w * r))

private theorem chart_eq {b N w r : ℝ} (hr : 0 < r) (hN : 0 < N) (hw : 0 ≤ w) :
    chart b N w r = Real.arctan (b / (N / r + w)) := by
  have hd : 0 < N + w * r := add_pos_of_pos_of_nonneg hN (mul_nonneg hw hr.le)
  have hd' : 0 < N / r + w := add_pos_of_pos_of_nonneg (div_pos hN hr) hw
  unfold chart
  congr 1
  apply (div_eq_div_iff hd.ne' hd'.ne').mpr
  field_simp [hr.ne']

private theorem continuousOn_chart (b N : ℝ) (hN : 0 < N) {w r : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) (hr : ContinuousOn r (Set.Icc 0 1))
    (hw₀ : ∀ t ∈ Set.Icc 0 1, 0 ≤ w t) (hr₀ : ∀ t ∈ Set.Icc 0 1, 0 ≤ r t) :
    ContinuousOn (fun t => chart b N (w t) (r t)) (Set.Icc 0 1) :=
  Real.continuous_arctan.comp_continuousOn <|
    (continuousOn_const.mul hr).div (continuousOn_const.add (hw.mul hr)) fun t ht =>
      (add_pos_of_pos_of_nonneg hN (mul_nonneg (hw₀ t ht) (hr₀ t ht))).ne'

private theorem arctan_recip_lt {b h h' : ℝ} (hb : 0 < b) (hh : 0 < h) (hlt : h < h') :
    Real.arctan (b / h') < Real.arctan (b / h) :=
  Real.arctan_strictMono (div_lt_div_of_pos_left hb hh hlt)

/-- The physical half-line support realizes exactly the open cyclic phase interval
with radius equal to the natural half-degree times the endpoint arctangent difference. -/
theorem cauchy_corner_tail_phase_range (m N : ℝ) (k : ℕ) (b : ℝ)
    (hm : 0 < m) (hN : 0 < N) (hb : 0 < b) (hk : 2 ≤ k) (z : ℝ) :
    (∃ p : (Fin k → ℝ) × (Fin k → ℝ),
      (∀ i, 0 < p.1 i ∧ p.1 i < m) ∧ (∀ i, N < p.2 i) ∧
        (∑ i, (Real.arctan (b / (p.2 i + p.1 i)) -
          Real.arctan (b / (p.2 i + p.1 (finRotate k i))))) = z) ↔
      -((k / 2 : ℕ) : ℝ) * (Real.arctan (b / N) - Real.arctan (b / (N + m))) < z ∧
      z < ((k / 2 : ℕ) : ℝ) * (Real.arctan (b / N) - Real.arctan (b / (N + m))) := by
  let R := Real.arctan (b / N) - Real.arctan (b / (N + m))
  let q : ℝ := ((k / 2 : ℕ) : ℝ)
  have hR : 0 < R := sub_pos.mpr (arctan_recip_lt hb hN (by linarith))
  constructor
  · rintro ⟨⟨u, v⟩, hu, hv, hz⟩
    let F := fun i : Fin k => edge b N (u i) (u (finRotate k i))
    let E := fun i : Fin k => edge b (v i) (u i) (u (finRotate k i))
    change (∑ i, E i) = z at hz
    rw [← hz]
    apply balanced_variation F E (sum_edge_const b N u) hR hk
    · intro i
      have hends (j : Fin k) :
          Real.arctan (b / (N + m)) ≤ Real.arctan (b / (N + u j)) ∧
          Real.arctan (b / (N + u j)) ≤ Real.arctan (b / N) :=
        ⟨(arctan_recip_lt hb (by linarith [(hu j).1]) (by linarith [(hu j).2])).le,
          (arctan_recip_lt hb hN (by linarith [(hu j).1])).le⟩
      dsimp [F, edge, R]
      constructor <;> linarith [(hends i).1, (hends i).2,
        (hends (finRotate k i)).1, (hends (finRotate k i)).2]
    · intro i
      rcases lt_trichotomy (u i) (u (finRotate k i)) with hlt | heq | hgt
      · obtain ⟨he, hef⟩ := edge_pos_lt hb (by linarith [(hu i).1]) hlt (hv i)
        change 0 < E i at he
        change E i < F i at hef
        have hf := he.trans hef
        exact Or.inr ⟨by rwa [min_eq_left hf.le], by rwa [max_eq_right hf.le]⟩
      · exact Or.inl (by simp [F, E, edge, heq])
      · obtain ⟨he, hef⟩ := edge_pos_lt hb (by linarith [(hu (finRotate k i)).1]) hgt (hv i)
        have he' : E i < 0 := by dsimp [E, edge]; unfold edge at he; linarith
        have hef' : F i < E i := by dsimp [F, E, edge]; unfold edge at hef; linarith
        have hf := hef'.trans he'
        exact Or.inr ⟨by rwa [min_eq_right hf.le], by rwa [max_eq_left hf.le]⟩
  · rintro ⟨hlo, hhi⟩
    let x := fun t : ℝ => m / 2 * t * (1 - t)
    let y := fun t : ℝ => m - x t
    have hxc : Continuous x :=
      (continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)
    have hyc : Continuous y := continuous_const.sub hxc
    have hx₀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ x t :=
      mul_nonneg (mul_nonneg (by positivity) ht.1) (sub_nonneg.mpr ht.2)
    have hxlt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x t < m := by
      calc
        x t ≤ m / 2 * t * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_nonneg (by positivity) ht.1)
        _ ≤ m / 2 := by rw [mul_one]; exact mul_le_of_le_one_right (by positivity) ht.2
        _ < m := by linarith
    have hy₀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ y t :=
      sub_nonneg.mpr (hxlt t ht).le
    let D := fun t r => chart b N (x t) r - chart b N (y t) r
    let Φ := fun t => q * (D t t - D t (1 - t))
    have hΦ : ContinuousOn Φ (Set.Icc 0 1) := by
      have hD {r : ℝ → ℝ} (hr : Continuous r) (hr₀ : ∀ t ∈ Set.Icc 0 1, 0 ≤ r t) :
          ContinuousOn (fun t => D t (r t)) (Set.Icc 0 1) :=
        (continuousOn_chart b N hN hxc.continuousOn hr.continuousOn hx₀ hr₀).sub
          (continuousOn_chart b N hN hyc.continuousOn hr.continuousOn hy₀ hr₀)
      exact continuousOn_const.mul ((hD continuous_id fun _ ht => ht.1).sub
        (hD (continuous_const.sub continuous_id) fun _ ht => sub_nonneg.mpr ht.2))
    have hΦ₀ : Φ 0 = -(q * R) := by
      simp [Φ, D, x, y, chart, R]
      ring
    have hΦ₁ : Φ 1 = q * R := by simp [Φ, D, x, y, chart, R]
    have hz : z ∈ Set.Icc (Φ 0) (Φ 1) := by
      rw [hΦ₀, hΦ₁]
      exact ⟨le_of_lt (by simpa only [neg_mul] using hlo), hhi.le⟩
    obtain ⟨t, ht, htΦ⟩ := intermediate_value_Icc zero_le_one hΦ hz
    have ht₀ : 0 < t := by
      refine lt_of_le_of_ne ht.1 ?_
      rintro rfl
      rw [hΦ₀] at htΦ
      linarith
    have ht₁ : t < 1 := by
      refine lt_of_le_of_ne ht.2 ?_
      rintro rfl
      rw [hΦ₁] at htΦ
      exact (lt_irrefl _ (htΦ ▸ hhi))
    have hxt : 0 < x t := mul_pos (mul_pos (by positivity) ht₀) (sub_pos.mpr ht₁)
    have hyt : 0 < y t := sub_pos.mpr (hxlt t ht)
    have hyt' : y t < m := sub_lt_self _ hxt
    have hinput (r : ℝ) (hr₀ : 0 < r) (hr₁ : r < 1) : N < N / r :=
      (lt_div_iff₀ hr₀).mpr (by nlinarith)
    refine ⟨⟨alternatingOutput (x t) (y t), alternatingInput (N / t) (N / (1 - t))⟩,
      ?_, ?_, ?_⟩
    · intro i
      change 0 < alternatingOutput (x t) (y t) i ∧ alternatingOutput (x t) (y t) i < m
      unfold alternatingOutput
      split_ifs
      · exact ⟨hxt, hxlt t ht⟩
      · exact ⟨hyt, hyt'⟩
    · intro i
      change N < alternatingInput (N / t) (N / (1 - t)) i
      unfold alternatingInput
      split_ifs
      · exact hinput t ht₀ ht₁
      · exact hinput (1 - t) (by linarith) (by linarith)
    · change (∑ i : Fin k, edge b (alternatingInput (N / t) (N / (1 - t)) i)
        (alternatingOutput (x t) (y t) i) (alternatingOutput (x t) (y t) (finRotate k i))) = z
      rw [alternating_sum]
      have hD (r : ℝ) (hr : 0 < r) : D t r = edge b (N / r) (x t) (y t) := by
        simp only [D, chart_eq hr hN hxt.le, chart_eq hr hN hyt.le, edge]
      rw [← hD t ht₀, ← hD (1 - t) (sub_pos.mpr ht₁)]
      exact htΦ

end D5.S3.Analytic.Fourier.CauchyCornerTailPhase
