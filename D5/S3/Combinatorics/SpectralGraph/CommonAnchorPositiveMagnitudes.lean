/- GID: D5/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CommonAnchorPositiveMagnitudes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive magnitudes on one affine equation with a strict linear cap. -/

module

public import D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Positive magnitudes with a strict linear cap

An affine equation admits positive coordinates exactly under a sign condition.
The strict cap is then decided by a one-coordinate feasible point or a
decreasing direction with at most two nonzero coordinates. Necessity uses a
supporting slope given by the minimum ratio on the positive coefficients.
-/

open Finset
open D5.S3.Combinatorics.SpectralGraph.CommonAnchorSignAngleGrid

@[expose] public section

namespace D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes

variable {ι : Type*} [Fintype ι]

/-- The sign condition for attaining the specified value with positive coordinates. -/
private def AttainableSum (b : ι → ℝ) (s : ℝ) : Prop :=
  (s ≠ 0 → ∃ j, 0 < b j * s) ∧
    (s = 0 → (∀ j, b j = 0) ∨ ((∃ j, 0 < b j) ∧ (∃ k, b k < 0)))

/-- The four alternatives for satisfying a strict cap on the affine equation. -/
private def BelowCap (a b : ι → ℝ) (s c : ℝ) : Prop :=
  (s = 0 ∧ 0 < c) ∨
    (∃ j, 0 < b j * s ∧ 0 < b j * (c * b j - a j * s)) ∨
    (∃ j, b j = 0 ∧ a j < 0) ∨
    (∃ j k, 0 < b j ∧ b k < 0 ∧ -a j * b k + a k * b j < 0)

private theorem exists_pos_sum_iff (b : ι → ℝ) (s : ℝ) :
    (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ b ⬝ᵥ x = s) ↔ AttainableSum b s := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hp (h : 0 < b ⬝ᵥ x) : ∃ i, 0 < b i := by
      by_contra! hn
      exact h.not_ge (sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hn i) (hx i).le))
    have hn (h : b ⬝ᵥ x < 0) : ∃ i, b i < 0 := by
      by_contra! hp
      exact h.not_ge (sum_nonneg (fun i _ => mul_nonneg (hp i) (hx i).le))
    constructor
    · intro hs
      rcases lt_or_gt_of_ne hs with h | h
      · obtain ⟨i, hi⟩ := hn h
        exact ⟨i, mul_pos_of_neg_of_neg hi h⟩
      · obtain ⟨i, hi⟩ := hp h
        exact ⟨i, mul_pos hi h⟩
    · intro hs
      by_cases hall : ∀ i, b i = 0
      · exact Or.inl hall
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hpos : ∃ i, 0 < b i := by
          by_contra! hb
          have hneg : b i < 0 := lt_of_le_of_ne (hb i) hi
          have hh : 0 < ∑ j, -(b j * x j) :=
            sum_pos' (fun j _ => neg_nonneg.mpr
              (mul_nonpos_of_nonpos_of_nonneg (hb j) (hx j).le))
              ⟨i, mem_univ i, neg_pos.mpr (mul_neg_of_neg_of_pos hneg (hx i))⟩
          rw [sum_neg_distrib] at hh
          exact (ne_of_lt (neg_pos.mp hh)) hs
        obtain ⟨j, hj⟩ := hpos
        have hneg : ∃ i, b i < 0 := by
          by_contra! hb
          have hh : 0 < ∑ k, b k * x k :=
            sum_pos' (fun k _ => mul_nonneg (hb k) (hx k).le)
              ⟨j, mem_univ j, mul_pos hj (hx j)⟩
          exact (ne_of_gt hh) hs
        exact Or.inr ⟨⟨j, hj⟩, hneg⟩
  · rintro ⟨hn, hz⟩
    let B := b ⬝ᵥ (1 : ι → ℝ)
    have adjust (i : ι) (h : 0 < (s - B) / b i) :
        ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ b ⬝ᵥ x = s := by
      have hbi : b i ≠ 0 := by intro he; simp [he] at h
      refine ⟨1 + Pi.single i ((s - B) / b i), ?_, ?_⟩
      · intro j
        change 0 < 1 + (Pi.single (M := fun _ => ℝ) i ((s - B) / b i)) j
        by_cases hj : j = i <;> simp [hj, h, add_pos]
      · have hcancel : b i * ((s - B) / b i) = s - B := by field_simp
        rw [dotProduct_add, dotProduct_single, hcancel]
        change B + (s - B) = s
        ring
    have scale (h : 0 < s / B) : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ b ⬝ᵥ x = s := by
      have hB : B ≠ 0 := by intro he; simp [he] at h
      refine ⟨(s / B) • (1 : ι → ℝ), fun i => by simpa using h, ?_⟩
      rw [dotProduct_smul]
      exact div_mul_cancel₀ _ hB
    by_cases hp : ∃ i, 0 < b i
    · obtain ⟨p, hp⟩ := hp
      by_cases hk : ∃ i, b i < 0
      · obtain ⟨k, hk⟩ := hk
        rcases lt_trichotomy s B with h | h | h
        · exact adjust k (div_pos_of_neg_of_neg (sub_neg.mpr h) hk)
        · exact ⟨1, fun _ => zero_lt_one, h.symm⟩
        · exact adjust p (div_pos (sub_pos.mpr h) hp)
      · push Not at hk
        have hs : 0 < s := by
          rcases lt_trichotomy s 0 with h | h | h
          · obtain ⟨i, hi⟩ := hn h.ne
            exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hk i) h.le) hi).elim
          · rcases hz h with hall | ⟨_, hneg⟩
            · simp [hall p] at hp
            · obtain ⟨i, hi⟩ := hneg
              exact (hi.not_ge (hk i)).elim
          · exact h
        apply scale (div_pos hs ?_)
        rw [show B = ∑ i, b i from dotProduct_one _]
        exact sum_pos' (fun i _ => hk i) ⟨p, mem_univ p, hp⟩
    · push Not at hp
      by_cases hk : ∃ i, b i < 0
      · obtain ⟨k, hk⟩ := hk
        have hs : s < 0 := by
          rcases lt_trichotomy s 0 with h | h | h
          · exact h
          · rcases hz h with hall | ⟨⟨i, hi⟩, _⟩
            · simp [hall k] at hk
            · exact (hi.not_ge (hp i)).elim
          · obtain ⟨i, hi⟩ := hn h.ne'
            exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (hp i) h.le) hi).elim
        apply scale (div_pos_of_neg_of_neg hs ?_)
        rw [show B = ∑ i, b i from dotProduct_one _]
        exact sum_neg' (fun i _ => hp i) ⟨k, mem_univ k, hk⟩
      · push Not at hk
        have hall (i : ι) : b i = 0 := le_antisymm (hp i) (hk i)
        have hs : s = 0 := by
          by_contra he
          obtain ⟨i, hi⟩ := hn he
          simp [hall i] at hi
        exact ⟨1, fun _ => zero_lt_one, by simp [dotProduct_one, hall, hs]⟩

-- A nonnegative point strictly under the cap can be moved toward any positive
-- point on the same affine equation, retaining strict slack.
private theorem mix_positive {a b x y : ι → ℝ} {s c : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 < y i)
    (hbx : b ⬝ᵥ x = s) (hby : b ⬝ᵥ y = s) (hax : a ⬝ᵥ x < c) :
    ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ b ⬝ᵥ z = s ∧ a ⬝ᵥ z < c := by
  let d := a ⬝ᵥ y - a ⬝ᵥ x
  have hgap : 0 < c - a ⬝ᵥ x := sub_pos.mpr hax
  obtain ⟨t, ht, ht₁, htd⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t * d < c - a ⬝ᵥ x := by
    by_cases hd : 0 < d
    · obtain ⟨t, ht, hlt⟩ := exists_between
        (lt_min zero_lt_one (div_pos hgap hd))
      exact ⟨t, ht, lt_of_lt_of_le hlt (min_le_left _ _),
        (lt_div_iff₀ hd).mp (lt_of_lt_of_le hlt (min_le_right _ _))⟩
    · exact ⟨1 / 2, by norm_num, by norm_num,
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hd)).trans_lt hgap⟩
  refine ⟨(1 - t) • x + t • y, ?_, ?_, ?_⟩
  · intro i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁.le) (hx i))
      (mul_pos ht (hy i))
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hbx, hby]
    ring
  · rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    dsimp [d] at htd
    nlinarith only [htd]

private theorem add_decreasing_direction {a b y d : ι → ℝ} {s c : ℝ}
    (hy : ∀ i, 0 < y i) (hby : b ⬝ᵥ y = s) (hd : ∀ i, 0 ≤ d i)
    (hbd : b ⬝ᵥ d = 0) (had : a ⬝ᵥ d < 0) :
    ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ b ⬝ᵥ z = s ∧ a ⬝ᵥ z < c := by
  let t := max (a ⬝ᵥ y - c) 0 / (-(a ⬝ᵥ d)) + 1
  have hden : 0 < -(a ⬝ᵥ d) := neg_pos.mpr had
  have ht : 0 ≤ t := add_nonneg (div_nonneg (le_max_right _ _) hden.le) zero_le_one
  have htc : a ⬝ᵥ y - c < t * (-(a ⬝ᵥ d)) := by
    dsimp [t]
    rw [add_mul, div_mul_cancel₀ _ hden.ne', one_mul]
    exact (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hden)
  refine ⟨y + t • d, fun i => add_pos_of_pos_of_nonneg (hy i) (mul_nonneg ht (hd i)), ?_, ?_⟩
  · rw [dotProduct_add, dotProduct_smul, hby, hbd, smul_zero, add_zero]
  · rw [dotProduct_add, dotProduct_smul]
    simp only [smul_eq_mul]
    nlinarith only [htc]

private theorem belowCap_of_nonneg_target {a b x : ι → ℝ} {s c : ℝ}
    (hs : 0 ≤ s) (hx : ∀ i, 0 < x i) (hb : b ⬝ᵥ x = s) (ha : a ⬝ᵥ x < c) :
    BelowCap a b s c := by
  classical
  by_contra h
  have hzero (i : ι) (hi : b i = 0) : 0 ≤ a i :=
    le_of_not_gt (fun hi' => h (Or.inr (Or.inr (Or.inl ⟨i, hi, hi'⟩))))
  by_cases hp : ∃ i, 0 < b i
  · obtain ⟨p, hp⟩ := hp
    let positive := (univ : Finset ι).filter fun i => 0 < b i
    obtain ⟨j, hj, hmin⟩ := positive.exists_min_image (fun i => a i / b i)
      ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    have hj' : 0 < b j := (mem_filter.mp hj).2
    let slope := a j / b j
    have hsupport (i : ι) : slope * b i ≤ a i := by
      rcases lt_trichotomy (b i) 0 with hi | hi | hi
      · have hpair : 0 ≤ -a j * b i + a i * b j :=
          le_of_not_gt (fun hn => h (Or.inr (Or.inr (Or.inr ⟨j, i, hj', hi, hn⟩))))
        dsimp [slope]
        rw [div_mul_eq_mul_div, div_le_iff₀ hj']
        linarith
      · simpa [hi] using hzero i hi
      · exact (le_div_iff₀ hi).mp (hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩))
    have hcap : c ≤ slope * s := by
      rcases hs.eq_or_lt with hs | hs
      · have hc : c ≤ 0 := le_of_not_gt (fun hc => h (Or.inl ⟨hs.symm, hc⟩))
        simpa [hs.symm] using hc
      · have hjcap : c * b j - a j * s ≤ 0 :=
          le_of_not_gt (fun hc => h (Or.inr (Or.inl ⟨j, mul_pos hj' hs, mul_pos hj' hc⟩)))
        dsimp [slope]
        rw [div_mul_eq_mul_div, le_div_iff₀ hj']
        linarith
    have hsum := dotProduct_le_dotProduct_of_nonneg_right
      (show slope • b ≤ a from hsupport) (show 0 ≤ x from fun i => (hx i).le)
    rw [smul_dotProduct, hb] at hsum
    exact ha.not_ge (hcap.trans hsum)
  · push Not at hp
    have hnonpos : b ⬝ᵥ x ≤ 0 :=
      sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hp i) (hx i).le)
    have hs₀ : s = 0 := le_antisymm (hb ▸ hnonpos) hs
    have hc : c ≤ 0 := le_of_not_gt (fun hc => h (Or.inl ⟨hs₀, hc⟩))
    have hfeas := (exists_pos_sum_iff b s).mp ⟨x, hx, hb⟩
    have hall : ∀ i, b i = 0 := by
      rcases hfeas.2 hs₀ with hall | ⟨⟨i, hi⟩, _⟩
      · exact hall
      · exact (hi.not_ge (hp i)).elim
    exact ha.not_ge (hc.trans (sum_nonneg (fun i _ => mul_nonneg (hzero i (hall i)) (hx i).le)))

private theorem belowCap_of_pos_point {a b x : ι → ℝ} {s c : ℝ}
    (hx : ∀ i, 0 < x i) (hb : b ⬝ᵥ x = s) (ha : a ⬝ᵥ x < c) :
    BelowCap a b s c := by
  by_cases hs : 0 ≤ s
  · exact belowCap_of_nonneg_target hs hx hb ha
  · have h := belowCap_of_nonneg_target (b := -b) (s := -s)
      (neg_nonneg.mpr (le_of_not_ge hs)) hx (by rw [neg_dotProduct, hb]) ha
    rcases h with ⟨h₁, h₂⟩ | ⟨j, h₁, h₂⟩ | ⟨j, h₁, h₂⟩ | ⟨j, k, h₁, h₂, h₃⟩
    · exact Or.inl ⟨neg_eq_zero.mp h₁, h₂⟩
    · refine Or.inr (Or.inl ⟨j, ?_, ?_⟩)
      · simpa using h₁
      · simp only [Pi.neg_apply] at h₂
        convert h₂ using 1
        ring
    · exact Or.inr (Or.inr (Or.inl ⟨j, neg_eq_zero.mp h₁, h₂⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨k, j, ?_, ?_, ?_⟩))
      · exact neg_lt_zero.mp h₂
      · exact neg_pos.mp h₁
      · simp only [Pi.neg_apply] at h₃
        convert h₃ using 1
        ring

/-- Strictly positive finite coordinates solve the equation and cap exactly when
the equation is attainable and one of the four cap alternatives holds. -/
theorem exists_positive_iff (a b : ι → ℝ) (s c : ℝ) :
    (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ b ⬝ᵥ x = s ∧ a ⬝ᵥ x < c) ↔
      signedAngleCriterion s c b a := by
  change _ ↔ AttainableSum b s ∧ BelowCap a b s c
  classical
  constructor
  · rintro ⟨x, hx, hb, ha⟩
    exact ⟨(exists_pos_sum_iff b s).mp ⟨x, hx, hb⟩, belowCap_of_pos_point hx hb ha⟩
  · rintro ⟨hs, hcap⟩
    obtain ⟨y, hy, hby⟩ := (exists_pos_sum_iff b s).mpr hs
    have single_nonneg (j : ι) {r : ℝ} (hr : 0 ≤ r) (i : ι) : 0 ≤ (Pi.single (M := fun _ => ℝ) j r) i := by
      by_cases h : i = j <;> simp [h, hr]
    rcases hcap with ⟨rfl, hc⟩ | ⟨j, hj, hjc⟩ | ⟨j, hj, hjc⟩ | ⟨j, k, hj, hk, hjk⟩
    · exact mix_positive (x := 0) (fun _ => le_rfl) hy (by simp) hby (by simpa using hc)
    · have hbj : b j ≠ 0 := (mul_ne_zero_iff.mp hj.ne').1
      have hw : 0 < s / b j := by
        rcases mul_pos_iff.mp hj with ⟨hb, hs⟩ | ⟨hb, hs⟩
        · exact div_pos hs hb
        · exact div_pos_of_neg_of_neg hs hb
      refine mix_positive (single_nonneg j hw.le) hy ?_ hby ?_
      · rw [dotProduct_single]
        field_simp
      · rw [dotProduct_single, ← mul_div_assoc]
        have hsq : 0 < b j * b j := mul_self_pos.mpr hbj
        have hfrac : a j * s / b j = (a j * s * b j) / (b j * b j) := by
          field_simp
        rw [hfrac, div_lt_iff₀ hsq]
        nlinarith only [hjc]
    · exact add_decreasing_direction hy hby (single_nonneg j zero_le_one)
        (by simp [dotProduct_single, hj]) (by simpa [dotProduct_single] using hjc)
    · let d : ι → ℝ := Pi.single j (-b k) + Pi.single k (b j)
      have hd (i : ι) : 0 ≤ d i := add_nonneg
        (single_nonneg j (neg_nonneg.mpr hk.le) i) (single_nonneg k hj.le i)
      apply add_decreasing_direction hy hby hd
      · simp only [d, dotProduct_add, dotProduct_single]
        ring
      · simp only [d, dotProduct_add, dotProduct_single]
        convert hjk using 1
        ring

-- Boundary probes, including the empty index family and strict equality.
example : signedAngleCriterion (ι := Fin 0) 0 1 (fun _ => 0) (fun _ => 0) := by
  norm_num [signedAngleCriterion]

example : ¬ signedAngleCriterion (ι := Fin 0) 1 1 (fun _ => 0) (fun _ => 0) := by
  simp [signedAngleCriterion]

example : signedAngleCriterion (ι := Fin 1) 1 2 (fun _ => 1) (fun _ => 1) := by
  norm_num [signedAngleCriterion]

example : ¬ signedAngleCriterion (ι := Fin 1) 1 1 (fun _ => 1) (fun _ => 1) := by
  norm_num [signedAngleCriterion]

example : signedAngleCriterion (ι := Fin 2) 0 0 ![1, -1] ![-1, -1] := by
  norm_num [signedAngleCriterion, Fin.exists_fin_succ, Fin.forall_fin_succ, Matrix.cons_val]

end D5.S3.Combinatorics.SpectralGraph.CommonAnchorPositiveMagnitudes
