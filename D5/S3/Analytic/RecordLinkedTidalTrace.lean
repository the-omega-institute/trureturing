/- GID: D5/S3/Analytic/RecordLinkedTidalTrace
   generality: G
   mirror-B: D5/B/S3/Analytic/RecordLinkedTidalTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Record-linked angular calibration gives a sharp centered covariance trace. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Centered tidal trace under a record-dependent calibration. -/

public section

open scoped BigOperators

namespace RecordLinkedTidalTrace

@[expose] noncomputable def centeredEnergy {ι : Type*} [Fintype ι] (w x y : ι → ℝ) : ℝ :=
  (∑ i, w i * (x i ^ 2 + y i ^ 2)) -
    (∑ i, w i * x i) ^ 2 - (∑ i, w i * y i) ^ 2

private theorem centeredEnergy_eq_centeredSquares {ι : Type*} [Fintype ι] (w x y : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    centeredEnergy w x y =
      ∑ i, w i * ((x i - (∑ j, w j * x j)) ^ 2 + (y i - (∑ j, w j * y j)) ^ 2) := by
  let mx := ∑ i, w i * x i
  let my := ∑ i, w i * y i
  change (∑ i, w i * (x i ^ 2 + y i ^ 2)) - mx ^ 2 - my ^ 2 = _
  symm
  calc
    _ = ∑ i, (w i * (x i ^ 2 + y i ^ 2) - (w i * x i) * (2 * mx) -
         (w i * y i) * (2 * my) + w i * (mx ^ 2 + my ^ 2)) := by
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hw]
      change _ - mx * (2 * mx) - my * (2 * my) + 1 * (mx ^ 2 + my ^ 2) = _
      ring

/-- Unit columns with a bound on their dot product admit an exact energy gap
formula, including the condition for equality on occupied records. -/
private theorem record_linked_mixing_bound {ι : Type*} [Fintype ι]
    (w m n a b d e : ι → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c)
    (hcol₁ : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (hcol₂ : ∀ i, d i ^ 2 + e i ^ 2 = 1)
    (hκ : ∀ i, |a i * d i + b i * e i| ≤ c) :
    let κ := fun i => a i * d i + b i * e i
    let x := fun i => a i * m i + d i * n i
    let y := fun i => b i * m i + e i * n i
    let input := ∑ i, w i * (m i ^ 2 + n i ^ 2)
    let gap := fun i => c * (m i ^ 2 + n i ^ 2) - 2 * κ i * m i * n i
    (1 + c) * input - centeredEnergy w x y =
      (∑ i, w i * x i) ^ 2 + (∑ i, w i * y i) ^ 2 + ∑ i, w i * gap i ∧
    centeredEnergy w x y ≤ (1 + c) * input ∧
    (centeredEnergy w x y = (1 + c) * input ↔
      (∑ i, w i * x i) = 0 ∧ (∑ i, w i * y i) = 0 ∧
        ∀ i, 0 < w i → gap i = 0) := by
  let κ := fun i => a i * d i + b i * e i
  let x := fun i => a i * m i + d i * n i
  let y := fun i => b i * m i + e i * n i
  let input := ∑ i, w i * (m i ^ 2 + n i ^ 2)
  let gap := fun i => c * (m i ^ 2 + n i ^ 2) - 2 * κ i * m i * n i
  have hsum : (1 + c) * input - (∑ i, w i * (x i ^ 2 + y i ^ 2)) =
      ∑ i, w i * gap i := by
    dsimp only [input]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [x, y, gap, κ]
    linear_combination -(w i * m i ^ 2) * hcol₁ i - (w i * n i ^ 2) * hcol₂ i
  have hgap (i : ι) : 0 ≤ gap i := by
    have hnorm : 2 * κ i * m i * n i ≤ 2 * c * (|m i| * |n i|) := by
      calc
        _ ≤ |2 * κ i * m i * n i| := le_abs_self _
        _ = 2 * |κ i| * (|m i| * |n i|) := by rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hκ i) (by norm_num)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsq : 0 ≤ (|m i| - |n i|) ^ 2 := sq_nonneg _
    have hab : 2 * (|m i| * |n i|) ≤ m i ^ 2 + n i ^ 2 := by
      nlinarith only [hsq, sq_abs (m i), sq_abs (n i)]
    have hlast := mul_le_mul_of_nonneg_left hab hc
    dsimp only [gap]
    linarith only [hnorm, hlast]
  have hwt (i : ι) : 0 ≤ w i * gap i := mul_nonneg (hw i) (hgap i)
  have hweighted : 0 ≤ ∑ i, w i * gap i := Finset.sum_nonneg fun i _ => hwt i
  let mx := ∑ i, w i * x i
  let my := ∑ i, w i * y i
  have hidentity : (1 + c) * input - centeredEnergy w x y =
      mx ^ 2 + my ^ 2 + ∑ i, w i * gap i := by
    unfold centeredEnergy
    change _ - ((_ - mx ^ 2) - my ^ 2) = _
    linarith only [hsum]
  change _ ∧ centeredEnergy w x y ≤ (1 + c) * input ∧
    (centeredEnergy w x y = (1 + c) * input ↔ mx = 0 ∧ my = 0 ∧
      ∀ i, 0 < w i → gap i = 0)
  refine ⟨hidentity, by linarith only [hidentity, sq_nonneg mx, sq_nonneg my, hweighted], ?_⟩
  constructor
  · intro hEq
    have hx0 : mx ^ 2 = 0 := by linarith only [hEq,hidentity,sq_nonneg mx,sq_nonneg my,hweighted]
    have hy0 : my ^ 2 = 0 := by linarith only [hEq,hidentity,sq_nonneg mx,sq_nonneg my,hweighted]
    have hs0 : (∑ i, w i * gap i)=0 := by
      linarith only [hEq,hidentity,sq_nonneg mx,sq_nonneg my,hweighted]
    refine ⟨by nlinarith only [hx0], by nlinarith only [hy0], ?_⟩
    intro i hi
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hwt i)).mp hs0 i
      (Finset.mem_univ i)
    exact (mul_eq_zero.mp hh).resolve_left hi.ne'
  · rintro ⟨hx,hy,hlocal⟩
    have hzero : (∑ i, w i * gap i)=0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases (hw i).eq_or_lt with hi | hi
      · rw [← hi,zero_mul]
      · rw [hlocal i hi,mul_zero]
    rw [hx,hy,hzero] at hidentity
    nlinarith only [hidentity]

/-- Balanced sign records distinguish gains selected by the record from a
single stationary gain on the very same input law. -/
private theorem balanced_sign_mixing_attains {ι : Type*} [Fintype ι]
    (w r : ι → ℝ) (c : ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    let W := fun i : ι × Fin 4 => w i.1 / 4
    let m := fun i : ι × Fin 4 => (![r i.1, r i.1, -r i.1, -r i.1] : Fin 4 → ℝ) i.2
    let n := fun i : ι × Fin 4 => (![r i.1, -r i.1, r i.1, -r i.1] : Fin 4 → ℝ) i.2
    let κ := fun j : Fin 4 => (![c, -c, -c, c] : Fin 4 → ℝ) j
    let t := Real.sqrt (1 - c ^ 2)
    let x := fun i => m i + κ i.2 * n i
    let y := fun i => t * n i
    let input := 2 * (∑ i, w i * r i ^ 2)
    (∀ i, 0 ≤ W i) ∧ (∑ i, W i) = 1 ∧
    (∀ j, (κ j) ^ 2 + t ^ 2 = 1 ∧ |κ j| = c) ∧
    (∑ i, W i * (m i ^ 2 + n i ^ 2)) = input ∧
    (∑ i, W i * x i) = 0 ∧ (∑ i, W i * y i) = 0 ∧
    centeredEnergy W x y = (1 + c) * input ∧
    ∀ a b d e : ℝ, a ^ 2 + b ^ 2 = 1 → d ^ 2 + e ^ 2 = 1 →
      centeredEnergy W (fun i => a * m i + d * n i) (fun i => b * m i + e * n i) = input := by
  let W := fun i : ι × Fin 4 => w i.1 / 4
  let m := fun i : ι × Fin 4 => (![r i.1, r i.1, -r i.1, -r i.1] : Fin 4 → ℝ) i.2
  let n := fun i : ι × Fin 4 => (![r i.1, -r i.1, r i.1, -r i.1] : Fin 4 → ℝ) i.2
  let κ := fun j : Fin 4 => (![c, -c, -c, c] : Fin 4 → ℝ) j
  let t := Real.sqrt (1 - c ^ 2)
  let x := fun i => m i + κ i.2 * n i
  let y := fun i => t * n i
  let input := 2 * (∑ i, w i * r i ^ 2)
  have hlinear (a d : ℝ) : ∑ i, W i * (a * m i + d * n i) = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    rw [Fin.sum_univ_four]
    change w i / 4 * (a * r i + d * r i) + w i / 4 * (a * r i + d * (-r i)) +
      w i / 4 * (a * (-r i) + d * r i) + w i / 4 * (a * (-r i) + d * (-r i)) = 0
    ring
  have hin : ∑ i, W i * (m i ^ 2 + n i ^ 2) = input := by
    dsimp only [input]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_four]
    change w i / 4 * (r i ^ 2 + r i ^ 2) + w i / 4 * (r i ^ 2 + (-r i) ^ 2) +
      w i / 4 * ((-r i) ^ 2 + r i ^ 2) + w i / 4 * ((-r i) ^ 2 + (-r i) ^ 2) =
      2 * (w i * r i ^ 2)
    ring
  have ht : t ^ 2 = 1 - c ^ 2 := Real.sq_sqrt
    (sub_nonneg.mpr (by simpa only [one_pow] using pow_le_pow_left₀ hc₀ hc₁ 2))
  have hmass : ∑ i, W i = 1 := by
    rw [Fintype.sum_prod_type, ← hw1]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_four]
    change w i / 4 + w i / 4 + w i / 4 + w i / 4 = w i
    ring
  have hcol (j : Fin 4) : κ j ^ 2 + t ^ 2 = 1 ∧ |κ j| = c := by
    fin_cases j <;>
      first
      | exact ⟨by change c ^ 2 + t ^ 2 = 1; linarith only [ht], abs_of_nonneg hc₀⟩
      | exact ⟨by change (-c) ^ 2 + t ^ 2 = 1; rw [neg_sq]; linarith only [ht],
          by change |(-c)| = c; rw [abs_neg, abs_of_nonneg hc₀]⟩
  have hx : ∑ i, W i * x i = 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro i _
    rw [Fin.sum_univ_four]
    change w i / 4 * (r i + c * r i) + w i / 4 * (r i + (-c) * (-r i)) +
      w i / 4 * (-r i + (-c) * r i) + w i / 4 * (-r i + c * (-r i)) = 0
    ring
  have hy : ∑ i, W i * y i = 0 := by
    simpa only [zero_mul, zero_add] using hlinear 0 t
  have hlinked : centeredEnergy W x y = (1 + c) * input := by
    obtain ⟨_, _, heq⟩ := record_linked_mixing_bound W m n (fun _ => 1) (fun _ => 0)
      (fun i => κ i.2) (fun _ => t) c (fun i => div_nonneg (hw i.1) (by norm_num)) hc₀
      (fun _ => by norm_num) (fun i => (hcol i.2).1)
      (fun i => by simpa only [one_mul, zero_mul, add_zero] using (hcol i.2).2.le)
    simp only [one_mul, zero_mul, zero_add, add_zero] at heq
    rw [← hin]
    apply heq.mpr
    refine ⟨hx,hy,?_⟩
    rintro ⟨i,j⟩ _
    fin_cases j
    · change c * (r i ^ 2 + r i ^ 2) - 2 * c * r i * r i = 0
      ring
    · change c * (r i ^ 2 + (-r i) ^ 2) - 2 * (-c) * r i * (-r i) = 0
      ring
    · change c * ((-r i) ^ 2 + r i ^ 2) - 2 * (-c) * (-r i) * r i = 0
      ring
    · change c * ((-r i) ^ 2 + (-r i) ^ 2) - 2 * c * (-r i) * (-r i) = 0
      ring
  refine ⟨fun i => div_nonneg (hw i.1) (by norm_num), hmass, hcol, hin, hx, hy, hlinked, ?_⟩
  intro a b d e ha hd
  unfold centeredEnergy
  rw [hlinear a d, hlinear b e]
  simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  change (∑ i, W i * ((a * m i + d * n i) ^ 2 + (b * m i + e * n i) ^ 2)) = input
  dsimp only [input]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_four]
  change w i / 4 * ((a * r i + d * r i) ^ 2 + (b * r i + e * r i) ^ 2) +
    w i / 4 * ((a * r i + d * (-r i)) ^ 2 + (b * r i + e * (-r i)) ^ 2) +
    w i / 4 * ((a * (-r i) + d * r i) ^ 2 + (b * (-r i) + e * r i) ^ 2) +
    w i / 4 * ((a * (-r i) + d * (-r i)) ^ 2 + (b * (-r i) + e * (-r i)) ^ 2) =
    2 * (w i * r i ^ 2)
  linear_combination (w i * r i ^ 2) * ha + (w i * r i ^ 2) * hd

private theorem localGap_eq_zero_iff (c κ m n : ℝ) (hc : 0 ≤ c) (hκ : |κ| ≤ c) :
    c * (m ^ 2 + n ^ 2) - 2 * κ * m * n = 0 ↔
      (c = 0 ∨ |m| = |n|) ∧ κ * m * n = c * |m * n| := by
  have hdot : κ * m * n ≤ c * |m * n| := by
    calc
      _ ≤ |κ * (m * n)| := by rw [← mul_assoc]; exact le_abs_self _
      _ = |κ| * |m * n| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hκ (abs_nonneg _)
  have hform : c * (m ^ 2 + n ^ 2) - 2 * κ * m * n =
      c * (|m| - |n|) ^ 2 + 2 * (c * |m * n| - κ * m * n) := by
    calc
      _ = c * (|m| ^ 2 + |n| ^ 2) - 2 * κ * m * n := by rw [sq_abs, sq_abs]
      _ = _ := by rw [abs_mul]; ring
  rw [hform]
  constructor
  · intro h
    have hnonneg : 0 ≤ c * (|m| - |n|) ^ 2 := mul_nonneg hc (sq_nonneg _)
    have hzero : c * (|m| - |n|) ^ 2 = 0 := by linarith only [h, hnonneg, hdot]
    refine ⟨(mul_eq_zero.mp hzero).imp_right (fun hsq => ?_),
      by linarith only [h, hzero]⟩
    nlinarith only [hsq]
  · rintro ⟨hzero | heq, hsgn⟩
    · rw [hsgn, hzero]
      ring
    · rw [hsgn, heq]
      ring

/-- The universal gap identity and a realization on balanced sign records.
The amplification argument is the coefficient of the input second moment. -/
@[expose] noncomputable def mixingLaw (c amplification : ℝ) : Prop :=
  (∀ {ι : Type} [Fintype ι] (w m n a b d e : ι → ℝ),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    (∀ i, a i ^ 2 + b i ^ 2 = 1) →
    (∀ i, d i ^ 2 + e i ^ 2 = 1) →
    (∀ i, |a i * d i + b i * e i| ≤ c) →
    let κ := fun i => a i * d i + b i * e i
    let x := fun i => a i * m i + d i * n i
    let y := fun i => b i * m i + e i * n i
    let input := ∑ i, w i * (m i ^ 2 + n i ^ 2)
    let gap := fun i => c * (m i ^ 2 + n i ^ 2) - 2 * κ i * m i * n i
    let trace := centeredEnergy w x y
    trace = (∑ i, w i * ((x i - (∑ j, w j * x j)) ^ 2 +
          (y i - (∑ j, w j * y j)) ^ 2)) ∧
    amplification * input - trace =
      (∑ i, w i * x i) ^ 2 + (∑ i, w i * y i) ^ 2 + ∑ i, w i * gap i ∧
    trace ≤ amplification * input ∧
    (trace = amplification * input ↔
      (∑ i, w i * x i) = 0 ∧ (∑ i, w i * y i) = 0 ∧
        ∀ i, 0 < w i →
          (c = 0 ∨ |m i| = |n i|) ∧ κ i * m i * n i = c * |m i * n i|)) ∧
  (∀ {ι : Type} [Fintype ι] (w r : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    let W := fun i : ι × Fin 4 => w i.1 / 4
    let m := fun i : ι × Fin 4 => (![r i.1, r i.1, -r i.1, -r i.1] : Fin 4 → ℝ) i.2
    let n := fun i : ι × Fin 4 => (![r i.1, -r i.1, r i.1, -r i.1] : Fin 4 → ℝ) i.2
    let κ := fun j : Fin 4 => (![c, -c, -c, c] : Fin 4 → ℝ) j
    let t := Real.sqrt (1 - c ^ 2)
    let x := fun i => m i + κ i.2 * n i
    let y := fun i => t * n i
    let input := 2 * (∑ i, w i * r i ^ 2)
    (∀ i, 0 ≤ W i) ∧ (∑ i, W i) = 1 ∧
    (∀ j, (κ j) ^ 2 + t ^ 2 = 1 ∧ |κ j| = c) ∧
    (∑ i, W i * (m i ^ 2 + n i ^ 2)) = input ∧
    (∑ i, W i * x i) = 0 ∧ (∑ i, W i * y i) = 0 ∧
    centeredEnergy W x y = amplification * input ∧
    ∀ a b d e : ℝ, a ^ 2 + b ^ 2 = 1 → d ^ 2 + e ^ 2 = 1 →
      centeredEnergy W (fun i => a * m i + d * n i) (fun i => b * m i + e * n i) = input)

private theorem mixingLaw_attains (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    let amplification := 1 + c
    mixingLaw c amplification := by
  change mixingLaw c (1 + c)
  dsimp only [mixingLaw]
  constructor
  · intro ι inst w m n a b d e hw hw1 ha hd hκ
    refine ⟨centeredEnergy_eq_centeredSquares w _ _ hw1, ?_⟩
    obtain ⟨hidentity, hbound, heq⟩ := record_linked_mixing_bound w m n a b d e c hw hc ha hd hκ
    refine ⟨hidentity, hbound, heq.trans ?_⟩
    constructor
    · rintro ⟨hx, hy, hlocal⟩
      exact ⟨hx, hy, fun i hi => (localGap_eq_zero_iff c _ _ _ hc (hκ i)).mp (hlocal i hi)⟩
    · rintro ⟨hx, hy, hlocal⟩
      exact ⟨hx, hy, fun i hi => (localGap_eq_zero_iff c _ _ _ hc (hκ i)).mpr (hlocal i hi)⟩
  · intro ι inst w r hw hw1
    exact balanced_sign_mixing_attains w r c hw hw1 hc hc'

/-- The unit-column calibration law holds exactly for correlation allowances in
the unit interval and the unique sharp trace coefficient. -/
theorem sharp_record_linked_tidal_trace (c coefficient : ℝ) :
    let amplification := 1 + c
    mixingLaw c coefficient ↔ 0 ≤ c ∧ c ≤ 1 ∧ coefficient = amplification := by
  change mixingLaw c coefficient ↔ 0 ≤ c ∧ c ≤ 1 ∧ coefficient = 1 + c
  constructor
  · intro h
    have hsigns := h.2 (ι := Unit) (fun _ => 1) (fun _ => 0)
      (fun _ => zero_le_one) (by simp)
    have hcol := hsigns.2.2.1 (0 : Fin 4)
    change c ^ 2 + (Real.sqrt (1 - c ^ 2)) ^ 2 = 1 ∧ |c| = c at hcol
    have hc : 0 ≤ c := hcol.2 ▸ abs_nonneg c
    have hc' : c ≤ 1 := by nlinarith only [hcol.1, sq_nonneg (Real.sqrt (1 - c ^ 2))]
    have hsingle := h.1 (ι := Unit) (fun _ => 1) (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => zero_le_one) (by simp) (by intro; norm_num) (by intro; norm_num)
      (by intro; simpa using hc)
    have hcoefficient : coefficient = 1 + c := by
      have heq := hsingle.2.1
      norm_num [centeredEnergy] at heq
      linarith only [heq]
    exact ⟨hc, hc', hcoefficient⟩
  · rintro ⟨hc, hc', rfl⟩
    exact mixingLaw_attains c hc hc'

end RecordLinkedTidalTrace
