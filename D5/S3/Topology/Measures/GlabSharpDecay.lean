/- GID: D5/S3/Topology/Measures/GlabSharpDecay
   generality: G
   mirror-B: D5/B/S3/Topology/Measures/GlabSharpDecay
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ternary prefix covers and the exact positive decay base for nullity in Problem 13. -/

module

import all D5.S3.Topology.Measures.MarchwickiOddCentre.DigitSeries
import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Omega original.

Finite-depth covers give the exact positive exponential threshold for nullity
in Głąb and Prus-Wiśniowski's Problem 13 (arXiv:2512.17285v1). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace D5.S3.Topology.Measures.GlabSharpDecay

open MarchwickiOddCentre

/-- Each prefix of length `n + 1` leaves an interval of length `2 * tail a n`. -/
private lemma volume_selfSum_le_prefix {a : ℕ → ℝ} (ha : Summable a)
    (hp : ∀ n, 0 ≤ a n) (n : ℕ) :
    volume (minkowski 2 (achievement a)) ≤ ENNReal.ofReal (2 * 3 ^ (n + 1) * tail a n) := by
  classical
  let prefixSum (p : Fin (n + 1) → Fin 3) : ℝ := ∑ i, (p i : ℕ) * a i
  let cover (p : Fin (n + 1) → Fin 3) : Set ℝ :=
    Icc (prefixSum p) (prefixSum p + 2 * tail a n)
  have hcover : minkowski 2 (achievement a) ⊆ ⋃ p, cover p := by
    intro x hx
    obtain ⟨d, hd⟩ := (mem_minkowski_iff ha hp).mp hx
    refine mem_iUnion.mpr ⟨fun i => d i, ?_⟩
    have hsplit : prefixSum (fun i => d i) + (∑' j, countTerm a d (n + 1 + j)) = x := by
      change (∑ i : Fin (n + 1), countTerm a d i) + (∑' j, countTerm a d (n + 1 + j)) = x
      rw [Fin.sum_univ_eq_sum_range, ← hd.tsum_eq, ← hd.summable.sum_add_tsum_nat_add (n + 1)]
      simp only [add_comm (n + 1)]
    have htail : 0 ≤ (∑' j, countTerm a d (n + 1 + j)) :=
      tsum_nonneg fun j => mul_nonneg (Nat.cast_nonneg _) (hp _)
    have htail_le : (∑' j, countTerm a d (n + 1 + j)) ≤ 2 * tail a n := by
      rw [tail, ← tsum_mul_left]
      apply Summable.tsum_le_tsum
      · intro j
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (d _).isLt) (hp _)
      · exact (summable_nat_add_iff (n + 1)).mpr hd.summable |>.congr
          (fun j => by rw [add_comm])
      · exact ((summable_nat_add_iff (n + 1)).mpr ha).mul_left 2 |>.congr
          (fun j => by rw [add_comm])
    change prefixSum (fun i => d i) ≤ x ∧ x ≤ prefixSum (fun i => d i) + 2 * tail a n
    exact ⟨by linarith, by linarith⟩
  calc
    volume (minkowski 2 (achievement a)) ≤ volume (⋃ p, cover p) := measure_mono hcover
    _ ≤ ∑' p, volume (cover p) := measure_iUnion_le cover
    _ = ENNReal.ofReal (2 * 3 ^ (n + 1) * tail a n) := by
      simp only [cover, Real.volume_Icc, add_sub_cancel_left, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      congr 1
      ring

private noncomputable def middleThird (n : ℕ) : ℝ := 2 / (3 : ℝ) ^ (n + 1)

private lemma middleThird_pos (n : ℕ) : 0 < middleThird n := by
  unfold middleThird
  positivity

private lemma middleThird_hasSum : HasSum middleThird 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 3 : ℝ))
    (by norm_num)).mul_left (2 / 3)
  norm_num at h
  convert h using 1
  funext n
  rw [middleThird, pow_succ, div_pow, one_pow]
  rw [mul_one_div, div_div]
  congr 1
  ring

private lemma middleThird_tail (n : ℕ) : tail middleThird n = 1 / (3 : ℝ) ^ (n + 1) := by
  have h (j : ℕ) : middleThird (n + 1 + j) =
      (1 / (3 : ℝ) ^ (n + 1)) * middleThird j := by
    unfold middleThird
    rw [show n + 1 + j + 1 = (n + 1) + (j + 1) by omega, pow_add, div_mul_div_comm, one_mul]
  simp only [tail, h, tsum_mul_left, middleThird_hasSum.tsum_eq, mul_one]

private lemma middleThird_decay {c : ℝ} (hc : 0 < c) (hc' : c < 3) :
    Tendsto (fun n : ℕ => c ^ n * tail middleThird n) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ c / 3 by positivity) ((div_lt_one (by norm_num)).mpr hc')
  have hproduct (n : ℕ) : c ^ n * tail middleThird n = (c / 3) ^ n / 3 := by
    rw [middleThird_tail, pow_succ, div_pow, div_div, mul_one_div]
  simpa only [hproduct, zero_div] using h.div_const 3

private lemma ternary_hasSum (d : ℕ → Fin 3) :
    HasSum (countTerm middleThird d) (2 * Real.ofDigits d) := by
  have h := (Real.summable_ofDigitsTerm (digits := d)).hasSum.mul_left (2 : ℝ)
  change HasSum (fun n => 2 * Real.ofDigitsTerm d n) (2 * Real.ofDigits d) at h
  convert h using 1
  funext n
  simp only [countTerm, middleThird, Real.ofDigitsTerm, Nat.cast_ofNat, div_eq_mul_inv]
  ring

private lemma middleThird_selfSum : minkowski 2 (achievement middleThird) = Icc (0 : ℝ) 2 := by
  ext x
  rw [mem_minkowski_iff middleThird_hasSum.summable (fun n => (middleThird_pos n).le)]
  constructor
  · rintro ⟨d, hd⟩
    rw [hd.unique (ternary_hasSum d)]
    exact ⟨by linarith [Real.ofDigits_nonneg d], by linarith [Real.ofDigits_le_one d]⟩
  · intro hx
    have hx' : x / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨d, _, hd⟩ := Real.ofDigits_SurjOn (by decide : 1 < 3) hx'
    have hsum := ternary_hasSum d
    rw [hd, mul_div_cancel₀] at hsum
    · exact ⟨d, hsum⟩
    · norm_num

private lemma middleThird_witness :
    (∀ n, 0 < middleThird n) ∧ HasSum middleThird 1 ∧
    (∀ n, tail middleThird n < middleThird n) ∧
    (∀ c : ℝ, 0 < c → c < 3 →
      Tendsto (fun n : ℕ => c ^ n * tail middleThird n) atTop (𝓝 0)) ∧
    minkowski 2 (achievement middleThird) = Icc (0 : ℝ) 2 := by
  refine ⟨middleThird_pos, middleThird_hasSum, ?_, fun _ => middleThird_decay, middleThird_selfSum⟩
  intro n
  rw [middleThird_tail, middleThird]
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

/-- Three is the exact positive decay base for universal nullity of the achievement self-sum. -/
public theorem nullity_threshold (c : ℝ) (hc : 0 < c) :
    3 ≤ c ↔ ∀ a : ℕ → ℝ,
      (∀ n, 0 < a n) → HasSum a 1 →
      (∀ n, (∑' j : ℕ, a (n + 1 + j)) < a n) →
      Tendsto (fun n : ℕ => c ^ n * (∑' j : ℕ, a (n + 1 + j))) atTop (𝓝 0) →
      volume {x : ℝ | ∃ f : Fin 2 → ℝ,
        (∀ i, ∃ A : Set ℕ, HasSum (fun j : A => a j.val) (f i)) ∧ ∑ i, f i = x} = 0 := by
  change 3 ≤ c ↔ ∀ a : ℕ → ℝ,
      (∀ n, 0 < a n) → HasSum a 1 → (∀ n, tail a n < a n) →
      Tendsto (fun n : ℕ => c ^ n * tail a n) atTop (𝓝 0) →
      volume (minkowski 2 (achievement a)) = 0
  constructor
  · intro hbase a hpos hsum _ hdecay
    have hp (n : ℕ) : 0 ≤ a n := (hpos n).le
    have htail (n : ℕ) : 0 ≤ tail a n := tsum_nonneg fun j => hp (n + 1 + j)
    have hlimit : Tendsto (fun n : ℕ => 2 * 3 ^ (n + 1) * tail a n) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n : ℕ => 6 * (c ^ n * tail a n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hdecay.const_mul 6
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n => mul_nonneg (by positivity) (htail n)) fun n => ?_
      have hpow : (3 : ℝ) ^ n ≤ c ^ n := pow_le_pow_left₀ (by norm_num) hbase _
      rw [pow_succ, show (2 : ℝ) * (3 ^ n * 3) * tail a n = 6 * (3 ^ n * tail a n) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (htail n)) (by norm_num)
    have hlimit' : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * 3 ^ (n + 1) * tail a n))
        atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlimit
    exact le_antisymm (ge_of_tendsto' hlimit' (volume_selfSum_le_prefix hsum.summable hp)) bot_le
  · intro hnull
    by_contra! hc'
    obtain ⟨hpos, hsum, hfast, hdecay, hinterval⟩ := middleThird_witness
    have h := hnull middleThird hpos hsum hfast (hdecay c hc hc')
    have hmeasure : 0 < volume (minkowski 2 (achievement middleThird)) := by
      rw [hinterval, Real.volume_Icc]
      norm_num
    exact hmeasure.ne' h

end D5.S3.Topology.Measures.GlabSharpDecay
