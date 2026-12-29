/- GID: D5/S3/QuantumBounds/Designs/GroupedFramePenalty
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/GroupedFramePenalty
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Calibrated lower bound for a grouped positive-part frame potential. -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic

namespace D5.S3.QuantumBounds.Designs.GroupedFramePenalty

open scoped BigOperators
open Finset Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d : ℕ}

/-- The squared normalized dot product of two nonzero vectors. -/
def overlap (x y : Fin d → K) : K :=
  (x ⬝ᵥ y) ^ 2 / ((x ⬝ᵥ x) * (y ⬝ᵥ y))

/-- Scale the excess above the cutoff by the distance from the cutoff to one. -/
def penalty (t k : K) : K := max 0 ((k - t) / (1 - t))

/-- Remove the diagonal from the ordered within-family sum. -/
def offSum {A : Type*} [Fintype A] (f : A → A → K) : K :=
  (∑ i, ∑ j, f i j) - ∑ i, f i i

/-- Within-family off-diagonal and cross-family contributions from the first family. -/
def total {A B : Type*} [Fintype A] [Fintype B]
    (t : K) (x : A → Fin d → K) (y : B → Fin d → K) : K :=
  offSum (fun i j => penalty t (overlap (x i) (x j))) +
    ∑ i, ∑ j, penalty t (overlap (x i) (y j))

/-- The weight assigned to one extra vector in the first family's frame operator. -/
def addedWeight (d : ℕ) (t m : K) : K := m * (1 - d * t) / ((d : K) - 1)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem overlap_comm (x y : Fin d → K) : overlap x y = overlap y x := by
  unfold overlap
  rw [dotProduct_comm x y, mul_comm (x ⬝ᵥ x)]

private theorem overlap_self {x : Fin d → K} (h : x ≠ 0) : overlap x x = 1 := by
  have hz : x ⬝ᵥ x ≠ 0 := fun e => h (dotProduct_self_eq_zero.mp e)
  simp [overlap, pow_two, hz]

private def projector (x : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  (x ⬝ᵥ x)⁻¹ • vecMulVec x x

private theorem projector_trace {x : Fin d → K} (h : x ≠ 0) :
    (projector x).trace = 1 := by
  have hx : x ⬝ᵥ x ≠ 0 := fun e => h (dotProduct_self_eq_zero.mp e)
  simp [projector, trace_smul, trace_vecMulVec, smul_eq_mul, hx]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem projector_trace_mul (x y : Fin d → K) :
    (projector x * projector y).trace = overlap x y := by
  simp only [projector, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,
    trace_smul, trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  simp [overlap, div_eq_mul_inv, pow_two, _root_.mul_inv_rev]
  ring

private theorem trace_sq_le (M : Matrix (Fin d) (Fin d) K) (hM : ∀ k l, M k l = M l k) :
    M.trace ^ 2 ≤ (d : K) * (M * M).trace := by
  have hdiag := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun k => M k k)
  have hsum : (∑ k, M k k ^ 2) ≤ (M * M).trace := by
    change (∑ k, M k k ^ 2) ≤ ∑ k, ∑ l, M k l * M l k
    refine sum_le_sum fun k _ => ?_
    calc
      M k k ^ 2 ≤ ∑ l, M k l ^ 2 :=
        single_le_sum (f := fun l => M k l ^ 2) (fun l _ => sq_nonneg _) (mem_univ k)
      _ = _ := sum_congr rfl fun l _ => by rw [← hM k l, pow_two]
  have hdiag' : M.trace ^ 2 ≤ (d : K) * ∑ k, M k k ^ 2 := by
    simpa [Matrix.trace, Matrix.diag] using hdiag
  exact hdiag'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

private theorem weighted_energy {I : Type*} [Fintype I] (w : I → K)
    (x : I → Fin d → K) (hx : ∀ i, x i ≠ 0) :
    (∑ i, w i) ^ 2 ≤
      (d : K) * ∑ i, ∑ j, (w i * w j) * overlap (x i) (x j) := by
  let S := ∑ i, w i • projector (x i)
  have hsym (k l : Fin d) : S k l = S l k := by
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, projector, vecMulVec_apply]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (x i k) (x i l)]
  have htrace : S.trace = ∑ i, w i := by
    simp [S, trace_sum, trace_smul, projector_trace (hx _), smul_eq_mul]
  have henergy : (S * S).trace = ∑ i, ∑ j, (w i * w j) * overlap (x i) (x j) := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc,
      mul_smul_comm, trace_smul, projector_trace_mul, smul_eq_mul, mul_assoc]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [overlap_comm (x j) (x i)]
  simpa [htrace, henergy] using trace_sq_le S hsym

private theorem one_extra_energy {A : Type*} [Fintype A] (x : A → Fin d → K) (y : Fin d → K)
    (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0) (a : K) :
    ((Fintype.card A : K) + a) ^ 2 ≤
      (d : K) *
        (offSum (fun i j => overlap (x i) (x j)) + Fintype.card A +
          2 * a * (∑ i, overlap (x i) y) + a ^ 2) := by
  let w : Option A → K := fun i => i.elim a (fun _ => 1)
  let z : Option A → Fin d → K := fun i => i.elim y x
  have hz (i : Option A) : z i ≠ 0 := by cases i; exacts [hy, hx _]
  have h := weighted_energy w z hz
  have hweight : (∑ i, w i) = (Fintype.card A : K) + a := by
    rw [Fintype.sum_option]
    simp [w, add_comm]
  have hsum : (∑ i, ∑ j, (w i * w j) * overlap (z i) (z j)) =
      offSum (fun i j => overlap (x i) (x j)) + Fintype.card A +
        2 * a * (∑ i, overlap (x i) y) + a ^ 2 := by
    simp_rw [Fintype.sum_option]
    simp only [w, z, Option.elim, overlap_self hy, mul_one, one_mul, sum_add_distrib]
    simp only [offSum, overlap_self (hx _), sum_const, card_univ, nsmul_eq_mul, mul_one, pow_two]
    simp only [← Finset.mul_sum]
    rw [show (∑ i, overlap y (x i)) = ∑ i, overlap (x i) y from
      sum_congr rfl (fun i _ => overlap_comm _ _)]
    ring
  rwa [hweight, hsum] at h


private theorem one_extra_energy_defect {A : Type*} [Fintype A]
    (x : A → Fin d → K) (y : Fin d → K) (hx : ∀ i, x i ≠ 0) (hy : y ≠ 0)
    (t m a : K) (hm : m = Fintype.card A) (hd : 1 < (d : K))
    (hcal : (m + a) / (d : K) = a + m * t) :
    (m + a) ^ 2 / (d : K) +
      (d : K) / ((d : K) - 1) * ((∑ i, overlap (x i) y) - m * t) ^ 2 ≤
      offSum (fun i j => overlap (x i) (x j)) + m +
        2 * a * (∑ i, overlap (x i) y) + a ^ 2 := by
  let u := offSum (fun i j => overlap (x i) (x j))
  let c := ∑ i, overlap (x i) y
  let s := c - m * t
  let step := (d : K) * s / ((d : K) - 1)
  have hd0 := zero_lt_one.trans hd
  have hdsub := sub_pos.mpr hd
  have hstep : ((d : K) - 1) * step = (d : K) * s := by
    dsimp only [step]
    field_simp
  have hvar : 0 ≤ (d : K) * (u + m + 2 * (a - step) * c + (a - step) ^ 2) -
      (m + a - step) ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [← hm, u, c, add_sub_assoc] using one_extra_energy x y hx hy (a - step)
  have hcal' := (div_eq_iff hd0.ne').mp hcal
  have hdiff : (d : K) * (u + m + 2 * (a - step) * c + (a - step) ^ 2) -
      (m + a - step) ^ 2 =
      (d : K) * (u + m + 2 * a * c + a ^ 2) - (m + a) ^ 2 -
        ((d : K) - 1) * step ^ 2 := by
    dsimp only [s] at hstep
    linear_combination (2 * step) * hcal' + (2 * step) * hstep
  rw [hdiff] at hvar
  have hscale : (d : K) * ((m + a) ^ 2 / (d : K) +
      (d : K) / ((d : K) - 1) * s ^ 2) = (m + a) ^ 2 +
      ((d : K) - 1) * step ^ 2 := by
    dsimp only [step]
    field_simp
  apply (mul_le_mul_iff_right₀ hd0).mp
  change (d : K) * ((m + a) ^ 2 / (d : K) +
      (d : K) / ((d : K) - 1) * s ^ 2) ≤
      (d : K) * (u + m + 2 * a * c + a ^ 2)
  rw [hscale]
  linarith only [hvar]


omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem offSum_eq_erase {A : Type*} [Fintype A] [DecidableEq A] (f : A → A → K) :
    offSum f = ∑ i : A, ∑ j ∈ (Finset.univ : Finset A).erase i, f i j := by
  have hsplit (i : A) : (∑ j, f i j) =
      (∑ j ∈ (Finset.univ : Finset A).erase i, f i j) + f i i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  simp only [offSum, hsplit, sum_add_distrib, add_sub_cancel_right]

private theorem projected_linear_lower {A B : Type*} [Fintype A] [Fintype B]
    (x : A → Fin d → K) (y : B → Fin d → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (t m b a r : K) (hm : m = Fintype.card A) (hb : b = Fintype.card B) (hbpos : 0 < b)
    (hd : 1 < (d : K)) (hcal : (m + a) / (d : K) = a + m * t) (hr : b * r = 2 * a) :
    (1 - t) * (m * (a - 1)) +
      (∑ j, (d : K) / ((d : K) - 1) * ((∑ i, overlap (x i) (y j)) - m * t) ^ 2) / b ≤
      offSum (fun i j => overlap (x i) (x j) - t) +
        r * (∑ i, ∑ j, (overlap (x i) (y j) - t)) := by
  let u := offSum (fun i j => overlap (x i) (x j))
  let v := ∑ i, ∑ j, overlap (x i) (y j)
  let defect := ∑ j, (d : K) / ((d : K) - 1) * ((∑ i, overlap (x i) (y j)) - m * t) ^ 2
  have hrow (j : B) : (m + a) ^ 2 / (d : K) +
      (d : K) / ((d : K) - 1) * ((∑ i, overlap (x i) (y j)) - m * t) ^ 2 ≤
        u + m + 2 * a * (∑ i, overlap (x i) (y j)) + a ^ 2 :=
    one_extra_energy_defect x (y j) hx (hy j) t m a hm hd hcal
  have hrows := sum_le_sum (s := (Finset.univ : Finset B)) fun j _ => hrow j
  have hcross : (∑ j, ∑ i, overlap (x i) (y j)) = v := by
    simp only [v]
    exact Finset.sum_comm
  have hrhs : (∑ j : B, (u + m + 2 * a * (∑ i, overlap (x i) (y j)) + a ^ 2)) =
      b * (u + m + a ^ 2 + r * v) := by
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hcross, ← hb]
    rw [mul_add, ← mul_assoc b r, hr]
    ring
  rw [hrhs] at hrows
  have hmean : (m + a) ^ 2 / (d : K) + defect / b ≤ u + m + a ^ 2 + r * v := by
    apply (mul_le_mul_iff_right₀ hbpos).mp
    have hcancel : b * (defect / b) = defect := by field_simp
    rw [mul_add, hcancel]
    simpa [sum_add_distrib, sum_const, nsmul_eq_mul, ← hb, defect] using hrows
  rw [pow_two, mul_div_assoc, hcal] at hmean
  have hu' : offSum (fun i j => overlap (x i) (x j) - t) =
      u - t * (m ^ 2 - m) := by
    simp only [offSum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hm, u]
    ring
  have hv' : (∑ i, ∑ j, (overlap (x i) (y j) - t)) = v - t * (m * b) := by
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hm, ← hb, v]
    ring
  have hc' : r * (t * (m * b)) = 2 * a * t * m := by
    calc
      _ = (b * r) * t * m := by ring
      _ = _ := by rw [hr]
  rw [hu', hv', mul_sub r v (t * (m * b)), hc']
  change (1 - t) * (m * (a - 1)) + defect / b ≤ _
  nlinarith only [hmean]

private theorem penalty_ge (t k : K) (ht : 0 < 1 - t) :
    k - t ≤ (1 - t) * penalty t k := by
  calc
    k - t = (1 - t) * ((k - t) / (1 - t)) := by
      field_simp
    _ ≤ (1 - t) * penalty t k := mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le

private theorem penalty_scaled_ge (t k r : K) (ht : 0 < 1 - t)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r * (k - t) ≤ (1 - t) * penalty t k := by
  rcases le_total (k - t) 0 with hn | hp
  · exact (mul_nonpos_of_nonneg_of_nonpos hr0 hn).trans
      (mul_nonneg ht.le (le_max_left _ _))
  · exact (by simpa using mul_le_mul_of_nonneg_right hr1 hp : r * (k - t) ≤ k - t).trans
      (penalty_ge t k ht)

/-- The positive-part penalty on ordered pairs originating in the first family obeys
the calibrated dimension bound. Cross overlaps away from the cutoff force strictness.
The quantitative lower bound includes the mean squared deviation of the cross sums. -/
theorem grouped_bound {A B : Type*} [Fintype A] [Fintype B]
    (x : A → Fin d → K) (y : B → Fin d → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hd : 1 < d) (t : K) (ht : (d : K) * t < 1)
    (hsize : 2 * addedWeight d t (Fintype.card A : K) ≤ (Fintype.card B : K)) :
    (Fintype.card A : K) * (addedWeight d t (Fintype.card A : K) - 1) ≤ total t x y ∧
    ((∃ i j, overlap (x i) (y j) ≠ t) →
      (Fintype.card A : K) * (addedWeight d t (Fintype.card A : K) - 1) < total t x y) ∧
    (Fintype.card A : K) * (addedWeight d t (Fintype.card A : K) - 1) +
      (∑ j, (d : K) / ((d : K) - 1) *
        ((∑ i, overlap (x i) (y j)) - (Fintype.card A : K) * t) ^ 2) /
        (Fintype.card B : K) / (1 - t) ≤ total t x y := by
  classical
  by_cases hEmpty : Fintype.card A = 0
  · let : IsEmpty A := Fintype.card_eq_zero_iff.mp hEmpty
    simp [total, offSum]
  let m : K := Fintype.card A
  let b : K := Fintype.card B
  let a := addedWeight d t m
  let r := (2 * a) / b
  change 2 * a ≤ b at hsize
  change m * (a - 1) ≤ total t x y ∧
    ((∃ i j, overlap (x i) (y j) ≠ t) → m * (a - 1) < total t x y) ∧
    m * (a - 1) + (∑ j, (d : K) / ((d : K) - 1) *
      ((∑ i, overlap (x i) (y j)) - m * t) ^ 2) / b / (1 - t) ≤ total t x y
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hEmpty)
  have hd1 : (1 : K) < d := by exact_mod_cast hd
  have hd0 : (0 : K) < d := zero_lt_one.trans hd1
  have ht0 : 0 < 1 - t := by
    have ht' : t < 1 / (d : K) := (lt_div_iff₀ hd0).mpr (by simpa [mul_comm] using ht)
    have ht'': 1 / (d : K) < (1 : K) := (div_lt_iff₀ hd0).mpr (by simpa using hd1)
    exact sub_pos.mpr (ht'.trans ht'')
  have ha : 0 < a :=
    div_pos (mul_pos hm (sub_pos.mpr ht)) (sub_pos.mpr hd1)
  have ha2 : 0 < 2 * a := mul_pos (by norm_num) ha
  have hb : 0 < b := ha2.trans_le hsize
  have hr0 : 0 < r := div_pos ha2 hb
  have hr1 : r ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using hsize)
  have hprod : b * r = 2 * a := by
    dsimp only [r]
    field_simp
  have hadd : ((d : K) - 1) * a = m * (1 - d * t) := by
    dsimp only [a, addedWeight]
    field_simp
  have hcal : (m + a) / (d : K) = a + m * t := by
    apply (div_eq_iff hd0.ne').mpr
    linear_combination -hadd
  let coeff : K := (d : K) / ((d : K) - 1)
  have hcoeff : 0 < coeff := div_pos hd0 (sub_pos.mpr hd1)
  let defect := ∑ j, coeff * ((∑ i, overlap (x i) (y j)) - m * t) ^ 2
  have hdefect : 0 ≤ defect / b :=
    div_nonneg (sum_nonneg fun _ _ => mul_nonneg hcoeff.le (sq_nonneg _)) hb.le
  have hraw := projected_linear_lower x y hx hy t m b a r rfl rfl hb hd1 hcal hprod
  change (1 - t) * (m * (a - 1)) + defect / b ≤ _ at hraw
  have hbase := (le_add_of_nonneg_right hdefect).trans hraw
  have hoff : offSum (fun i j => overlap (x i) (x j) - t) ≤
      (1 - t) * offSum (fun i j => penalty t (overlap (x i) (x j))) := by
    rw [offSum_eq_erase, offSum_eq_erase]
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => penalty_ge _ _ ht0
  have hcross (i : A) (j : B) :
      r * (overlap (x i) (y j) - t) ≤ (1 - t) * penalty t (overlap (x i) (y j)) :=
    penalty_scaled_ge _ _ _ ht0 hr0.le hr1
  have hweak : r * (∑ i, ∑ j, (overlap (x i) (y j) - t)) ≤
      (1 - t) * ∑ i, ∑ j, penalty t (overlap (x i) (y j)) := by
    simp only [mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => hcross i j
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ ht0).mp
    simpa only [total, mul_add] using hbase.trans (add_le_add hoff hweak)
  · rintro ⟨i, j, hij⟩
    apply (mul_lt_mul_iff_right₀ ht0).mp
    by_cases hnegative : ∃ p q, overlap (x p) (y q) < t
    · obtain ⟨p, q, hpq⟩ := hnegative
      have hpq' : r * (overlap (x p) (y q) - t) <
          (1 - t) * penalty t (overlap (x p) (y q)) :=
        (mul_neg_of_pos_of_neg hr0 (sub_neg.mpr hpq)).trans_le
          (mul_nonneg ht0.le (le_max_left _ _))
      have hstrict : r * (∑ i, ∑ j, (overlap (x i) (y j) - t)) <
          (1 - t) * ∑ i, ∑ j, penalty t (overlap (x i) (y j)) := by
        simp only [mul_sum]
        refine sum_lt_sum (fun p _ => sum_le_sum fun q _ => hcross p q) ⟨p, mem_univ p, ?_⟩
        exact sum_lt_sum (fun q _ => hcross p q) ⟨q, mem_univ q, hpq'⟩
      simpa only [total, mul_add] using hbase.trans_lt (add_lt_add_of_le_of_lt hoff hstrict)
    · have habove (i : A) (j : B) : t ≤ overlap (x i) (y j) :=
        le_of_not_gt (fun h => hnegative ⟨i, j, h⟩)
      have hs : m * t < ∑ i, overlap (x i) (y j) := by
        simpa [m, nsmul_eq_mul] using sum_lt_sum (s := (Finset.univ : Finset A))
          (fun i _ => habove i j) ⟨i, mem_univ i, lt_of_le_of_ne (habove i j) hij.symm⟩
      have hdpos : 0 < defect := (mul_pos hcoeff (pow_pos (sub_pos.mpr hs) 2)).trans_le
        (single_le_sum (f := fun j : B => coeff * ((∑ i, overlap (x i) (y j)) - m * t) ^ 2)
          (fun _ _ => mul_nonneg hcoeff.le (sq_nonneg _)) (mem_univ j))
      have hstrong := (lt_add_of_pos_right _ (div_pos hdpos hb)).trans_le hraw
      simpa only [total, mul_add] using hstrong.trans_le (add_le_add hoff hweak)
  · change m * (a - 1) + defect / b / (1 - t) ≤ total t x y
    apply (mul_le_mul_iff_right₀ ht0).mp
    have hnormalize : (1 - t) * (defect / b / (1 - t)) = defect / b := by
      field_simp
    rw [mul_add, hnormalize]
    simpa only [total, mul_add] using hraw.trans (add_le_add hoff hweak)

end D5.S3.QuantumBounds.Designs.GroupedFramePenalty
