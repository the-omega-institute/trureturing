/- GID: D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Either neighboring displacement cutoff determines the bounded parking counts at every size. -/
import D5.S3.Combinatorics.Parking.IntervalParkingSplit
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Cast

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs


open PowerSeries
open scoped BigOperators


abbrev Series := PowerSeries ℚ

noncomputable def correction (j : ℕ) (F : Series) : Series :=
  PowerSeries.mk fun k => ((j - k : ℕ) : ℚ) * coeff k F

private def split (j : ℕ) (F : Series) : Prop :=
  constantCoeff F = 1 ∧
    derivative F = ((j + 1 : ℕ) * F - correction j F) * F

private theorem reciprocal (j : ℕ) (F : Series) (h : split j F) :
    derivative F⁻¹ = correction j F * F⁻¹ - (j + 1 : ℕ) := by
  have unit : F * F⁻¹ = 1 := PowerSeries.mul_inv_cancel F (by rw [h.1]; exact one_ne_zero)
  rw [derivative_inv', h.2]
  calc
    _ = correction j F * F⁻¹ * (F * F⁻¹) - (j + 1 : ℕ) * (F * F⁻¹)^2 := by ring
    _ = _ := by rw [unit]; ring

private theorem correction_eq (j : ℕ) (F G : Series)
    (eq : ∀ k < j, coeff k F = coeff k G) :
    correction j F = correction j G := by
  ext k
  simp only [correction, coeff_mk]
  by_cases hk : k < j
  · rw [eq k hk]
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hk)]

private theorem unique_linear (P B H K : Series)
    (hH : derivative H = P * H + B) (hK : derivative K = P * K + B)
    (hc : constantCoeff H = constantCoeff K) : H = K := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using hc
    | succ n =>
      have hh := congrArg (coeff n) hH
      have hk := congrArg (coeff n) hK
      rw [coeff_derivative, map_add, coeff_mul] at hh hk
      have eq : ∑ p ∈ Finset.antidiagonal n, coeff p.1 P * coeff p.2 H =
          ∑ p ∈ Finset.antidiagonal n, coeff p.1 P * coeff p.2 K := by
        apply Finset.sum_congr rfl
        intro p hp
        have hs := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      rw [eq, ← hk] at hh
      exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) hh

private theorem neighbor (j : ℕ) (F G : Series) (hF : split j F) (hG : split (j+1) G)
    (eq : ∀ k < j+1, coeff k F = coeff k G) :
    let H := G⁻¹ - F⁻¹
    let S := correction (j+1) F - correction j F
    constantCoeff H = 0 ∧
    derivative H = correction (j+1) F * H + (S * F⁻¹ - 1) ∧
    derivative H = correction j G * H + (S * G⁻¹ - 1) := by
  have e1 := correction_eq (j+1) F G eq
  have e0 := correction_eq j F G (fun k hk => eq k (Nat.lt_succ_of_lt hk))
  dsimp only
  refine ⟨by simp [constantCoeff_inv, hF.1, hG.1], ?_, ?_⟩
  · rw [map_sub, reciprocal _ _ hG, reciprocal _ _ hF, ← e1]
    push_cast
    ring
  · rw [map_sub, reciprocal _ _ hG, reciprocal _ _ hF, ← e1, ← e0]
    push_cast
    ring

noncomputable def egf (count : ℕ → ℕ) : Series :=
  PowerSeries.mk fun n => (count n : ℚ) / (n.factorial : ℚ)

private theorem coeff_factorial_pos (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

private theorem egf_split (j : ℕ) (count : ℕ → ℕ) (h : lastCar j count) : split j (egf count) := by
  refine ⟨by simp [egf, ← coeff_zero_eq_constantCoeff_apply, h.1], ?_⟩
  ext n
  have factor := coeff_factorial_pos n
  apply mul_left_cancel₀ factor
  rw [coeff_derivative, coeff_mul, Finset.mul_sum]
  simp only [egf, coeff_mk, map_sub, coeff_natCast_mul, correction]
  have lhs : (n.factorial : ℚ) * ((count (n + 1) : ℚ) / ((n + 1).factorial : ℚ)
      * ((n : ℚ) + 1)) = (count (n + 1) : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [lhs, h.2 n, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro ab hab
  have hsum := Finset.mem_antidiagonal.mp hab
  have hd : n - ab.1 = ab.2 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial (n := n) (k := ab.1)
    (by omega)
  rw [hd] at hchoose
  have hchooseQ : (n.choose ab.1 : ℚ) * (ab.1.factorial : ℚ) *
      (ab.2.factorial : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hchoose
  have hmin : min ((ab.1 : ℚ) + 1) ((j : ℚ) + 1) =
      (j : ℚ) + 1 - ((j - ab.1 : ℕ) : ℚ) := by
    by_cases hi : ab.1 ≤ j
    · have hle : (ab.1 : ℚ) ≤ j := by exact_mod_cast hi
      rw [min_eq_left (by linarith), Nat.cast_sub hi]
      ring
    · have hg : j ≤ ab.1 := by omega
      have hle : (j : ℚ) ≤ ab.1 := by exact_mod_cast hg
      rw [min_eq_right (by linarith), Nat.sub_eq_zero_of_le hg]
      simp
  push_cast
  rw [← hchooseQ, hmin]
  field_simp [coeff_factorial_pos]

private theorem share_prefix (j : ℕ) (count next : ℕ → ℕ)
    (h : lastCar j count) (hnext : lastCar (j + 1) next) :
    ∀ k < j + 1, count k = next k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => exact h.1.trans hnext.1.symm
    | succ n =>
      rw [h.2 n, hnext.2 n]
      apply Finset.sum_congr rfl
      intro ab hab
      have hsum := Finset.mem_antidiagonal.mp hab
      rw [ih ab.1 (by omega) (by omega), ih ab.2 (by omega) (by omega)]
      rw [min_eq_left (by omega), min_eq_left (by omega)]

private theorem adjacent_counts (j : ℕ) (count next : ℕ → ℕ) (h : lastCar j count)
    (hnext : lastCar (j+1) next) :
    let F := egf count
    let G := egf next
    let S := correction (j+1) F - correction j F
    (∃! H : Series, constantCoeff H = 0 ∧
      derivative H = correction (j+1) F * H + (S * F⁻¹ - 1)) ∧
    (∃! H : Series, constantCoeff H = 0 ∧
      derivative H = correction j G * H + (S * G⁻¹ - 1)) := by
  have prefixEq : ∀ k < j+1, coeff k (egf count) = coeff k (egf next) := by
    intro k hk
    simp [egf, share_prefix j count next h hnext k hk]
  have relations := neighbor j (egf count) (egf next) (egf_split j count h)
    (egf_split (j+1) next hnext) prefixEq
  dsimp only at relations ⊢
  refine ⟨⟨(egf next)⁻¹ - (egf count)⁻¹, ⟨relations.1, relations.2.1⟩, ?_⟩,
    ⟨(egf next)⁻¹ - (egf count)⁻¹, ⟨relations.1, relations.2.2⟩, ?_⟩⟩
  · intro H hH
    exact unique_linear _ _ _ _ hH.2 relations.2.1 (hH.1.trans relations.1.symm)
  · intro H hH
    exact unique_linear _ _ _ _ hH.2 relations.2.2 (hH.1.trans relations.1.symm)



open PowerSeries




private theorem recover (F : Series) (h : constantCoeff F = 1) : F = F⁻¹⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp [constantCoeff_inv, h])).mpr
  exact PowerSeries.mul_inv_cancel F (by simp [h])

private theorem next_cutoff (j : ℕ) (count next : ℕ → ℕ) (h : lastCar j count)
    (hnext : lastCar (j+1) next) :
    let F := egf count
    let G := egf next
    let S := correction (j+1) F - correction j F
    ∃! H : Series, (constantCoeff H = 0 ∧
      derivative H = correction (j+1) F * H + (S * F⁻¹ - 1)) ∧
      G = (F⁻¹ + H)⁻¹ := by
  have hbase := egf_split j count h
  have hmore := egf_split (j+1) next hnext
  have hcommon : ∀ k < j + 1, coeff k (egf count) = coeff k (egf next) := by
    intro k hk
    simp [egf, share_prefix j count next h hnext k hk]
  have eq := neighbor j _ _ hbase hmore hcommon
  obtain ⟨H, hH, uniqueH⟩ := (adjacent_counts j count next h hnext).1
  refine ⟨H, ⟨hH, ?_⟩, ?_⟩
  · have value := uniqueH ((egf next)⁻¹ - (egf count)⁻¹) ⟨eq.1, eq.2.1⟩
    rw [← value, add_sub_cancel]
    exact recover _ hmore.1
  · intro K hK
    exact uniqueH K hK.1

private theorem previous_cutoff (j : ℕ) (count next : ℕ → ℕ) (h : lastCar j count)
    (hnext : lastCar (j+1) next) :
    let F := egf count
    let G := egf next
    let S := correction (j+1) G - correction j G
    ∃! H : Series, (constantCoeff H = 0 ∧
      derivative H = correction j G * H + (S * G⁻¹ - 1)) ∧
      F = (G⁻¹ - H)⁻¹ := by
  have hbase := egf_split j count h
  have hmore := egf_split (j+1) next hnext
  have hcommon : ∀ k < j + 1, coeff k (egf count) = coeff k (egf next) := by
    intro k hk
    simp [egf, share_prefix j count next h hnext k hk]
  have eq := neighbor j _ _ hbase hmore hcommon
  obtain ⟨H, hH, uniqueH⟩ := (adjacent_counts j count next h hnext).2
  have c0 := correction_eq j (egf count) (egf next) (fun k hk => hcommon k (by omega))
  have c1 := correction_eq (j+1) (egf count) (egf next) hcommon
  refine ⟨H, ⟨?_, ?_⟩, ?_⟩
  · simpa only [c0, c1] using hH
  · have value := uniqueH ((egf next)⁻¹ - (egf count)⁻¹) ⟨eq.1, eq.2.2⟩
    rw [← value, sub_sub_cancel]
    exact recover _ hbase.1
  · intro K hK
    apply uniqueH
    simpa only [c0, c1] using hK.1


open PowerSeries in
theorem result (limit : Nat) :
    let F := egf (count limit)
    let G := egf (count (limit + 1))
    (∃! H : Series, (constantCoeff H = 0 ∧
      derivative H = correction (limit + 1) F * H +
        ((correction (limit + 1) F - correction limit F) * F⁻¹ - 1)) ∧
      G = (F⁻¹ + H)⁻¹) ∧
    (∃! H : Series, (constantCoeff H = 0 ∧
      derivative H = correction limit G * H +
        ((correction (limit + 1) G - correction limit G) * G⁻¹ - 1)) ∧
      F = (G⁻¹ - H)⁻¹) :=
  ⟨next_cutoff limit (count limit) (count (limit+1)) (actual_last_car limit)
      (actual_last_car (limit+1)),
    previous_cutoff limit (count limit) (count (limit+1)) (actual_last_car limit)
      (actual_last_car (limit+1))⟩

end D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
