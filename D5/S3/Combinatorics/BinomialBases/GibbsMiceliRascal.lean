/- GID: D5/S3/Combinatorics/BinomialBases/GibbsMiceliRascal
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinomialBases/GibbsMiceliRascal
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Gibbs and Miceli's generalized Rascal recurrence has an explicit interior correction, positive for j ≥ 1 and zero at j = 0 and on both edges. -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace D5.S3.Combinatorics.BinomialBases.GibbsMiceliRascal

open scoped BigOperators

private def dot {A : Type*} [Semiring A] (m : ℕ) (f g : ℕ → A) : A :=
  ∑ r ∈ Finset.range m, f r * g r

private def wedge {A : Type*} [Ring A] (f g : ℕ → A) (r s : ℕ) : A :=
  f r * g s - g r * f s

private def pairs {A : Type*} [AddCommMonoid A] (m : ℕ) (f : ℕ → ℕ → A) : A :=
  ∑ s ∈ Finset.range m, ∑ r ∈ Finset.range s, f r s

private theorem sum_wedge_mul {A : Type*} [CommRing A] (m : ℕ) (f g h i : ℕ → A) :
    (∑ r ∈ Finset.range m, wedge f g r m * wedge h i r m) =
      dot m f h * (g m * i m) - dot m g h * (f m * i m) -
      dot m f i * (g m * h m) + dot m g i * (f m * h m) := by
  unfold dot
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  unfold wedge
  ring

/-- The order-two Cauchy–Binet identity in paired-sum form. -/
private theorem paired_determinant {A : Type*} [CommRing A] (m : ℕ) (f g h i : ℕ → A) :
    dot m f h * dot m g i - dot m g h * dot m f i =
      pairs m (fun r s => wedge f g r s * wedge h i r s) := by
  induction m with
  | zero => simp [dot, pairs]
  | succ m ih =>
    have step (u v : ℕ → A) : dot (m + 1) u v = dot m u v + u m * v m := by
      exact Finset.sum_range_succ _ _
    have pairStep :
        pairs (m + 1) (fun r s => wedge f g r s * wedge h i r s) =
          pairs m (fun r s => wedge f g r s * wedge h i r s) +
            ∑ r ∈ Finset.range m, wedge f g r m * wedge h i r m := by
      exact Finset.sum_range_succ _ _
    rw [pairStep, ← ih, sum_wedge_mul, step, step, step, step]
    ring

/-- A binomial coefficient in the integer ring, with Mathlib's zero convention. -/
private def binom (t r : ℕ) : ℤ := t.choose r

/-- The truncated binomial sum in JIS Theorem 19 and arXiv Theorem 18. -/
private def rascalSum (j a b : ℕ) : ℤ := dot (j + 1) (binom a) (binom b)

/-- The adjacent-row minor with the smaller index in the first column. -/
private def diagonalMinor (t r s : ℕ) : ℤ := wedge (binom (t - 1)) (binom t) r s

private theorem binom_nonneg (t r : ℕ) : 0 ≤ binom t r := by
  exact Int.natCast_nonneg _

private theorem binom_gt {t r : ℕ} (h : t < r) : binom t r = 0 := by
  simp [binom, Nat.choose_eq_zero_of_lt h]

private theorem binom_adjacent {t r : ℕ} (ht : 0 < t) (hr : r ≤ t) :
    (t : ℤ) * binom (t - 1) r = ((t : ℤ) - r) * binom t r := by
  have h := Nat.choose_mul_succ_eq (t - 1) r
  rw [Nat.sub_add_cancel ht] at h
  unfold binom
  have h' : (((t - 1).choose r : ℕ) : ℤ) * (t : ℤ) =
      (t.choose r : ℤ) * ((t : ℤ) - r) := by
    exact_mod_cast h
  simpa only [mul_comm] using h'

private theorem diagonalMinor_scaled {t r s : ℕ} (ht : 0 < t) (hrs : r ≤ s) :
    (t : ℤ) * diagonalMinor t r s =
      ((s : ℤ) - r) * binom t r * binom t s := by
  by_cases hs : s ≤ t
  · unfold diagonalMinor wedge
    rw [mul_sub, ← mul_assoc, binom_adjacent ht (hrs.trans hs)]
    rw [mul_comm (binom t r) (binom (t - 1) s), ← mul_assoc (t : ℤ),
      binom_adjacent ht hs]
    ring
  · have hst : t < s := by omega
    have hpred : t - 1 < s := by omega
    simp [diagonalMinor, wedge, binom_gt hst, binom_gt hpred]

private theorem diagonalMinor_nonneg {t r s : ℕ} (ht : 0 < t) (hrs : r ≤ s) :
    0 ≤ diagonalMinor t r s := by
  have ht' : (0 : ℤ) < t := by exact_mod_cast ht
  have hrs' : (r : ℤ) ≤ s := by exact_mod_cast hrs
  have h : 0 ≤ (t : ℤ) * diagonalMinor t r s := by
    rw [diagonalMinor_scaled ht hrs]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hrs') (binom_nonneg t r))
      (binom_nonneg t s)
  exact nonneg_of_mul_nonneg_right h ht'

private theorem diagonalMinor_zero_one {t : ℕ} (ht : 0 < t) : diagonalMinor t 0 1 = 1 := by
  simp [diagonalMinor, wedge, binom, Nat.cast_sub (show 1 ≤ t from ht)]

/-- The correction in binomial coordinates, with precisely the cutoff pairs. -/
private def correctionSum (j a b : ℕ) : ℤ :=
  pairs (j + 1) (fun r s => diagonalMinor a r s * diagonalMinor b r s)

/-- The explicit weighted binomial formula with its positive denominator cleared. -/
private theorem correctionSum_scaled (j : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (a : ℤ) * b * correctionSum j a b =
      ∑ s ∈ Finset.range (j + 1), ∑ r ∈ Finset.range s,
        ((s : ℤ) - r) ^ 2 * binom a r * binom a s * binom b r * binom b s := by
  simp only [correctionSum, pairs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r hr
  have hrs := (Finset.mem_range.mp hr).le
  calc
    (a : ℤ) * b * (diagonalMinor a r s * diagonalMinor b r s) =
        ((a : ℤ) * diagonalMinor a r s) * ((b : ℤ) * diagonalMinor b r s) := by ring
    _ = _ := by rw [diagonalMinor_scaled ha hrs, diagonalMinor_scaled hb hrs]; ring

private theorem rascalSum_determinant (j a b : ℕ) :
    rascalSum j a b * rascalSum j (a - 1) (b - 1) -
      rascalSum j a (b - 1) * rascalSum j (a - 1) b = correctionSum j a b := by
  rw [mul_comm (rascalSum j a b)]
  exact paired_determinant (j + 1) (binom (a - 1)) (binom a) (binom (b - 1)) (binom b)

private theorem correctionColumn_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    0 ≤ ∑ r ∈ Finset.range s, diagonalMinor a r s * diagonalMinor b r s := by
  apply Finset.sum_nonneg
  intro r hr
  have hrs := (Finset.mem_range.mp hr).le
  exact mul_nonneg (diagonalMinor_nonneg ha hrs) (diagonalMinor_nonneg hb hrs)

private theorem correctionSum_nonneg (j : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ correctionSum j a b := by
  unfold correctionSum pairs
  exact Finset.sum_nonneg (fun s _ => correctionColumn_nonneg ha hb s)

private theorem correctionSum_pos {j a b : ℕ} (hj : 0 < j) (ha : 0 < a) (hb : 0 < b) :
    0 < correctionSum j a b := by
  unfold correctionSum pairs
  have hle := Finset.single_le_sum (fun s _ => correctionColumn_nonneg ha hb s)
    (Finset.mem_range.mpr (show 1 < j + 1 by omega))
  have hone : (∑ r ∈ Finset.range 1, diagonalMinor a r 1 * diagonalMinor b r 1) = 1 := by
    simp [diagonalMinor_zero_one ha, diagonalMinor_zero_one hb]
  rw [hone] at hle
  exact lt_of_lt_of_le (show (0 : ℤ) < 1 by decide) hle

private theorem rascalSum_pos (j a b : ℕ) : 0 < rascalSum j a b := by
  unfold rascalSum dot
  have hle := Finset.single_le_sum
    (fun r _ => mul_nonneg (binom_nonneg a r) (binom_nonneg b r))
    (Finset.mem_range.mpr (Nat.zero_lt_succ j))
  have hone : binom a 0 * binom b 0 = 1 := by simp [binom]
  rw [hone] at hle
  exact lt_of_lt_of_le (show (0 : ℤ) < 1 by decide) hle

private theorem rascalSum_left_edge (j b : ℕ) : rascalSum j 0 b = 1 := by
  unfold rascalSum dot
  rw [Finset.sum_eq_single 0]
  · simp [binom]
  · intro r _ hr
    simp [binom_gt (Nat.pos_of_ne_zero hr)]
  · simp

private theorem rascalSum_right_edge (j a : ℕ) : rascalSum j a 0 = 1 := by
  unfold rascalSum dot
  rw [Finset.sum_eq_single 0]
  · simp [binom]
  · intro r _ hr
    simp [binom_gt (Nat.pos_of_ne_zero hr)]
  · simp

/-- The paper's triangle with signed indices and zero extension. -/
def rascal (n k j : ℤ) : ℤ :=
  if 0 ≤ j ∧ 0 ≤ k ∧ k ≤ n then rascalSum j.toNat k.toNat (n - k).toNat else 0

/-- The natural-valued correction, set to zero outside the interior. -/
def correction (n k j : ℤ) : ℕ :=
  if 0 ≤ j ∧ 0 < k ∧ k < n then
    (correctionSum j.toNat k.toNat (n - k).toNat).toNat
  else 0

private theorem correction_eq_sum (n k j : ℤ) (hk : 0 < k) (hkn : k < n) (hj : 0 ≤ j) :
    (correction n k j : ℤ) = correctionSum j.toNat k.toNat (n - k).toNat := by
  have hnonneg := correctionSum_nonneg j.toNat (show 0 < k.toNat by omega)
    (show 0 < (n - k).toNat by omega)
  rw [correction, ite_eq_left ⟨hj, hk, hkn⟩, Int.toNat_of_nonneg hnonneg]

private theorem interior_cross (n k j : ℤ) (hk : 0 < k) (hkn : k < n) (hj : 0 ≤ j) :
    rascal n k j * rascal (n - 2) (k - 1) j =
      rascal (n - 1) k j * rascal (n - 1) (k - 1) j + correction n k j := by
  have h := rascalSum_determinant j.toNat k.toNat (n - k).toNat
  rw [correction_eq_sum n k j hk hkn hj]
  have h1 : (k - 1).toNat = k.toNat - 1 := by omega
  have h2 : (n - 2 - (k - 1)).toNat = (n - k).toNat - 1 := by omega
  have h3 : (n - 1 - k).toNat = (n - k).toNat - 1 := by omega
  have h4 : (n - 1 - (k - 1)).toNat = (n - k).toNat := by omega
  have hmain : 0 ≤ j ∧ 0 ≤ k ∧ k ≤ n := ⟨hj, hk.le, hkn.le⟩
  have hDenominator : 0 ≤ j ∧ 0 ≤ k - 1 ∧ k - 1 ≤ n - 2 := ⟨hj, by omega, by omega⟩
  have hRightParent : 0 ≤ j ∧ 0 ≤ k ∧ k ≤ n - 1 := ⟨hj, hk.le, by omega⟩
  have hLeftParent : 0 ≤ j ∧ 0 ≤ k - 1 ∧ k - 1 ≤ n - 1 := ⟨hj, by omega, by omega⟩
  simp only [rascal, ite_eq_left hmain, ite_eq_left hDenominator,
    ite_eq_left hRightParent, ite_eq_left hLeftParent, h1, h2, h3, h4]
  omega

private theorem boundary (n j : ℤ) (hn : 2 ≤ n) (hj : 0 ≤ j) :
    rascal n 0 j = 1 ∧ rascal n n j = 1 ∧
    rascal (n - 2) (0 - 1) j = 0 ∧ rascal (n - 2) (n - 1) j = 0 ∧
    correction n 0 j = 0 ∧ correction n n j = 0 := by
  have hn0 : 0 ≤ n := by omega
  have hright : ¬ n - 1 ≤ n - 2 := by omega
  simp [rascal, correction, hj, hn0, hright, rascalSum_left_edge, rascalSum_right_edge]

/-- The cross-multiplied recurrence on the entire triangle for nonnegative cutoffs. -/
private theorem cross_multiplied (n k j : ℤ) (hn : 2 ≤ n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hj : 0 ≤ j) :
    rascal n k j * rascal (n - 2) (k - 1) j =
      rascal (n - 1) k j * rascal (n - 1) (k - 1) j + correction n k j := by
  rcases eq_or_lt_of_le hk with he | hk'
  · subst k
    have hz : rascal (n - 1) (0 - 1) j = 0 := by simp [rascal]
    simp only [(boundary n j hn hj).2.2.1, (boundary n j hn hj).2.2.2.2.1,
      hz, mul_zero, zero_add, Nat.cast_zero]
  · rcases eq_or_lt_of_le hkn with he | hkn'
    · subst k
      have hz : rascal (n - 1) n j = 0 := by
        simp [rascal, show ¬ n ≤ n - 1 by omega]
      simp only [(boundary n j hn hj).2.2.2.1, (boundary n j hn hj).2.2.2.2.2,
        hz, mul_zero, zero_mul, zero_add, Nat.cast_zero]
    · exact interior_cross n k j hk' hkn' hj

private theorem denominator_pos (n k j : ℤ) (hk : 0 < k) (hkn : k < n) (hj : 0 ≤ j) :
    0 < rascal (n - 2) (k - 1) j := by
  rw [rascal, ite_eq_left ⟨hj, by omega, by omega⟩]
  exact rascalSum_pos _ _ _

private theorem correction_pos (n k j : ℤ) (hk : 0 < k) (hkn : k < n) (hj : 0 < j) :
    0 < correction n k j := by
  have hE := correction_eq_sum n k j hk hkn hj.le
  have h := correctionSum_pos
    (show 0 < j.toNat by omega) (show 0 < k.toNat by omega)
    (show 0 < (n - k).toNat by omega)
  omega

/-- The source quotient interpreted in the rationals on every interior input. -/
private theorem interior_quotient (n k j : ℤ) (hk : 0 < k) (hkn : k < n) (hj : 0 ≤ j) :
    (rascal n k j : ℚ) =
      ((rascal (n - 1) k j : ℚ) * (rascal (n - 1) (k - 1) j : ℚ) + (correction n k j : ℚ)) /
        (rascal (n - 2) (k - 1) j : ℚ) := by
  have hd : (rascal (n - 2) (k - 1) j : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos n k j hk hkn hj).ne'
  apply (eq_div_iff hd).2
  exact_mod_cast interior_cross n k j hk hkn hj

/-- The amended Rascal recurrence for nonnegative cutoffs, in product form on the
triangle and quotient form in the interior. The correction has an explicit weighted
binomial sum in the interior. It is positive there for j ≥ 1 and vanishes at j = 0. -/
theorem result :
    (∀ n k j : ℤ, 2 ≤ n → 0 ≤ k → k ≤ n → 0 ≤ j →
      rascal n k j * rascal (n - 2) (k - 1) j =
        rascal (n - 1) k j * rascal (n - 1) (k - 1) j + correction n k j) ∧
    (∀ n j : ℤ, 2 ≤ n → 0 ≤ j →
      rascal (n - 2) (-1) j = 0 ∧ rascal (n - 2) (n - 1) j = 0 ∧
      correction n 0 j = 0 ∧ correction n n j = 0) ∧
    (∀ n k j : ℤ, 1 ≤ k → k < n → 0 ≤ j →
      0 < rascal (n - 2) (k - 1) j ∧
      (rascal n k j : ℚ) =
        ((rascal (n - 1) k j : ℚ) * (rascal (n - 1) (k - 1) j : ℚ) +
          (correction n k j : ℚ)) / (rascal (n - 2) (k - 1) j : ℚ) ∧
      k * (n - k) * (correction n k j : ℤ) =
        ∑ s ∈ Finset.range (j.toNat + 1), ∑ r ∈ Finset.range s,
          ((s : ℤ) - r) ^ 2 * (k.toNat.choose r : ℤ) * (k.toNat.choose s : ℤ) *
            ((n - k).toNat.choose r : ℤ) * ((n - k).toNat.choose s : ℤ)) ∧
    (∀ n k j : ℤ, 1 ≤ k → k < n → 1 ≤ j → 0 < correction n k j) ∧
    (∀ n k : ℤ, correction n k 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k j hn hk hkn hj
    exact cross_multiplied n k j hn hk hkn hj
  · intro n j hn hj
    simpa only [zero_sub] using (boundary n j hn hj).2.2
  · intro n k j hk hkn hj
    have hk' : 0 < k := by omega
    refine ⟨denominator_pos n k j hk' hkn hj, interior_quotient n k j hk' hkn hj, ?_⟩
    rw [correction_eq_sum n k j hk' hkn hj]
    have weighted := correctionSum_scaled j.toNat (show 0 < k.toNat by omega)
      (show 0 < (n - k).toNat by omega)
    unfold binom at weighted
    rw [Int.toNat_of_nonneg hk'.le, Int.toNat_of_nonneg (by omega : 0 ≤ n - k)] at weighted
    exact weighted
  · intro n k j hk hkn hj
    exact correction_pos n k j (by omega) hkn (by omega)
  · intro n k
    simp [correction, correctionSum, pairs]

end D5.S3.Combinatorics.BinomialBases.GibbsMiceliRascal
