/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/RationalCHSHCutoff
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/RationalCHSHCutoff
   mirror-E: none(waiver:kernel-checked-primitive-pythagorean-cutoff)
   anchors: []
   utility: none
   digest: At any integer hypotenuse cutoff, the last Pell rung attains the maximal planar rational CHSH score. -/

import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic

/-! Omega original. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff

/-! ### Unimodular cone bound -/

private noncomputable def imbalance (m n : ℝ) : ℝ :=
  (m ^ 2 - 2 * m * n - n ^ 2) / (m ^ 2 + n ^ 2)

private def determinant (a b c d : ℤ) : ℤ := a * d - b * c

private def pellDelta (m n : ℤ) : ℤ := determinant m n (m + n) (m - n)

private theorem imbalance_lt_iff {m n x y : ℝ}
    (hm : 0 < m) (hn : 0 ≤ n)
    (hx : 0 < x) (hy : 0 ≤ y) (hxy : y < x) :
    imbalance m n < imbalance x y ↔ m * y < n * x := by
  have hsum_m : 0 < m ^ 2 + n ^ 2 := by positivity
  have hsum_x : 0 < x ^ 2 + y ^ 2 := by positivity
  unfold imbalance
  rw [div_lt_div_iff₀ hsum_m hsum_x]
  have factor :
      (x ^ 2 - 2 * x * y - y ^ 2) * (m ^ 2 + n ^ 2) -
          (m ^ 2 - 2 * m * n - n ^ 2) * (x ^ 2 + y ^ 2) =
        2 * (n * x - m * y) * (m * x + m * y + n * (x - y)) := by ring
  have hpos : 0 < m * x + m * y + n * (x - y) := by positivity
  constructor
  · intro h
    by_contra! hle
    have hmul := mul_nonpos_of_nonpos_of_nonneg
      (show 2 * (n * x - m * y) ≤ 0 by linarith) hpos.le
    linarith
  · intro h
    have hmul := mul_pos (show 0 < 2 * (n * x - m * y) by linarith) hpos
    linarith

private theorem imbalance_reflection {m n : ℝ} (hm : 0 < m) (hn : 0 ≤ n) :
    imbalance (m + n) (m - n) = -imbalance m n := by
  have h1 : 0 < (m + n) ^ 2 + (m - n) ^ 2 := by
    exact add_pos_of_pos_of_nonneg (pow_pos (by linarith) _) (sq_nonneg _)
  have h2 : 0 < m ^ 2 + n ^ 2 := by positivity
  unfold imbalance
  field_simp [h1.ne', h2.ne']
  ring

/-- A point strictly between two unimodular rays has positive integral
coordinates in their ordered basis. -/
private theorem integral_cone_coordinates {a b c d x y : ℤ}
    (hunit : |determinant a b c d| = 1)
    (hla : 0 < determinant x y c d * determinant a b c d)
    (hlb : 0 < determinant a b x y * determinant a b c d) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧
      x = u * a + v * c ∧ y = u * b + v * d := by
  let delta := determinant a b c d
  have hsq : delta ^ 2 = 1 := by
    by_cases h : 0 ≤ delta
    · have he : delta = 1 := (abs_of_nonneg h).symm.trans hunit
      simp [he]
    · have he : delta = -1 := by
        rw [abs_of_nonpos (le_of_not_ge h)] at hunit
        omega
      simp [he]
  refine ⟨determinant x y c d * delta, determinant a b x y * delta, hla, hlb, ?_, ?_⟩
  · calc
      x = x * delta ^ 2 := by simp [hsq]
      _ = _ := by dsimp [determinant, delta]; ring
  · calc
      y = y * delta ^ 2 := by simp [hsq]
      _ = _ := by dsimp [determinant, delta]; ring

private theorem cast_delta (m n : ℤ) :
    (pellDelta m n : ℝ) = (m : ℝ) ^ 2 - 2 * m * n - n ^ 2 := by
  unfold pellDelta determinant
  push_cast
  ring

private theorem pell_improvement_coordinates {m n x y : ℤ}
    (hn : 0 < n) (hmn : n < m) (hy : 0 < y) (hxy : y < x)
    (hunit : |pellDelta m n| = 1)
    (hbetter : |imbalance (x : ℝ) y| < |imbalance (m : ℝ) n|) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧
      x = u * m + v * (m + n) ∧ y = u * n + v * (m - n) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmnr : (n : ℝ) < m := by exact_mod_cast hmn
  have hxr : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hyr : 0 < (y : ℝ) := by exact_mod_cast hy
  have hxyr : (y : ℝ) < x := by exact_mod_cast hxy
  have hrefl := imbalance_reflection hm hnr.le
  have cmp_base := imbalance_lt_iff hm hnr.le hxr hyr.le hxyr
  have cmp_base_swap := imbalance_lt_iff hxr hyr.le hm hnr.le hmnr
  have cmp_reflect := imbalance_lt_iff
    (show 0 < (m : ℝ) + n by positivity) (show 0 ≤ (m : ℝ) - n by linarith)
    hxr hyr.le hxyr
  have cmp_reflect_swap := imbalance_lt_iff hxr hyr.le
    (show 0 < (m : ℝ) + n by positivity) (show 0 ≤ (m : ℝ) - n by linarith)
    (show (m : ℝ) - n < m + n by linarith)
  have signs : pellDelta m n = 1 ∨ pellDelta m n = -1 := by
    by_cases h : 0 ≤ pellDelta m n
    · exact Or.inl ((abs_of_nonneg h).symm.trans hunit)
    · exact Or.inr (by rw [abs_of_nonpos (le_of_not_ge h)] at hunit; omega)
  suffices hc :
      0 < determinant x y (m + n) (m - n) * pellDelta m n ∧
        0 < determinant m n x y * pellDelta m n from
    integral_cone_coordinates hunit hc.1 hc.2
  rcases signs with hd | hd
  · have hpos : 0 < imbalance (m : ℝ) n := by
      apply div_pos _ (by positivity)
      rw [← cast_delta, hd]
      norm_num
    rw [abs_of_pos hpos] at hbetter
    obtain ⟨hl, hu⟩ := abs_lt.mp hbetter
    have hright := cmp_base_swap.mp hu
    have hleft := cmp_reflect.mp (hrefl ▸ hl)
    constructor
    · rw [hd, mul_one, determinant]
      rw [mul_comm x, mul_comm y]
      exact sub_pos.mpr (by exact_mod_cast hleft)
    · rw [hd, mul_one, determinant]
      rw [mul_comm m, mul_comm n]
      exact sub_pos.mpr (by exact_mod_cast hright)
  · have hneg : imbalance (m : ℝ) n < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      rw [← cast_delta, hd]
      norm_num
    rw [abs_of_neg hneg] at hbetter
    obtain ⟨hl, hu⟩ := abs_lt.mp hbetter
    rw [neg_neg] at hl
    have hright := cmp_base.mp hl
    have hleft := cmp_reflect_swap.mp (hrefl ▸ hu)
    constructor
    · rw [hd, mul_neg_one, neg_pos, determinant]
      exact sub_neg.mpr (by exact_mod_cast hleft)
    · rw [hd, mul_neg_one, neg_pos, determinant]
      exact sub_neg.mpr (by exact_mod_cast hright)

private theorem pell_hypotenuse_cutoff {m n x y : ℤ}
    (hn : 0 < n) (hmn : n < m) (hy : 0 < y) (hxy : y < x)
    (hunit : |pellDelta m n| = 1)
    (hbetter : |imbalance (x : ℝ) y| < |imbalance (m : ℝ) n|) :
    (2 * m + n) ^ 2 + m ^ 2 ≤ x ^ 2 + y ^ 2 := by
  obtain ⟨u, v, hu, hv, hxeq, hyeq⟩ :=
    pell_improvement_coordinates hn hmn hy hxy hunit hbetter
  have hx : 2 * m + n ≤ x := by
    rw [hxeq]
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ u by omega) (show 0 ≤ m by omega)
    have h2 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ v by omega) (show 0 ≤ m + n by omega)
    linarith
  have hy' : m ≤ y := by
    rw [hyeq]
    have h1 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ u by omega) hn.le
    have h2 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ v by omega) (show 0 ≤ m - n by omega)
    linarith
  exact add_le_add (pow_le_pow_left₀ (by omega) hx 2) (pow_le_pow_left₀ (by omega) hy' 2)

private theorem pell_step_delta (m n : ℤ) : pellDelta (2 * m + n) m = -pellDelta m n := by
  unfold pellDelta determinant
  ring

/-! ### Pell parameters and the cutoff rung -/

def params : ℕ → ℤ × ℤ
  | 0 => (2, 1)
  | k + 1 => (2 * (params k).1 + (params k).2, (params k).1)

def height (k : ℕ) : ℤ := (params k).1 ^ 2 + (params k).2 ^ 2

private theorem params_good (k : ℕ) :
    0 < (params k).2 ∧ (params k).2 < (params k).1 ∧
    |pellDelta (params k).1 (params k).2| = 1 := by
  induction k with
  | zero => norm_num [params, pellDelta, determinant]
  | succ k ih =>
    rcases ih with ⟨hn, hmn, hdet⟩
    simpa only [params, pell_step_delta, abs_neg, hdet, and_true] using
      (show 0 < (params k).1 ∧ (params k).1 < 2 * (params k).1 + (params k).2 by omega)

private theorem height_succ (k : ℕ) : height k < height (k + 1) := by
  obtain ⟨hn, hmn, _⟩ := params_good k
  let m : ℤ := (params k).1
  let n : ℤ := (params k).2
  change m ^ 2 + n ^ 2 < (2 * m + n) ^ 2 + m ^ 2
  have hm : 0 < m := hn.trans hmn
  have h : n < 2 * m + n := by omega
  have hsq := (pow_lt_pow_left₀ h hn.le (by decide : 2 ≠ 0))
  linarith

private theorem height_floor (k : ℕ) : 5 + (k : ℤ) ≤ height k := by
  induction k with
  | zero => norm_num [height, params]
  | succ k ih =>
    have step := height_succ k
    push_cast
    omega

private theorem exists_exceeded (C : ℤ) : ∃ k : ℕ, C < height (k + 1) := by
  refine ⟨C.toNat, ?_⟩
  have bound := height_floor (C.toNat + 1)
  omega

noncomputable def cutoffRung (C : ℤ) : ℕ := by
  classical
  exact Nat.find (exists_exceeded C)

private theorem cutoffRung_spec (C : ℤ) (hC : 5 ≤ C) :
    height (cutoffRung C) ≤ C ∧ C < height (cutoffRung C + 1) := by
  classical
  have last := Nat.find_spec (exists_exceeded C)
  have lastEq : Nat.find (exists_exceeded C) = cutoffRung C := rfl
  rw [lastEq] at last
  refine ⟨?_, last⟩
  by_cases hz : cutoffRung C = 0
  · simpa [hz, height, params] using hC
  · have previous : cutoffRung C - 1 < cutoffRung C := by omega
    have h := Nat.find_min (exists_exceeded C) (m := cutoffRung C - 1) (lastEq.symm ▸ previous)
    have index : cutoffRung C - 1 + 1 = cutoffRung C := by omega
    exact le_of_not_gt (index ▸ h)

noncomputable def cutoffValue (C : ℤ) : ℝ := 8 - 4 / (height (cutoffRung C) : ℝ) ^ 2

private theorem imbalance_at_height (k : ℕ) :
    |imbalance ((params k).1 : ℝ) ((params k).2 : ℝ)| = 1 / (height k : ℝ) := by
  obtain ⟨hn, hmn, hdet⟩ := params_good k
  have hpositive : (0 : ℝ) < (height k : ℝ) := by
    exact_mod_cast (show 0 < height k from lt_of_lt_of_le (by omega) (height_floor k))
  unfold imbalance
  rw [abs_div, show ((params k).1 : ℝ) ^ 2 - 2 * ((params k).1 : ℝ) * ((params k).2 : ℝ) -
      ((params k).2 : ℝ) ^ 2 = (pellDelta (params k).1 (params k).2 : ℝ) by
        unfold pellDelta determinant
        push_cast
        ring]
  have hd : |(pellDelta (params k).1 (params k).2 : ℝ)| = 1 := by exact_mod_cast hdet
  have hheight : ((params k).1 : ℝ) ^ 2 + ((params k).2 : ℝ) ^ 2 = (height k : ℝ) := by
    unfold height
    push_cast
    rfl
  rw [hheight, hd, abs_of_pos hpositive]

private theorem cutoff_imbalance_lower (C : ℤ) (hC : 5 ≤ C)
    {x y : ℤ} (hy : 0 < y) (hxy : y < x) (hcut : x ^ 2 + y ^ 2 ≤ C) :
    1 / (height (cutoffRung C) : ℝ) ≤ |imbalance (x : ℝ) (y : ℝ)| := by
  rw [← imbalance_at_height]
  by_contra h
  have hbetter := lt_of_not_ge h
  set k := cutoffRung C
  obtain ⟨hn, hmn, hunit⟩ := params_good k
  have step := pell_hypotenuse_cutoff hn hmn hy hxy hunit hbetter
  have bound : C < height (k + 1) := (cutoffRung_spec C hC).2
  change height (k + 1) ≤ x ^ 2 + y ^ 2 at step
  exact (lt_irrefl C) (bound.trans_le (step.trans hcut))

/-! ### Positive primitive triples -/

/-- Euclid's parameters for a positive primitive integer Pythagorean triple. -/
private theorem positive_primitive_euclid {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2)
    (hcoprime : Int.gcd a b = 1) :
    ∃ m n : ℤ, 0 < n ∧ n < m ∧ c = m ^ 2 + n ^ 2 ∧
      ((a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n) ∨
        (a = 2 * m * n ∧ b = m ^ 2 - n ^ 2)) := by
  have ht : PythagoreanTriple a b c := by simpa [PythagoreanTriple, pow_two] using hpyth
  obtain ⟨s, t, legs, hsum, _, _⟩ := PythagoreanTriple.coprime_classification.mp ⟨ht, hcoprime⟩
  have hdiff : 0 < s ^ 2 - t ^ 2 := by
    rcases legs with ⟨h, _⟩ | ⟨_, h⟩
    · exact h ▸ ha
    · exact h ▸ hb
  have hprod : 0 < 2 * s * t := by
    rcases legs with ⟨_, h⟩ | ⟨h, _⟩
    · exact h ▸ hb
    · exact h ▸ ha
  have hsum' : c = s ^ 2 + t ^ 2 := by
    rcases hsum with h | h
    · exact h
    · nlinarith [sq_nonneg s, sq_nonneg t]
  have htne : t ≠ 0 := by
    rintro rfl
    simp at hprod
  have hordered : |t| < |s| := by
    by_contra! hle
    have hd : 0 ≤ |t| - |s| := sub_nonneg.mpr hle
    have hs : 0 ≤ |t| + |s| := add_nonneg (abs_nonneg t) (abs_nonneg s)
    have hmul := mul_nonneg hd hs
    nlinarith only [hmul, hdiff, sq_abs s, sq_abs t]
  have habs : 2 * |s| * |t| = 2 * s * t := by
    rw [← abs_of_pos hprod, abs_mul, abs_mul]
    norm_num
  refine ⟨|s|, |t|, abs_pos.mpr htne, hordered, ?_, ?_⟩
  · simpa only [sq_abs] using hsum'
  · simpa only [sq_abs, habs] using legs

/-- A Pell rung with determinant `±1` has primitive Euclidean legs because
their difference is a unit. -/
private theorem pell_legs_coprime (m n : ℤ)
    (hpell : m ^ 2 - 2 * m * n - n ^ 2 = 1 ∨ m ^ 2 - 2 * m * n - n ^ 2 = -1) :
    Int.gcd (m ^ 2 - n ^ 2) (2 * m * n) = 1 := by
  let a := m ^ 2 - n ^ 2
  let b := 2 * m * n
  let d := Int.gcd a b
  have hsub : (d : ℤ) ∣ a - b :=
    Int.dvd_sub (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
  have hdiff : a - b = 1 ∨ a - b = -1 := by
    have hshape : a - b = m ^ 2 - 2 * m * n - n ^ 2 := by dsimp [a, b]; ring
    simpa only [hshape] using hpell
  have hone : (d : ℤ) ∣ (1 : ℤ) := by
    rcases hdiff with h | h
    · simpa only [h] using hsub
    · exact dvd_neg.mp (by simpa only [h] using hsub)
  exact Nat.dvd_one.mp (Int.natCast_dvd.mp (by simpa using hone : (d : ℤ) ∣ (1 : ℕ)))

/-! ### The sharp squared score -/

def positivePrimitive (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ Int.gcd a b = 1

def squaredCHSH (a b c : ℤ) : ℝ := (2 * ((a : ℝ) + (b : ℝ)) / (c : ℝ)) ^ 2

private theorem gap_formula {a b c : ℤ} (hc : 0 < c) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    8 - squaredCHSH a b c = 4 * (((a : ℝ) - (b : ℝ)) / (c : ℝ)) ^ 2 := by
  have hc0 : (c : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hc)
  have hcirc : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast hpyth
  unfold squaredCHSH
  field_simp
  nlinarith [hcirc]

private theorem euclid_imbalance {a b c m n : ℤ} (hc : c = m ^ 2 + n ^ 2)
    (legs : (a = m ^ 2 - n ^ 2 ∧ b = 2 * m * n) ∨
      (a = 2 * m * n ∧ b = m ^ 2 - n ^ 2)) :
    |((a : ℝ) - (b : ℝ)) / (c : ℝ)| = |imbalance (m : ℝ) (n : ℝ)| := by
  have hcr : (c : ℝ) = (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by exact_mod_cast hc
  rcases legs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hcr]
    unfold imbalance
    push_cast
    congr 2
    ring
  · rw [hcr]
    unfold imbalance
    push_cast
    rw [show (2 * (m : ℝ) * n - ((m : ℝ) ^ 2 - (n : ℝ) ^ 2)) =
      -((m : ℝ) ^ 2 - 2 * (m : ℝ) * n - (n : ℝ) ^ 2) by ring]
    rw [neg_div, abs_neg]

private theorem squared_bound {a b c : ℤ} (h : positivePrimitive a b c)
    (C : ℤ) (hC : 5 ≤ C) (hcC : c ≤ C) : squaredCHSH a b c ≤ cutoffValue C := by
  obtain ⟨m, n, hn, hmn, hc, hl⟩ := positive_primitive_euclid h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  have hpos : (0 : ℝ) < (height (cutoffRung C) : ℝ) := by
    exact_mod_cast (show 0 < height (cutoffRung C) by linarith [height_floor (cutoffRung C)])
  have lower := cutoff_imbalance_lower C hC hn hmn (hc ▸ hcC)
  rw [← euclid_imbalance hc hl] at lower
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (height (cutoffRung C) : ℝ)) lower 2
  rw [sq_abs, div_pow, one_pow] at hsq
  have gap := gap_formula h.2.2.1 h.2.2.2.1
  unfold cutoffValue
  rw [show (4 : ℝ) / (height (cutoffRung C) : ℝ) ^ 2 =
    4 * (1 / (height (cutoffRung C) : ℝ) ^ 2) by ring]
  linarith only [hsq, gap]

private theorem rung_table (k : ℕ) :
    let m := (params k).1
    let n := (params k).2
    let a := m ^ 2 - n ^ 2
    let b := 2 * m * n
    positivePrimitive a b (height k) ∧ squaredCHSH a b (height k) = 8 - 4 / (height k : ℝ) ^ 2 := by
  dsimp only
  obtain ⟨hn, hmn, hunit⟩ := params_good k
  let m := (params k).1
  let n := (params k).2
  let a := m ^ 2 - n ^ 2
  let b := 2 * m * n
  have hm : 0 < m := hn.trans hmn
  have ha : 0 < a := sub_pos.mpr (pow_lt_pow_left₀ hmn hn.le (by decide : 2 ≠ 0))
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < height k := by linarith [height_floor k]
  have hpyth : a ^ 2 + b ^ 2 = height k ^ 2 := by
    change (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2
    ring
  have hdet : m ^ 2 - 2 * m * n - n ^ 2 = pellDelta m n := by unfold pellDelta determinant; ring
  have hprim := pell_legs_coprime m n (by rw [hdet]; exact (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hunit)
  change positivePrimitive a b (height k) ∧ _
  refine ⟨⟨ha, hb, hc, hpyth, hprim⟩, ?_⟩
  have Δ : |((a : ℝ) - (b : ℝ)) / (height k : ℝ)| = 1 / (height k : ℝ) :=
    (euclid_imbalance (rfl : height k = m ^ 2 + n ^ 2) (.inl ⟨rfl, rfl⟩)).trans
      (imbalance_at_height k)
  have hsq := congrArg (fun x : ℝ => x ^ 2) Δ
  rw [sq_abs, show (1 / (height k : ℝ)) ^ 2 = 1 / (height k : ℝ) ^ 2 by
    rw [div_pow, one_pow]] at hsq
  change squaredCHSH a b (height k) = 8 - 4 / (height k : ℝ) ^ 2
  rw [show (4 : ℝ) / (height k : ℝ) ^ 2 = 4 * (1 / (height k : ℝ) ^ 2) by ring]
  linarith only [hsq, gap_formula hc hpyth]

/-- For the specified positive primitive planar Pythagorean family, the largest squared CHSH
score at integer hypotenuse cutoff C is attained on the last Pell rung at or below C. -/
theorem sharp_rational_chsh_cutoff (C : ℤ) (hC : 5 ≤ C) :
    IsGreatest {s : ℝ | ∃ a b c : ℤ, positivePrimitive a b c ∧ c ≤ C ∧ squaredCHSH a b c = s}
      (cutoffValue C) := by
  constructor
  · let k := cutoffRung C
    obtain ⟨hprim, hvalue⟩ := rung_table k
    exact ⟨_, _, height k, hprim, (cutoffRung_spec C hC).1, hvalue⟩
  · rintro _ ⟨a, b, c, ht, hc, rfl⟩
    exact squared_bound ht C hC hc

end D5.S3.Quantum.AURICOmega.RationalPreparation.RationalCHSHCutoff
