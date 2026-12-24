/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicRowTransform
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicRowTransform
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Row Transform for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicColumnPairing
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicCoordinateRows

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

/-- The weight at transformed degree `u` contributed by original degree `d`. -/
def rowKernel (d u : ℕ) : F :=
  if u ≤ d then ((2 * d).choose (d - u) : F) else 0

private theorem coeff_P_pow (n j : ℕ) :
    PowerSeries.coeff j (P ^ n) = (n.choose j : F) := by
  have h : (↑((1 + X : F[X]) ^ n) : Series) = P ^ n := by simp [P]
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

/-- Expand the inverse coefficient readout and exchange the two finite sums. -/
theorem sum_coeff_eq_weighted_subst (S : Finset ℕ) (N : ℕ)
    (hS : ∀ d ∈ S, d < N) (Q : F[X]) :
    (∑ d ∈ S, Q.coeff d) =
      ∑ u ∈ Finset.range N, (∑ d ∈ S, rowKernel d u) * PowerSeries.coeff u (subst Q) := by
  have hrow (d : ℕ) (hd : d < N) :
      Q.coeff d = ∑ u ∈ Finset.range N, rowKernel d u * PowerSeries.coeff u (subst Q) := by
    rw [coeff_eq_scaled_subst_coeff, mul_comm (P ^ (2 * d)), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun u j => PowerSeries.coeff u (subst Q) * PowerSeries.coeff j (P ^ (2 * d)))]
    symm
    calc
      _ = ∑ u ∈ Finset.range (d + 1), rowKernel d u * PowerSeries.coeff u (subst Q) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro u _ hu
        simp only [Finset.mem_range] at hu
        simp [rowKernel, show ¬ u ≤ d by omega]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        have h := Finset.mem_range.mp hu
        simp [rowKernel, show u ≤ d by omega, coeff_P_pow, mul_comm]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d hd => hrow d (hS d hd)

/-- The contribution of transformed degree `u` to the selected original rows. -/
def rowWeight (K : ℕ) (a b : Bool) (u : ℕ) : F :=
  ∑ d ∈ cubicRows K a b, if u ≤ d then ((2 * d).choose (d - u) : F) else 0

theorem cubicRows_weighted (K : ℕ) (a b : Bool) (hK : 6 ≤ K) (Q : F[X]) :
    (∑ d ∈ cubicRows K a b, Q.coeff d) =
      ∑ u ∈ Finset.range (halfSize K), rowWeight K a b u * PowerSeries.coeff u (subst Q) := by
  apply sum_coeff_eq_weighted_subst
  intro d hd
  have := (cubicRows_bounds K hK a b d hd).2
  have := halfSize_at_least_thirty_two K hK
  omega

def transformedRows (K : ℕ) (a b : Bool) : List ℕ :=
  let L := halfSize K
  let H := L / 2
  let G := L / 4
  if b then
    (List.range (K - 4)).map (fun j => 2 ^ (j + 3)) ++
      [L - 4, H - 2, H + 2, G - 1, G + 1] ++
      (if a then [3 * G - 1, 3 * G + 1] else [])
  else
    (if a then [3, 5] else [1, 7]).flatMap fun d =>
      (List.range (K - 3)).map fun j => d * 2 ^ j

private theorem halfSize_eq_eight_mul (K : ℕ) (hK : 7 ≤ K) :
    halfSize K = 8 * 2 ^ (K - 4) := by
  rw [halfSize, show K - 1 = 3 + (K - 4) by omega, pow_add]
  rfl

theorem transformedRows_bounds (K : ℕ) (a b : Bool) (hK : 7 ≤ K) {u : ℕ}
    (hu : u ∈ transformedRows K a b) : 0 < u ∧ u < halfSize K - 2 := by
  let L := halfSize K
  have hL : L = 8 * 2 ^ (K - 4) := halfSize_eq_eight_mul K hK
  have hmin : 8 ≤ 2 ^ (K - 4) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 3 ≤ K - 4)
  change 0 < u ∧ u < L - 2
  cases b
  · simp only [transformedRows, Bool.false_eq_true, ite_false, List.mem_flatMap] at hu
    obtain ⟨d, hd, hdu⟩ := hu
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hdu
    have hpow : 2 ^ j ≤ 2 ^ (K - 4) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
        have := List.mem_range.mp hj
        omega)
    have hpos := Nat.two_pow_pos j
    have hd' : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 := by
      cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
        List.not_mem_nil, or_false] at hd <;> omega
    rcases hd' with rfl | rfl | rfl | rfl <;> omega
  · simp only [transformedRows, ite_true, List.mem_append] at hu
    rcases hu with (hu | hu) | hu
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
      have hpow : 2 ^ j ≤ 2 ^ (K - 5) :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by
          have := List.mem_range.mp hj
          omega)
      have hscale : 2 ^ (K - 4) = 2 * 2 ^ (K - 5) := by
        rw [show K - 4 = 1 + (K - 5) by omega, pow_add, pow_one]
      have hpow' : 2 ^ (j + 3) = 8 * 2 ^ j := by
        rw [Nat.add_comm j 3, pow_add]
        rfl
      have hpos := Nat.two_pow_pos j
      omega
    · change u ∈ [L - 4, L / 2 - 2, L / 2 + 2, L / 4 - 1, L / 4 + 1] at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> omega
    · change u ∈ (if a then [3 * (L / 4) - 1, 3 * (L / 4) + 1] else []) at hu
      cases a
      · simp at hu
      · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> omega

/-- Paper equations (5)–(6), expressed as a linear functional on any binary polynomial. -/
def CubicRowTransform : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K → ∀ Q : F[X],
    (∑ d ∈ cubicRows K a b, Q.coeff d) =
      ((transformedRows K a b).map (fun u => PowerSeries.coeff u (subst Q))).sum

-- Multiplying the Laurent row by X^L lets us read degree L-u in F[X].
private noncomputable def rowPolynomial (L d : ℕ) : F[X] :=
  X ^ (L - d) * (1 + X) ^ (2 * d)

private noncomputable def rowPair (L u : ℕ) : F[X] :=
  X ^ (L - u) + X ^ (L + u)

private theorem rowPolynomial_coeff (L d u : ℕ) (hd : d ≤ L) (hu : u ≤ L) :
    (rowPolynomial L d).coeff (L - u) = rowKernel d u := by
  rw [rowPolynomial, Polynomial.coeff_X_pow_mul', rowKernel]
  have h₁ : L - d ≤ L - u ↔ u ≤ d := by omega
  have h₂ : (L - u) - (L - d) = d - u := by omega
  simp only [h₁, h₂, Polynomial.coeff_one_add_X_pow]

private theorem rowPair_coeff (L u v : ℕ) (hu : u ≤ L) (hv : 0 < v ∧ v ≤ L) :
    (rowPair L v).coeff (L - u) = if u = v then 1 else 0 := by
  have h₁ : L - u = L - v ↔ u = v := by omega
  have h₂ : L - u ≠ L + v := by omega
  simp [rowPair, Polynomial.coeff_X_pow, h₁, h₂]

private theorem one_add_X_pow_two_pow (j : ℕ) :
    (1 + X : F[X]) ^ (2 ^ j) = 1 + X ^ (2 ^ j) := by
  simpa only [one_pow] using (add_pow_char_pow (1 : F[X]) X 2 j)

private def width (n : ℕ) : ℕ := 8 * 2 ^ n

private theorem width_eq_pow (n : ℕ) : width n = 2 ^ (n + 3) := by
  rw [width, pow_add, mul_comm]
  rfl

private theorem width_succ (n : ℕ) : width (n + 1) = 2 * width n := by
  simp only [width, pow_succ]
  omega

private theorem width_le (i n : ℕ) (h : i ≤ n) : width i ≤ width n := by
  rw [width_eq_pow, width_eq_pow]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem width_ge (n : ℕ) : 8 ≤ width n := width_le 0 n (Nat.zero_le _)

private theorem one_add_X_pow_twice_two_pow (j : ℕ) :
    (1 + X : F[X]) ^ (2 * 2 ^ j) = 1 + X ^ (2 * 2 ^ j) := by
  have he : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
  rw [he, one_add_X_pow_two_pow]

private theorem rowPolynomial_dyadic (L j : ℕ) (h : 2 ^ j ≤ L) :
    rowPolynomial L (2 ^ j) = rowPair L (2 ^ j) := by
  rw [rowPolynomial, rowPair, one_add_X_pow_twice_two_pow, mul_add, mul_one, ← pow_add]
  congr 2
  omega

private theorem rowPolynomial_shift (n r : ℕ) (hr : 8 ≤ r) (h : r ≤ width n) :
    rowPolynomial (width (n + 1)) (width (n + 1) - r + 4) =
      rowPolynomial (width n) (width n - r + 4) * (1 + X ^ (2 * width n)) := by
  have hL := width_ge n
  have hpow : (1 + X : F[X]) ^ (2 * width n) = 1 + X ^ (2 * width n) := by
    rw [width_eq_pow, one_add_X_pow_twice_two_pow]
  rw [← hpow, rowPolynomial, rowPolynomial, width_succ,
    show 2 * (2 * width n - r + 4) = 2 * (width n - r + 4) + 2 * width n by omega,
    pow_add, mul_assoc,
    show 2 * width n - (2 * width n - r + 4) = width n - (width n - r + 4) by omega]

/-- The rows at offset four telescope to the single pair at radius L-4. -/
private theorem offset_rows (n : ℕ) :
    (∑ j ∈ Finset.range n, rowPolynomial (width n) (width n - width j + 4)) +
      rowPolynomial (width n) 4 = rowPair (width n) (width n - 4) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact rowPolynomial_dyadic 8 2 (by decide)
  | succ n ih =>
    have hL := width_ge n
    rw [Finset.sum_range_succ,
      Finset.sum_congr rfl (fun j hj => rowPolynomial_shift n (width j) (width_ge j)
        (width_le j n (Finset.mem_range.mp hj).le)),
      rowPolynomial_shift n (width n) hL le_rfl, Nat.sub_self, zero_add,
      ← Finset.sum_mul, ← add_mul, ih, width_succ,
      rowPair, rowPair]
    have hfour : rowPolynomial (2 * width n) 4 = rowPair (2 * width n) 4 :=
      rowPolynomial_dyadic (2 * width n) 2 (show 4 ≤ 2 * width n by omega)
    rw [hfour, rowPair]
    have h₁ : width n - (width n - 4) = 4 := by omega
    have h₂ : width n + (width n - 4) = 2 * width n - 4 := by omega
    have h₃ : 2 * width n - (2 * width n - 4) = 4 := by omega
    have h₄ : 2 * width n + (2 * width n - 4) = (2 * width n - 4) + 2 * width n := by omega
    have h₅ : 4 + 2 * width n = 2 * width n + 4 := by omega
    simp only [h₁, h₂, h₃, h₄, add_mul, mul_add, mul_one, ← pow_add, h₅]
    calc
      _ = ((X : F[X]) ^ 4 + X ^ ((2 * width n - 4) + 2 * width n)) + (X ^ (2 * width n - 4) + X ^ (2 * width n - 4)) +
          (X ^ (2 * width n + 4) + X ^ (2 * width n + 4)) := by abel
      _ = _ := by rw [add_self_binary, add_self_binary, add_zero, add_zero]

private theorem rowPair_of_offset (L d t : ℕ) (ht : 2 * t ≤ d) (hd : d ≤ L) :
    rowPair L (d - 2 * t) = X ^ (L - d + 2 * t) + X ^ (L - d + 2 * (d - t)) := by
  rw [rowPair, show L - (d - 2 * t) = L - d + 2 * t by omega,
    show L + (d - 2 * t) = L - d + 2 * (d - t) by omega]

private theorem rowPolynomial_two_bits (L j k : ℕ) (h : 2 ^ k ≤ 2 ^ j)
    (hd : 2 ^ j + 2 ^ k ≤ L) :
    rowPolynomial L (2 ^ j + 2 ^ k) =
      rowPair L (2 ^ j - 2 ^ k) + rowPair L (2 ^ j + 2 ^ k) := by
  let p : ℕ := 2 ^ j
  let q : ℕ := 2 ^ k
  change q ≤ p at h
  change p + q ≤ L at hd
  change rowPolynomial L (p + q) = rowPair L (p - q) + rowPair L (p + q)
  have hz := rowPair_of_offset L (p + q) 0 (Nat.zero_le _) hd
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero] at hz
  rw [show p - q = p + q - 2 * q by omega, rowPair_of_offset L (p + q) q (by omega) hd,
    hz, rowPolynomial, Nat.mul_add, pow_add,
    show (1 + X : F[X]) ^ (2 * p) = 1 + X ^ (2 * p) from one_add_X_pow_twice_two_pow j,
    show (1 + X : F[X]) ^ (2 * q) = 1 + X ^ (2 * q) from one_add_X_pow_twice_two_pow k]
  simp only [Nat.add_sub_cancel, pow_add]
  ring

private theorem rowPolynomial_three_bits (L j k l : ℕ) (h : 2 ^ k + 2 ^ l ≤ 2 ^ j)
    (hd : 2 ^ j + 2 ^ k + 2 ^ l ≤ L) :
    rowPolynomial L (2 ^ j + 2 ^ k + 2 ^ l) =
      rowPair L (2 ^ j - (2 ^ k + 2 ^ l)) + rowPair L (2 ^ j + 2 ^ l - 2 ^ k) +
        rowPair L (2 ^ j + 2 ^ k - 2 ^ l) + rowPair L (2 ^ j + 2 ^ k + 2 ^ l) := by
  let p : ℕ := 2 ^ j
  let q : ℕ := 2 ^ k
  let r : ℕ := 2 ^ l
  have hp : 0 < p := Nat.two_pow_pos j
  have hq : 0 < q := Nat.two_pow_pos k
  have hr : 0 < r := Nat.two_pow_pos l
  change q + r ≤ p at h
  change p + q + r ≤ L at hd
  change rowPolynomial L (p + q + r) =
    rowPair L (p - (q + r)) + rowPair L (p + r - q) +
      rowPair L (p + q - r) + rowPair L (p + q + r)
  have hz := rowPair_of_offset L (p + q + r) 0 (Nat.zero_le _) hd
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero] at hz
  rw [show p - (q + r) = p + q + r - 2 * (q + r) by omega,
    show p + r - q = p + q + r - 2 * q by omega,
    show p + q - r = p + q + r - 2 * r by omega,
    rowPair_of_offset L (p + q + r) (q + r) (by omega) hd,
    rowPair_of_offset L (p + q + r) q (by omega) hd,
    rowPair_of_offset L (p + q + r) r (by omega) hd, hz]
  rw [rowPolynomial, Nat.mul_add, Nat.mul_add, pow_add, pow_add,
    show (1 + X : F[X]) ^ (2 * p) = 1 + X ^ (2 * p) from one_add_X_pow_twice_two_pow j,
    show (1 + X : F[X]) ^ (2 * q) = 1 + X ^ (2 * q) from one_add_X_pow_twice_two_pow k,
    show (1 + X : F[X]) ^ (2 * r) = 1 + X ^ (2 * r) from one_add_X_pow_twice_two_pow l]
  rw [show p + q + r - (q + r) = p by omega, show p + q + r - q = p + r by omega]
  simp only [Nat.add_sub_cancel, Nat.mul_add, pow_add]
  ring

private theorem rowPolynomial_five (L j : ℕ) (h : 5 * 2 ^ j ≤ L) :
    rowPolynomial L (5 * 2 ^ j) = rowPair L (3 * 2 ^ j) + rowPair L (5 * 2 ^ j) := by
  have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.add_comm j 2, pow_add]; rfl
  have h₁ : 4 * 2 ^ j - 2 ^ j = 3 * 2 ^ j := by omega
  have h₂ : 4 * 2 ^ j + 2 ^ j = 5 * 2 ^ j := by omega
  have he := rowPolynomial_two_bits L (j + 2) j
  rw [hpow, h₁, h₂] at he
  exact he (by omega) h

private theorem rowPolynomial_seven (L j : ℕ) (h : 7 * 2 ^ j ≤ L) :
    rowPolynomial L (7 * 2 ^ j) =
      rowPair L (2 ^ j) + rowPair L (3 * 2 ^ j) +
        rowPair L (5 * 2 ^ j) + rowPair L (7 * 2 ^ j) := by
  have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.add_comm j 2, pow_add]; rfl
  have hpow' : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  have he := rowPolynomial_three_bits L (j + 2) (j + 1) j
  rw [hpow, hpow'] at he
  simpa only [show 4 * 2 ^ j - (2 * 2 ^ j + 2 ^ j) = 2 ^ j by omega,
    show 4 * 2 ^ j + 2 ^ j - 2 * 2 ^ j = 3 * 2 ^ j by omega,
    show 4 * 2 ^ j + 2 * 2 ^ j - 2 ^ j = 5 * 2 ^ j by omega,
    show 4 * 2 ^ j + 2 * 2 ^ j + 2 ^ j = 7 * 2 ^ j by omega]
    using he (by omega) (by omega)

private theorem sum_list_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem sum_list_nodup {A : Type*} [AddCommMonoid A] (s : List ℕ) (hs : s.Nodup)
    (f : ℕ → A) : (s.map f).sum = ∑ d ∈ s.toFinset, f d := by
  rw [Finset.sum_list_map_count]
  apply Finset.sum_congr rfl
  intro d hd
  rw [List.count_eq_one_of_mem hs (List.mem_toFinset.mp hd), one_nsmul]

private def originalRows (n : ℕ) (a b : Bool) : List ℕ :=
  let L := width n
  if b then
    ((List.range (n + 1)).map (fun j => 2 ^ (j + 2)) ++
      [L / 2 + 2, (if a then 3 * (L / 4) else L / 4) + 1] ++
      (List.range n).map (fun j => L - width j + 4))
  else
    ((List.range (n + 1)).map (fun j => 5 * 2 ^ j) ++
      if a then [] else (List.range (n + 1)).map (fun j => 7 * 2 ^ j))

private theorem cubicRows_eq_list (n : ℕ) (a b : Bool) :
    cubicRows (n + 4) a b = (originalRows n a b).toFinset := by
  have hL : halfSize (n + 4) = width n := width_eq_pow n |>.symm
  simp [cubicRows, originalRows, hL, width_eq_pow, apply_ite List.toFinset,
    show n + 4 - 3 = n + 1 by omega]

private theorem strictMono_two_pow : StrictMono (fun n : ℕ => (2 : ℕ) ^ n) :=
  fun _ _ h => Nat.pow_lt_pow_right (by decide) h

private theorem originalRows_false_nodup (n : ℕ) (a : Bool) : (originalRows n a false).Nodup := by
  have hmap (k : ℕ) (hk : 0 < k) :
      ((List.range (n + 1)).map (fun j => k * 2 ^ j)).Nodup := by
    apply List.Nodup.map _ List.nodup_range
    intro i j h
    exact strictMono_two_pow.injective (Nat.eq_of_mul_eq_mul_left hk h)
  cases a
  · simp only [originalRows, Bool.false_eq_true, ite_false, List.nodup_append]
    refine ⟨hmap 5 (by decide), hmap 7 (by decide), ?_⟩
    intro u hu v hv he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
    rcases lt_trichotomy i j with hij | rfl | hij
    · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show i + 1 ≤ j by omega)
      rw [pow_succ] at h
      have := Nat.two_pow_pos i
      omega
    · have := Nat.two_pow_pos i
      omega
    · have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show j + 1 ≤ i by omega)
      rw [pow_succ] at h
      have := Nat.two_pow_pos j
      omega
  · simpa [originalRows] using hmap 5 (by decide)

private theorem rowPolynomials_false (n : ℕ) (a : Bool) :
    ((originalRows n a false).map (rowPolynomial (width n))).sum =
      ((transformedRows (n + 4) a false).map (rowPair (width n))).sum := by
  have ht : n + 4 - 3 = n + 1 := by omega
  have hbound (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : 7 * 2 ^ j ≤ width n := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show j ≤ n by simpa using hj)
    unfold width
    omega
  cases a
  · simp only [originalRows, transformedRows, Bool.false_eq_true, ite_false, ht, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.sum_append, List.map_map,
      Function.comp_apply, sum_list_range, one_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h := hbound j hj
    rw [rowPolynomial_five _ _ (by omega), rowPolynomial_seven _ _ h]
    calc
      _ = (rowPair (width n) (2 ^ j) + rowPair (width n) (7 * 2 ^ j)) +
          (rowPair (width n) (3 * 2 ^ j) + rowPair (width n) (3 * 2 ^ j)) +
          (rowPair (width n) (5 * 2 ^ j) + rowPair (width n) (5 * 2 ^ j)) := by abel
      _ = _ := by rw [add_self_binary, add_zero, add_self_binary, add_zero]
  · simp only [originalRows, transformedRows, Bool.false_eq_true, ite_false, ite_true, ht,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.sum_append,
      List.map_map, Function.comp_apply, sum_list_range]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => rowPolynomial_five _ _ (by have := hbound j hj; omega)

private theorem originalRows_true_nodup (n : ℕ) (a : Bool) (hn : 3 ≤ n) :
    (originalRows n a true).Nodup := by
  let L := width n
  let A := (List.range (n + 1)).map (fun j => 2 ^ (j + 2))
  let B := [L / 2 + 2, (if a then 3 * (L / 4) else L / 4) + 1]
  let D := (List.range n).map (fun j => L - width j + 4)
  change ((A ++ B) ++ D).Nodup
  have hL : 64 ≤ L := width_le 3 n hn
  have hmod : L % 32 = 0 := by
    have e : 2 ^ n = 4 * 2 ^ (n - 2) := calc
      2 ^ n = 2 ^ (2 + (n - 2)) := congrArg (fun k : ℕ => 2 ^ k) (by omega)
      _ = 4 * 2 ^ (n - 2) := pow_add 2 2 (n - 2)
    change (8 * 2 ^ n) % 32 = 0
    rw [e]
    omega
  have hA (d : ℕ) (hd : d ∈ A) : 4 ≤ d ∧ d ≤ L / 2 ∧ d % 4 = 0 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    have eq : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.add_comm j 2, pow_add]; rfl
    rw [eq]
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show j ≤ n by simpa using hj)
    have hp := Nat.two_pow_pos j
    have hwidth : L = 8 * 2 ^ n := rfl
    omega
  have hB (d : ℕ) (hd : d ∈ B) : d % 4 = 2 ∨ d % 4 = 1 := by
    simp only [B, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · omega
    · cases a <;> simp <;> omega
  have hD (j : ℕ) (hj : j ∈ List.range n) : width j ≤ L / 2 := by
    have h := width_le (j + 1) n (by simpa using hj)
    rw [width_succ] at h
    omega
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply List.Nodup.map _ List.nodup_range
    intro i j h
    have := strictMono_two_pow.injective h
    omega
  · simp only [B, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    cases a <;> simp <;> omega
  · intro u hu v hv he
    have := (hA u hu).2.2
    have := hB v hv
    omega
  · apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj he
    change L - width i + 4 = L - width j + 4 at he
    have iL := hD i hi
    have jL := hD j hj
    have e : width i = width j := by omega
    rw [width_eq_pow, width_eq_pow] at e
    have := strictMono_two_pow.injective e
    omega
  · intro u hu v hv he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hjL := hD j hj
    have hjmod : width j % 4 = 0 := by
      unfold width
      omega
    rw [List.mem_append] at hu
    rcases hu with hu | hu
    · have := (hA u hu).2.1
      omega
    · have := hB u hu
      omega

private theorem rowPolynomials_true (n : ℕ) (a : Bool) (hn : 3 ≤ n) :
    ((originalRows n a true).map (rowPolynomial (width n))).sum =
      ((transformedRows (n + 4) a true).map (rowPair (width n))).sum := by
  let L := width n
  let H := L / 2
  let G := L / 4
  let p : ℕ := 2 ^ (n + 1)
  have hp : 16 ≤ p :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 4 ≤ n + 1 by omega)
  have hG : G = p := by
    change (8 * 2 ^ n) / 4 = 2 ^ (n + 1)
    rw [pow_succ]
    omega
  have hH : H = 2 * p := by
    change (8 * 2 ^ n) / 2 = 2 * 2 ^ (n + 1)
    rw [pow_succ]
    omega
  have hL : L = 4 * p := by
    change 8 * 2 ^ n = 4 * 2 ^ (n + 1)
    rw [pow_succ]
    omega
  have hhalf : halfSize (n + 4) = L := width_eq_pow n |>.symm
  have hdyadic (j : ℕ) (hj : j ∈ Finset.range n) :
      rowPolynomial L (2 ^ (j + 3)) = rowPair L (2 ^ (j + 3)) := by
    apply rowPolynomial_dyadic
    rw [← width_eq_pow]
    exact width_le j n (Finset.mem_range.mp hj).le
  have hpowRows :
      (∑ j ∈ Finset.range (n + 1), rowPolynomial L (2 ^ (j + 2))) =
        rowPolynomial L 4 + ∑ j ∈ Finset.range n, rowPair L (2 ^ (j + 3)) := by
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hdyadic, add_comm]
    rfl
  have heven : rowPolynomial L (H + 2) = rowPair L (H - 2) + rowPair L (H + 2) := by
    have he := rowPolynomial_two_bits L (n + 2) 1
    have heq : 2 ^ (n + 2) = H := by
      rw [hH, show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_comm]
    rw [heq] at he
    exact he (by change 2 ≤ H; omega) (by change H + 2 ≤ L; omega)
  have hsmall : rowPolynomial L (G + 1) = rowPair L (G - 1) + rowPair L (G + 1) := by
    have he := rowPolynomial_two_bits L (n + 1) 0
    rw [hG]
    exact he (by change 1 ≤ p; omega) (by change p + 1 ≤ L; omega)
  have hlarge : rowPolynomial L (3 * G + 1) = rowPair L (G - 1) + rowPair L (G + 1) +
        rowPair L (3 * G - 1) + rowPair L (3 * G + 1) := by
    have he := rowPolynomial_three_bits L (n + 2) (n + 1) 0
    have heq : 2 ^ (n + 2) = 2 * p := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, mul_comm]
    rw [heq, pow_zero] at he
    change p + 1 ≤ 2 * p → 2 * p + p + 1 ≤ L →
      rowPolynomial L (2 * p + p + 1) = rowPair L (2 * p - (p + 1)) +
        rowPair L (2 * p + 1 - p) + rowPair L (2 * p + p - 1) +
        rowPair L (2 * p + p + 1) at he
    rw [hG]
    simpa only [show 2 * p - (p + 1) = p - 1 by omega,
      show 2 * p + 1 - p = p + 1 by omega,
      show 2 * p + p - 1 = 3 * p - 1 by omega,
      show 2 * p + p + 1 = 3 * p + 1 by omega]
      using he (by omega) (by omega)
  have htail : (∑ j ∈ Finset.range n, rowPolynomial L (L - width j + 4)) +
        rowPolynomial L 4 = rowPair L (L - 4) := offset_rows n
  simp only [originalRows, transformedRows, ite_true, hhalf, Nat.add_sub_cancel,
    show n + 4 - 3 = n + 1 by omega, List.map_append, List.sum_append, List.map_map,
    Function.comp_apply, sum_list_range, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  change ((∑ j ∈ Finset.range (n + 1), rowPolynomial L (2 ^ (j + 2))) +
      (rowPolynomial L (H + 2) + rowPolynomial L ((if a then 3 * G else G) + 1))) +
      (∑ j ∈ Finset.range n, rowPolynomial L (L - width j + 4)) = _
  rw [hpowRows, heven, ← htail]
  cases a
  · simp only [Bool.false_eq_true, ite_false, List.map_nil, List.sum_nil, add_zero, hsmall]
    abel
  · simp only [ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hlarge]
    abel

private theorem coeff_list_sum (s : List ℕ) (f : ℕ → F[X]) (i : ℕ) :
    (s.map f).sum.coeff i = (s.map (fun v => (f v).coeff i)).sum := by
  induction s with
  | nil => simp
  | cons v s ih => simp [ih]

private theorem sum_list_indicator (s : List ℕ) (u : ℕ) :
    (s.map fun v => if u = v then (1 : F) else 0).sum = (s.count u : F) := by
  induction s with
  | nil => simp
  | cons v s ih =>
    by_cases h : u = v
    · subst v
      simp [ih, Nat.cast_add, add_comm]
    · simp [ih, h, Ne.symm h]

/-- The inverse-transform binomial weight is the parity of the transformed row's occurrences. -/
theorem rowWeight_eq_count (K : ℕ) (a b : Bool) (hK : 7 ≤ K) (u : ℕ) :
    rowWeight K a b u = ((transformedRows K a b).count u : F) := by
  let L := halfSize K
  have hRowBound (d : ℕ) (hd : d ∈ cubicRows K a b) : d < L := by
    have := (cubicRows_bounds K (by omega) a b d hd).2
    have := halfSize_at_least_thirty_two K (by omega)
    omega
  by_cases hu : u < L
  · let n := K - 4
    have hn : 3 ≤ n := by omega
    have hK' : K = n + 4 := by omega
    have hL : L = width n := halfSize_eq_eight_mul K hK
    have hlist : cubicRows K a b = (originalRows n a b).toFinset := by
      rw [hK', cubicRows_eq_list]
    have hnodup : (originalRows n a b).Nodup := by
      cases b
      · exact originalRows_false_nodup n a
      · exact originalRows_true_nodup n a hn
    have hpoly : ((originalRows n a b).map (rowPolynomial L)).sum =
        ((transformedRows K a b).map (rowPair L)).sum := by
      rw [hL, hK']
      cases b
      · exact rowPolynomials_false n a
      · exact rowPolynomials_true n a hn
    have hcoeff := congrArg (fun p : F[X] => p.coeff (L - u)) hpoly
    simp only [coeff_list_sum] at hcoeff
    calc
      rowWeight K a b u = ((originalRows n a b).map (fun d => (rowPolynomial L d).coeff
          (L - u))).sum := by
        rw [sum_list_nodup _ hnodup, ← hlist]
        exact Finset.sum_congr rfl fun d hd =>
          (rowPolynomial_coeff L d u (hRowBound d hd).le hu.le).symm
      _ = ((transformedRows K a b).map (fun v => (rowPair L v).coeff (L - u))).sum := hcoeff
      _ = _ := by
        rw [← sum_list_indicator]
        apply congrArg List.sum
        apply List.map_congr_left
        intro v hv
        obtain ⟨hvpos, hvlt⟩ := transformedRows_bounds K a b hK hv
        exact rowPair_coeff L u v hu.le ⟨hvpos, by omega⟩
  · have hnot : u ∉ transformedRows K a b := fun h => by
      have := (transformedRows_bounds K a b hK h).2
      omega
    rw [List.count_eq_zero_of_not_mem hnot, Nat.cast_zero, rowWeight]
    exact Finset.sum_eq_zero fun d hd => ite_eq_right (by have := hRowBound d hd; omega)

/-- Exact row transform of equations (5)–(6) for all four cubic labels. -/
theorem cubic_row_transform : CubicRowTransform := by
  intro K a b hK Q
  rw [cubicRows_weighted K a b (by omega), Finset.sum_list_map_count]
  let S := transformedRows K a b
  have hS : S.toFinset ⊆ Finset.range (halfSize K) := by
    intro u hu
    have := (transformedRows_bounds K a b hK (List.mem_toFinset.mp hu)).2
    exact Finset.mem_range.mpr (by omega)
  simp only [rowWeight_eq_count K a b hK, ← Nat.cast_smul_eq_nsmul F]
  symm
  apply Finset.sum_subset hS
  intro u _ hu
  have hnot : u ∉ transformedRows K a b := fun h => hu (List.mem_toFinset.mpr h)
  simp [List.count_eq_zero_of_not_mem hnot]

end BlattnerAffine.Cubic

end

section

open Polynomial

namespace BlattnerAffine

theorem cubicRows_six (a b : Bool) : cubicRows 6 a b = cubicRowSetSix a b := by
  cases a <;> cases b <;> decide

/-- The dyadic row set gives the checked obstruction at its first size. -/
theorem cubicRows_witness_six (s : ℕ → ℤ) (a b : Bool)
    (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 a b true) :
    Int.ModEq 8 (∑ d ∈ cubicRows 6 a b, (matchingPolynomial s 6).coeff d) 4 := by
  rw [cubicRows_six]
  exact cubic_row_witness_six s a b hs hl

end BlattnerAffine

end
