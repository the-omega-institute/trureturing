/- GID: D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts
   generality: I
   mirror-B: D5/B/S3/Quantum/Walks/HadamardCycleEdgeReadouts
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Two mirror readouts invert the Hadamard cycle response through the first collision. -/

import D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality

/-! The two coin-zero edge rows before and at the first coherent collision on a finite cycle. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts

open SymmetricCoinMaximalWalkEntanglement SymmetricCoinWalkEntanglementEquality
open D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry (UnitSpinor)

/-- The number of distinct endpoints obtained by successive two-site increments. -/
def collisionPeriod (p : ℕ) : ℕ := p / p.gcd 2

/-- The cycle endpoint after n steps of which r are right shifts. -/
def edgePosition (p n r : ℕ) : ZMod p := -(n : ZMod p) + 2 * (r : ZMod p)

/-- The coin-zero probability minus its reflected coin-one probability. -/
def mirrorDifference (p n : ℕ) (c : Fin 2 → ℂ) (x : ZMod p) : ℝ :=
  Complex.normSq (walkState p n c (0, x)) - Complex.normSq (walkState p n c (1, -x))

-- The two final-coin coefficients with the common Hadamard factor removed.
private def coeff (a b : ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, 0 => (a, b)
  | 0, _ + 1 => (0, 0)
  | n + 1, 0 => ((coeff a b n 0).1 + (coeff a b n 0).2, 0)
  | n + 1, r + 1 =>
    ((coeff a b n (r + 1)).1 + (coeff a b n (r + 1)).2,
       (coeff a b n r).1 - (coeff a b n r).2)

private lemma coeff_outside (a b : ℝ) (n r : ℕ) (h : n < r) :
    coeff a b n r = (0, 0) := by
  induction n generalizing r with
  | zero => cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp [coeff, ih (r + 1) (by omega), ih r (by omega)]

private lemma coeff_left_top_zero (a b : ℝ) (n : ℕ) :
    (coeff a b (n + 1) (n + 1)).1 = 0 := by
  simp [coeff, coeff_outside a b n (n + 1) (by omega)]

private lemma coeff_zero (a b : ℝ) (n : ℕ) :
    coeff a b (n + 1) 0 = (a + b, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((coeff a b (n + 1) 0).1 + (coeff a b (n + 1) 0).2, (0 : ℝ)) = _
    rw [ih, add_zero]

private lemma coeff_right_one (a b : ℝ) (n : ℕ) :
    (coeff a b (n + 2) 1).2 = a + b := by
  change (coeff a b (n + 1) 0).1 - (coeff a b (n + 1) 0).2 = _
  rw [coeff_zero, sub_zero]

private lemma coeff_left_one (a b : ℝ) (n : ℕ) :
    (coeff a b (n + 2) 1).1 = (n : ℝ) * (a + b) + (a - b) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    change (coeff a b (n + 2) 1).1 + (coeff a b (n + 2) 1).2 = _
    rw [ih, coeff_right_one, Nat.cast_succ]
    ring

private lemma coeff_right_top (a b : ℝ) (n : ℕ) :
    (coeff a b (n + 1) (n + 1)).2 = (-1 : ℝ) ^ n * (a - b) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    change (coeff a b (n + 1) (n + 1)).1 - (coeff a b (n + 1) (n + 1)).2 = _
    rw [coeff_left_top_zero, ih, pow_succ]
    ring

private lemma coeff_left_last (a b : ℝ) (n : ℕ) :
    (coeff a b (n + 2) (n + 1)).1 = (-1 : ℝ) ^ n * (a - b) := by
  change (coeff a b (n + 1) (n + 1)).1 + (coeff a b (n + 1) (n + 1)).2 = _
  rw [coeff_left_top_zero, coeff_right_top, zero_add]

private lemma edgePosition_left (p n r : ℕ) :
    edgePosition p (n + 1) r = edgePosition p n r - 1 := by
  simp only [edgePosition, Nat.cast_succ]
  ring

private lemma edgePosition_right (p n r : ℕ) :
    edgePosition p (n + 1) (r + 1) = edgePosition p n r + 1 := by
  simp only [edgePosition, Nat.cast_succ]
  ring

private lemma walk_real_fold (p n : ℕ) (c : Fin 2 → ℂ) (x : ZMod p) :
    let A := coeff (c 0).re (c 1).re
    (walkState p n c (0, x)).re =
        (Real.sqrt 2)⁻¹ ^ n *
          (∑ r ∈ Finset.range (n + 1), if edgePosition p n r = x then (A n r).1 else 0) ∧
    (walkState p n c (1, x)).re =
        (Real.sqrt 2)⁻¹ ^ n *
          ∑ r ∈ Finset.range (n + 1), if edgePosition p n r = x then (A n r).2 else 0 := by
  classical
  induction n generalizing x with
  | zero =>
    by_cases hx : x = 0 <;> simp [walkState, edgePosition, coeff, hx, eq_comm]
  | succ n ih =>
    let A := coeff (c 0).re (c 1).re
    obtain ⟨h0l, h1l⟩ := ih (x + 1)
    obtain ⟨h0r, h1r⟩ := ih (x - 1)
    have hl (r : ℕ) : edgePosition p (n + 1) r = x ↔ edgePosition p n r = x + 1 := by
      rw [edgePosition_left, sub_eq_iff_eq_add]
    have hr (r : ℕ) :
        edgePosition p (n + 1) (r + 1) = x ↔ edgePosition p n r = x - 1 := by
      rw [edgePosition_right, eq_sub_iff_add_eq]
    have hleft (r : ℕ) : (coeff (c 0).re (c 1).re (n + 1) r).1 =
        (coeff (c 0).re (c 1).re n r).1 + (coeff (c 0).re (c 1).re n r).2 := by
      cases r <;> rfl
    simp only [walk_succ, hadamardStep, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false,
      Complex.div_ofReal_re, Complex.add_re, Complex.sub_re]
    constructor
    · rw [h0l, h1l, Finset.sum_range_succ _ (n + 1), coeff_left_top_zero]
      simp only [ite_self, add_zero, hl, hleft, ite_add_zero, Finset.sum_add_distrib]
      rw [pow_succ, div_eq_mul_inv]
      ring
    · rw [h0r, h1r, Finset.sum_range_succ' _ (n + 1)]
      change _ = _ * ((∑ r ∈ Finset.range (n + 1),
        if edgePosition p (n + 1) (r + 1) = x then (A n r).1 - (A n r).2 else 0) +
        if edgePosition p (n + 1) 0 = x then (0 : ℝ) else 0)
      have hsub (P : Prop) [Decidable P] (a b : ℝ) :
          (if P then a - b else 0) = (if P then a else 0) - (if P then b else 0) := by
        split <;> simp [*]
      simp only [ite_self, add_zero, hr, hsub, Finset.sum_sub_distrib]
      rw [pow_succ, div_eq_mul_inv]
      ring

private lemma walk_left_fold (p n : ℕ) (hn : 0 < n) (c : Fin 2 → ℂ) (x : ZMod p) :
    (walkState p n c (0, x)).re =
      (Real.sqrt 2)⁻¹ ^ n *
        ∑ r ∈ Finset.range n,
          if edgePosition p n r = x then (coeff (c 0).re (c 1).re n r).1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Finset.sum_range_succ _ (k + 1), coeff_left_top_zero, ite_self, add_zero]
    using (walk_real_fold p (k + 1) c x).1

private lemma collisionPeriod_order (p : ℕ) [NeZero p] :
    addOrderOf (2 : ZMod p) = collisionPeriod p := by
  simpa only [Nat.cast_ofNat, collisionPeriod] using
    (ZMod.addOrderOf_coe 2 (NeZero.ne p))

private lemma edgePosition_eq_iff_dvd (p n r j : ℕ) [NeZero p] (hj : j ≤ r) :
    edgePosition p n r = edgePosition p n j ↔ collisionPeriod p ∣ r - j := by
  rw [← collisionPeriod_order, addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul,
    Nat.cast_sub hj, edgePosition, edgePosition, add_right_inj, sub_mul, sub_eq_zero]
  simp only [mul_comm (2 : ZMod p)]

private lemma edgePosition_inj (p n r j : ℕ) [NeZero p]
    (hr : r < collisionPeriod p) (hj : j < collisionPeriod p)
    (h : edgePosition p n r = edgePosition p n j) : r = j := by
  rcases le_total j r with hle | hle
  · by_contra hne
    have hd := (edgePosition_eq_iff_dvd p n r j hle).mp h
    have := Nat.le_of_dvd (by omega : 0 < r - j) hd
    omega
  · by_contra hne
    have hd := (edgePosition_eq_iff_dvd p n j r hle).mp h.symm
    have := Nat.le_of_dvd (by omega : 0 < j - r) hd
    omega

private lemma edgePosition_period (p n : ℕ) [NeZero p] :
    edgePosition p n (collisionPeriod p) = edgePosition p n 0 := by
  apply (edgePosition_eq_iff_dvd p n _ 0 (Nat.zero_le _)).mpr
  simp

private lemma walk_left_fold_eq_sum (p n : ℕ) (hn : 0 < n) (c : Fin 2 → ℂ)
    (x : ZMod p) (s : Finset ℕ)
    (hs : ∀ r, r ∈ s ↔ r < n ∧ edgePosition p n r = x) :
    (walkState p n c (0, x)).re =
      (Real.sqrt 2)⁻¹ ^ n * ∑ r ∈ s, (coeff (c 0).re (c 1).re n r).1 := by
  classical
  rw [walk_left_fold p n hn]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simpa using (hs r).symm

private lemma edge_singleton (p n j : ℕ) [NeZero p] (hn : n ≤ collisionPeriod p)
    (hj : j < n) (r : ℕ) :
    r ∈ ({j} : Finset ℕ) ↔ r < n ∧ edgePosition p n r = edgePosition p n j := by
  simp only [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨hj, rfl⟩
  · rintro ⟨hr, he⟩
    exact edgePosition_inj p n r j (hr.trans_le hn) (hj.trans_le hn) he

private lemma collision_zero_indices (p : ℕ) [NeZero p] (hd : 0 < collisionPeriod p) (r : ℕ) :
    r ∈ ({0, collisionPeriod p} : Finset ℕ) ↔
      r < collisionPeriod p + 1 ∧
      edgePosition p (collisionPeriod p + 1) r = edgePosition p (collisionPeriod p + 1) 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨by omega, rfl⟩
    · exact ⟨by omega, edgePosition_period p _⟩
  · rintro ⟨hr, he⟩
    by_cases ht : r = collisionPeriod p
    · exact Or.inr ht
    · exact Or.inl (edgePosition_inj p _ r 0 (by omega) hd he)

private lemma collision_one_index (p : ℕ) [NeZero p] (hd : 2 ≤ collisionPeriod p) (r : ℕ) :
    r ∈ ({1} : Finset ℕ) ↔
      r < collisionPeriod p + 1 ∧
      edgePosition p (collisionPeriod p + 1) r = edgePosition p (collisionPeriod p + 1) 1 := by
  simp only [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨by omega, rfl⟩
  · rintro ⟨hr, he⟩
    by_cases ht : r = collisionPeriod p
    · rw [ht, edgePosition_period] at he
      have := edgePosition_inj p _ 0 1 (by omega) (by omega) he
      omega
    · exact edgePosition_inj p _ r 1 (by omega) (by omega) he

private lemma row_one (p n : ℕ) (hn : 2 ≤ n)
    (hs : ∀ r, r ∈ ({1} : Finset ℕ) ↔ r < n ∧
      edgePosition p n r = edgePosition p n 1) :
    amplitudeRow p n (edgePosition p n 1) =
      ((Real.sqrt 2)⁻¹ ^ n * ((n : ℝ) - 1), (Real.sqrt 2)⁻¹ ^ n * ((n : ℝ) - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  unfold amplitudeRow
  rw [walk_left_fold_eq_sum p _ (by omega) _ _ _ hs,
    walk_left_fold_eq_sum p _ (by omega) _ _ _ hs]
  simp only [Finset.sum_singleton, coeff_left_one]
  norm_num [Nat.cast_add]
  constructor <;> ring

/-- Before a coin-zero collision the two edge rows each receive one right-count contribution. -/
theorem amplitude_rows_before_collision (p n : ℕ) [NeZero p] (hn : 2 ≤ n)
    (hd : n ≤ collisionPeriod p) :
    let t := (Real.sqrt 2)⁻¹ ^ n
    amplitudeRow p n (edgePosition p n 0) = (t, t) ∧
    amplitudeRow p n (edgePosition p n 1) = (t * ((n : ℝ) - 1), t * ((n : ℝ) - 3)) := by
  refine ⟨?_, row_one p n hn (edge_singleton p n 1 hd (by omega))⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs := edge_singleton p (k + 1) 0 hd (by omega)
  unfold amplitudeRow
  rw [walk_left_fold_eq_sum p _ (by omega) _ _ _ hs,
    walk_left_fold_eq_sum p _ (by omega) _ _ _ hs]
  norm_num [coeff_zero]

/-- At the first coin-zero collision the count d adds coherently at the outer edge.
The second edge position still receives only count one. -/
theorem amplitude_rows_at_collision (p : ℕ) [NeZero p] (hd : 2 ≤ collisionPeriod p) :
    let d := collisionPeriod p
    let n := d + 1
    let t := (Real.sqrt 2)⁻¹ ^ n
    let s := (-1 : ℝ) ^ (d - 1)
    amplitudeRow p n (edgePosition p n 0) = (t * (1 + s), t * (1 - s)) ∧
    amplitudeRow p n (edgePosition p n 1) = (t * d, t * ((d : ℝ) - 2)) := by
  dsimp only
  constructor
  · have hs := collision_zero_indices p (by omega)
    unfold amplitudeRow
    rw [walk_left_fold_eq_sum p _ (by omega) _ _ _ hs,
      walk_left_fold_eq_sum p _ (by omega) _ _ _ hs]
    have hne : 0 ∉ ({collisionPeriod p} : Finset ℕ) := by
      simp only [Finset.mem_singleton]
      omega
    simp only [Finset.sum_insert hne, Finset.sum_singleton, coeff_zero]
    have hlast (a b : ℝ) : (coeff a b (collisionPeriod p + 1) (collisionPeriod p)).1 =
        (-1 : ℝ) ^ (collisionPeriod p - 1) * (a - b) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : collisionPeriod p ≠ 0)
      rw [hk]
      simpa using coeff_left_last a b k
    norm_num [hlast]
    ring
  · have h := row_one p (collisionPeriod p + 1) (by omega) (collision_one_index p hd)
    rw [h, Nat.cast_add, Nat.cast_one]
    apply Prod.ext <;> dsimp only <;> ring

private lemma mirror_difference_eq (p n : ℕ) (c : Fin 2 → ℂ) (x : ZMod p) :
    mirrorDifference p n c x =
      (responseRow p n x).1 * (coinZX c).1 + (responseRow p n x).2 * (coinZX c).2 := by
  obtain ⟨hreal, hreflect⟩ := walk_reflection p n
  let a := (amplitudeRow p n x).1
  let b := (amplitudeRow p n x).2
  have ha : walkState p n ![1, 0] (0, x) = (a : ℂ) := Complex.ext rfl (hreal (0, x)).1
  have hb : walkState p n ![0, 1] (0, x) = (b : ℂ) := Complex.ext rfl (hreal (0, x)).2
  have hsign : Complex.normSq ((-1 : ℂ) ^ n) = 1 := by rw [map_pow]; norm_num
  unfold mirrorDifference
  rw [walk_linearity p n c (0, x), walk_linearity p n c (1, -x),
    (hreflect x).1, (hreflect x).2, ha, hb]
  rw [show c 0 * (-(-1 : ℂ) ^ n * (b : ℂ)) + c 1 * ((-1 : ℂ) ^ n * (a : ℂ)) =
    (-1 : ℂ) ^ n * (c 1 * (a : ℂ) - c 0 * (b : ℂ)) by ring]
  rw [Complex.normSq_mul, hsign, one_mul]
  change _ = (a ^ 2 - b ^ 2) * _ + (2 * a * b) * _
  simp only [coinZX, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma scale_sq (n : ℕ) : ((Real.sqrt 2)⁻¹ ^ n) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

private lemma collision_sign_sq (d : ℕ) : ((-1 : ℝ) ^ (d - 1)) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm (d - 1) 2, pow_mul]
  norm_num

private lemma response_rows_before (p n : ℕ) [NeZero p]
    (hn : 2 ≤ n) (hd : n ≤ collisionPeriod p) :
    let q := (2 : ℝ) ^ n
    responseRow p n (edgePosition p n 0) = (0, q⁻¹ * 2) ∧
    responseRow p n (edgePosition p n 1) =
      (q⁻¹ * (4 * ((n : ℝ) - 2)), q⁻¹ * (2 * ((n : ℝ) - 1) * ((n : ℝ) - 3))) := by
  obtain ⟨h0, h1⟩ := amplitude_rows_before_collision p n hn hd
  dsimp only [responseRow]
  rw [h0, h1]
  dsimp only
  rw [← scale_sq]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;> ring

private lemma response_rows_at (p : ℕ) [NeZero p] (hd : 2 ≤ collisionPeriod p) :
    let d := collisionPeriod p
    let n := d + 1
    let q := (2 : ℝ) ^ n
    let s := (-1 : ℝ) ^ (d - 1)
    responseRow p n (edgePosition p n 0) = (q⁻¹ * (4 * s), 0) ∧
    responseRow p n (edgePosition p n 1) =
      (q⁻¹ * (4 * ((d : ℝ) - 1)), q⁻¹ * (2 * d * ((d : ℝ) - 2))) := by
  obtain ⟨h0, h1⟩ := amplitude_rows_at_collision p hd
  dsimp only [responseRow]
  rw [h0, h1]
  dsimp only
  rw [← scale_sq]
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · ring
  · linear_combination
      -2 * ((Real.sqrt 2)⁻¹ ^ (collisionPeriod p + 1)) ^ 2 * collision_sign_sq (collisionPeriod p)
  · ring
  · ring

/-- Before the first collision, the scaled outer difference measures X alone. -/
theorem mirror_equations_before_collision (p n : ℕ) [NeZero p] (hn : 2 ≤ n)
    (hd : n ≤ collisionPeriod p) (c : Fin 2 → ℂ) :
    let q := (2 : ℝ) ^ n
    let Z := (coinZX c).1
    let X := (coinZX c).2
    q * mirrorDifference p n c (edgePosition p n 0) = 2 * X ∧
    q * mirrorDifference p n c (edgePosition p n 1) =
      4 * ((n : ℝ) - 2) * Z + 2 * ((n : ℝ) - 1) * ((n : ℝ) - 3) * X := by
  obtain ⟨h0, h1⟩ := response_rows_before p n hn hd
  simp only [mirror_difference_eq, h0, h1, zero_mul, zero_add]
  have hq : (2 : ℝ) ^ n ≠ 0 := by positivity
  constructor <;> field_simp

/-- At the first collision, the scaled outer difference measures Z with a parity sign. -/
theorem mirror_equations_at_collision (p : ℕ) [NeZero p] (hd : 2 ≤ collisionPeriod p)
    (c : Fin 2 → ℂ) :
    let d := collisionPeriod p
    let n := d + 1
    let q := (2 : ℝ) ^ n
    let s := (-1 : ℝ) ^ (d - 1)
    let Z := (coinZX c).1
    let X := (coinZX c).2
    q * mirrorDifference p n c (edgePosition p n 0) = 4 * s * Z ∧
    q * mirrorDifference p n c (edgePosition p n 1) =
      4 * ((d : ℝ) - 1) * Z + 2 * d * ((d : ℝ) - 2) * X := by
  obtain ⟨h0, h1⟩ := response_rows_at p hd
  simp only [mirror_difference_eq, h0, h1, zero_mul, add_zero]
  have hq : (2 : ℝ) ^ (collisionPeriod p + 1) ≠ 0 := by positivity
  constructor <;> field_simp

/-- From step three to the first collision, the two edge differences recover both coordinates. -/
theorem coinZX_from_edges_before_collision (p n : ℕ) [NeZero p] (hn : 3 ≤ n)
    (hd : n ≤ collisionPeriod p) (c : Fin 2 → ℂ) :
    let q := (2 : ℝ) ^ n
    let X := q * mirrorDifference p n c (edgePosition p n 0) / 2
    let Z := (q * mirrorDifference p n c (edgePosition p n 1) -
      2 * ((n : ℝ) - 1) * ((n : ℝ) - 3) * X) / (4 * ((n : ℝ) - 2))
    coinZX c = (Z, X) := by
  obtain ⟨h0, h1⟩ := mirror_equations_before_collision p n (by omega) hd c
  dsimp only
  have hx : (coinZX c).2 = (2 : ℝ) ^ n * mirrorDifference p n c (edgePosition p n 0) / 2 := by
    linarith only [h0]
  refine Prod.ext ?_ hx
  dsimp only
  rw [← hx, h1]
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  field_simp
  ring

/-- At the first collision with d at least three, the edge differences recover both coordinates. -/
theorem coinZX_from_edges_at_collision (p : ℕ) [NeZero p] (hd : 3 ≤ collisionPeriod p)
    (c : Fin 2 → ℂ) :
    let d := collisionPeriod p
    let n := d + 1
    let q := (2 : ℝ) ^ n
    let s := (-1 : ℝ) ^ (d - 1)
    let Z := s * (q * mirrorDifference p n c (edgePosition p n 0)) / 4
    let X := (q * mirrorDifference p n c (edgePosition p n 1) -
      4 * ((d : ℝ) - 1) * Z) / (2 * d * ((d : ℝ) - 2))
    coinZX c = (Z, X) := by
  obtain ⟨h0, h1⟩ := mirror_equations_at_collision p (by omega) c
  let d := collisionPeriod p
  let n := d + 1
  let s := (-1 : ℝ) ^ (d - 1)
  have hz : (coinZX c).1 = s * ((2 : ℝ) ^ n * mirrorDifference p n c (edgePosition p n 0)) / 4 := by
    rw [h0]
    linear_combination -(coinZX c).1 * collision_sign_sq d
  dsimp only
  refine Prod.ext hz ?_
  dsimp only
  rw [← hz, h1]
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  have hd'' : (0 : ℝ) < d := by linarith only [hd']
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hd''.ne')
    (sub_ne_zero.mpr hd'.ne'))).2
  ring

private lemma equality_iff_edge_zeros (p n : ℕ) [NeZero p] (c : Fin 2 → ℂ) (hc : UnitSpinor c)
    (hzero : mirrorDifference p n c (edgePosition p n 0) = 0 →
      mirrorDifference p n c (edgePosition p n 1) = 0 → coinZX c = (0, 0)) :
    geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      mirrorDifference p n c (edgePosition p n 0) = 0 ∧
      mirrorDifference p n c (edgePosition p n 1) = 0 := by
  rw [(equality_iff p n c hc).1]
  constructor
  · intro h
    exact ⟨sub_eq_zero.mpr (h _), sub_eq_zero.mpr (h _)⟩
  · rintro ⟨h0, h1⟩ x
    apply sub_eq_zero.mp
    change mirrorDifference p n c x = 0
    rw [mirror_difference_eq, hzero h0 h1]
    simp

/-- From step three until collision, equality holds exactly for the circular rays.
The two edge differences alone test equality. -/
theorem equality_before_collision (p n : ℕ) [NeZero p] (hn : 3 ≤ n)
    (hd : n ≤ collisionPeriod p) (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0) ∧
    (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      mirrorDifference p n c (edgePosition p n 0) = 0 ∧
      mirrorDifference p n c (edgePosition p n 1) = 0) := by
  constructor
  · apply equality_iff_circular_of_rank_two p n c hc
    apply (response_rank_two_iff p n).2
    obtain ⟨h0, h1⟩ := amplitude_rows_before_collision p n (by omega) hd
    refine ⟨edgePosition p n 0, edgePosition p n 1, ?_⟩
    rw [h0, h1]
    let t := (Real.sqrt 2)⁻¹ ^ n
    have ht : 0 < t := by
      dsimp [t]
      positivity
    have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
    change t * (t * ((n : ℝ) - 3)) - t * (t * ((n : ℝ) - 1)) ≠ 0 ∧
      t * (t * ((n : ℝ) - 1)) + t * (t * ((n : ℝ) - 3)) ≠ 0
    constructor
    · rw [show t * (t * ((n : ℝ) - 3)) - t * (t * ((n : ℝ) - 1)) = -(2 * t ^ 2) by ring]
      exact neg_ne_zero.mpr (by positivity)
    · rw [show t * (t * ((n : ℝ) - 1)) + t * (t * ((n : ℝ) - 3)) =
        2 * t ^ 2 * ((n : ℝ) - 2) by ring]
      positivity
  · apply equality_iff_edge_zeros p n c hc
    intro h0 h1
    simpa [h0, h1] using coinZX_from_edges_before_collision p n hn hd c

/-- At the first collision with period at least three, the circular rays are precisely the
maximizers, and the two edge differences alone test equality. -/
theorem equality_at_collision (p : ℕ) [NeZero p] (hd : 3 ≤ collisionPeriod p)
    (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    let n := collisionPeriod p + 1
    (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0) ∧
    (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      mirrorDifference p n c (edgePosition p n 0) = 0 ∧
      mirrorDifference p n c (edgePosition p n 1) = 0) := by
  dsimp only
  constructor
  · apply equality_iff_circular_of_rank_two p _ c hc
    obtain ⟨h0, h1⟩ := response_rows_at p (by omega)
    refine ⟨edgePosition p (collisionPeriod p + 1) 0, edgePosition p (collisionPeriod p + 1) 1, ?_⟩
    rw [h0, h1]
    have hd' : (2 : ℝ) < collisionPeriod p := by
      exact_mod_cast (show 2 < collisionPeriod p by omega)
    simp only [zero_mul, sub_zero]
    apply mul_ne_zero
    · exact mul_ne_zero (by positivity) (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    · positivity
  · apply equality_iff_edge_zeros p _ c hc
    intro h0 h1
    simpa [h0, h1] using coinZX_from_edges_at_collision p hd c

private lemma four_cycle_rows (x : ZMod 4) :
    responseRow 4 3 x = (if x = edgePosition 4 3 0 then -1 / 2 else
      if x = edgePosition 4 3 1 then 1 / 2 else 0, 0) := by
  have hd : 2 ≤ collisionPeriod 4 := by decide
  obtain ⟨h0, h1⟩ := response_rows_at 4 hd
  change responseRow 4 3 (edgePosition 4 3 0) = _ at h0
  change responseRow 4 3 (edgePosition 4 3 1) = _ at h1
  have hne : edgePosition 4 3 1 ≠ edgePosition 4 3 0 := by decide
  by_cases hx0 : x = edgePosition 4 3 0
  · rw [hx0, h0]
    norm_num [collisionPeriod]
  by_cases hx1 : x = edgePosition 4 3 1
  · rw [hx1, h1]
    norm_num [collisionPeriod, hne]
  have hnone (r : ℕ) : r ∈ (∅ : Finset ℕ) ↔ r < 3 ∧ edgePosition 4 3 r = x := by
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hr he
    have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr' with rfl | rfl | rfl
    · exact hx0 he.symm
    · exact hx1 he.symm
    · have hperiod := edgePosition_period 4 3
      exact hx0 (he.symm.trans hperiod)
  have hrow : amplitudeRow 4 3 x = (0, 0) := by
    unfold amplitudeRow
    rw [walk_left_fold_eq_sum 4 3 (by omega) _ _ _ hnone,
      walk_left_fold_eq_sum 4 3 (by omega) _ _ _ hnone]
    simp
  simp [responseRow, hrow, hx0, hx1]

/-- At step three on four sites, the full mirror response has rank one.
The maximizing locus is the set of unit coins with Z equal to zero. -/
theorem four_cycle_three_step_failure (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    (∀ x y : ZMod 4, (responseRow 4 3 x).1 * (responseRow 4 3 y).2 -
      (responseRow 4 3 x).2 * (responseRow 4 3 y).1 = 0) ∧
    (∃ x : ZMod 4, responseRow 4 3 x ≠ (0, 0)) ∧
    (geometricEntanglement (walkState 4 3 c) = geometricEntanglement (walkState 4 3 cStar) ↔
      (coinZX c).1 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [four_cycle_rows x, four_cycle_rows y]
    simp
  · refine ⟨edgePosition 4 3 0, ?_⟩
    rw [four_cycle_rows]
    norm_num
  · rw [(equality_iff 4 3 c hc).1, (equality_iff 4 3 c hc).2]
    constructor
    · intro h
      have he := h (edgePosition 4 3 0)
      rw [four_cycle_rows] at he
      norm_num at he
      linarith only [he]
    · intro hz x
      rw [four_cycle_rows]
      simp [hz]

/-- The real equal-weight coin is a noncircular maximizer at step three on four sites. -/
theorem four_cycle_real_coin_maximizes :
    let c : Fin 2 → ℂ := ![↑((Real.sqrt 2)⁻¹), ↑((Real.sqrt 2)⁻¹)]
    UnitSpinor c ∧
    geometricEntanglement (walkState 4 3 c) = geometricEntanglement (walkState 4 3 cStar) ∧
    ¬ (c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0) := by
  dsimp only
  let c : Fin 2 → ℂ := ![↑((Real.sqrt 2)⁻¹), ↑((Real.sqrt 2)⁻¹)]
  have hc : UnitSpinor c := by
    unfold UnitSpinor
    rw [Fin.sum_univ_two]
    simp [c, Complex.normSq_ofReal]
    norm_num
  refine ⟨hc, (four_cycle_three_step_failure c hc).2.2.mpr (by simp [coinZX, c]), ?_⟩
  intro h
  rcases h with h | h
  all_goals
    have he := congrArg Complex.re h
    simp [Complex.mul_re] at he

end D5.S3.Quantum.Walks.HadamardCycleEdgeReadouts
