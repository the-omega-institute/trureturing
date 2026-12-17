/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicMask
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicMask
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Mask for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicReadout

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

def columnAMask (a b : Bool) (i : ℕ) : ℕ :=
  (if b then
    if a then [0x6c, 0x82, 0x28, 0xc6, 0xc6, 0x28, 0x82, 0x6c]
    else [0xc6, 0x28, 0x82, 0x6c, 0x6c, 0x82, 0x28, 0xc6]
  else
    if a then [0x28, 0x6c, 0xc6, 0x82, 0x82, 0xc6, 0x6c, 0x28]
    else [0x82, 0xc6, 0x6c, 0x28, 0x28, 0x6c, 0xc6, 0x82])[i % 8]!

def columnBMask (a b : Bool) (i : ℕ) : ℕ :=
  (if b then
    if a then [0x9c, 0x4e, 0x27, 0x93, 0xc9, 0xe4, 0x72, 0x39]
    else [0xc9, 0xe4, 0x72, 0x39, 0x9c, 0x4e, 0x27, 0x93]
  else
    if a then [0xbe, 0x5f, 0xaf, 0xd7, 0xeb, 0xf5, 0xfa, 0x7d]
    else [0xeb, 0xf5, 0xfa, 0x7d, 0xbe, 0x5f, 0xaf, 0xd7])[i % 8]!

def maskBit (k r : ℕ) : F := bit (k.testBit (r % 8))

/-- Proposed first obligation. Clear the common factor `1 + T^8` in both series. -/
def CubicMaskReadout : Prop :=
  ∀ (L i u : ℕ) (a b : Bool), 1 ≤ i → i < L - 1 → L % 4 = 0 →
    PowerSeries.coeff u (columnA L i a b true) = maskBit (columnAMask a b i) u ∧
    PowerSeries.coeff u (columnB i a b true) = maskBit (columnBMask a b i) u

private def windowCoeff (f : ℕ → F) (n : ℕ) : F :=
  if n < 8 then f n else 0

private noncomputable def window (f : ℕ → F) : Series :=
  PowerSeries.mk (windowCoeff f)

private def shiftCoeff (shift : ℕ) (f : ℕ → F) (n : ℕ) : F :=
  if shift ≤ n then f (n - shift) else 0

private theorem coeff_shift (shift : ℕ) (S : Series) (n : ℕ) :
    PowerSeries.coeff n (T ^ shift * S) =
      shiftCoeff shift (fun d => PowerSeries.coeff d S) n :=
  PowerSeries.coeff_X_pow_mul' S shift n

private theorem coeff_period_mul (S : Series) (n : ℕ) :
    PowerSeries.coeff n (P ^ 8 * S) =
      PowerSeries.coeff n S + shiftCoeff 8 (fun d => PowerSeries.coeff d S) n := by
  rw [show P ^ 8 = 1 + T ^ 8 from P_dyadic 3, add_mul, one_mul, map_add, coeff_shift]

private theorem clear_periodic (f : ℕ → F) (hf : ∀ n, f (n % 8) = f n) :
    P ^ 8 * PowerSeries.mk f = window f := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_period_mul, PowerSeries.coeff_mk, window, windowCoeff, shiftCoeff]
  by_cases hn : n < 8
  · simp [hn, show ¬ 8 ≤ n by omega]
  · have hmod : (n - 8) % 8 = n % 8 := by omega
    have hperiod : f (n - 8) = f n := by
      rw [← hf (n - 8), hmod, hf n]
    simp [hn, show 8 ≤ n by omega, hperiod, add_self_binary]

private theorem periodValue_congr (a b : Bool) {x y : ℕ} (h : x % 8 = y % 8) :
    periodValue a b true x = periodValue a b true y := by
  unfold periodValue
  rw [← period_mod a b true x, ← period_mod a b true y, h]

private theorem period_block :
    ∀ (a b : Bool), (∑ j ∈ Finset.range 8, periodValue a b true (j + 1)) = 0 := by
  decide +kernel

private noncomputable def prefixParity (a b : Bool) (j : ℕ) : F :=
  ∑ r ∈ Finset.range ((j + 7) % 8), periodValue a b true (r + 1)

private theorem countPrefix_mod (a b : Bool) (i : ℕ) (hi : 1 ≤ i) :
    countPrefix (periodValue a b true) i = prefixParity a b (i % 8) := by
  let κ := periodValue a b true
  have hshift (q r : ℕ) : κ (q * 8 + r + 1) = κ (r + 1) :=
    periodValue_congr a b (by omega)
  have hblocks (q : ℕ) : (∑ r ∈ Finset.range (q * 8), κ (r + 1)) = 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simp only [hshift]
      exact period_block a b
  have hsplit : i - 1 = (i - 1) / 8 * 8 + (i % 8 + 7) % 8 := by omega
  unfold countPrefix prefixParity
  rw [hsplit, Finset.sum_range_add, hblocks, zero_add]
  exact Finset.sum_congr rfl fun r _ => hshift _ r

private def scalarCoeff (x : F) (n : ℕ) : F :=
  if n = 0 ∨ n = 8 then x else 0

private theorem coeff_period_scalar (x : F) (n : ℕ) :
    PowerSeries.coeff n (P ^ 8 * PowerSeries.C x) = scalarCoeff x n := by
  simp only [coeff_period_mul, PowerSeries.coeff_C, shiftCoeff, scalarCoeff]
  by_cases h0 : n = 0
  · subst n
    simp
  by_cases h8 : n = 8
  · subst n
    simp
  by_cases h : 8 ≤ n
  · simp [h0, h8, h, show n - 8 ≠ 0 by omega]
  · simp [h0, h8, h]

private theorem coeff_P_pow (k n : ℕ) :
    PowerSeries.coeff n (P ^ k) = (k.choose n : F) := by
  have h : (((1 + Polynomial.X : F[X]) ^ k : F[X]) : Series) = P ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ, Polynomial.coe_mul, ih, Polynomial.coe_add,
        Polynomial.coe_one, Polynomial.coe_X, P]
  rw [← h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

private def binomialProduct (k : ℕ) (f : ℕ → F) (n : ℕ) : F :=
  ∑ j ∈ Finset.range (n + 1), (k.choose j : F) * f (n - j)

private theorem coeff_P_pow_mul (k : ℕ) (S : Series) (n : ℕ) :
    PowerSeries.coeff n (P ^ k * S) =
      binomialProduct k (fun d => PowerSeries.coeff d S) n := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j d => PowerSeries.coeff j (P ^ k) * PowerSeries.coeff d S) n]
  simp only [coeff_P_pow, binomialProduct]

private theorem binomialProduct_eq_zero (k d n : ℕ) (f : ℕ → F)
    (hf : ∀ r, d < r → f r = 0) (hn : k + d < n) :
    binomialProduct k f n = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : k < j
  · simp [Nat.choose_eq_zero_of_lt hj]
  · simp [hf (n - j) (by omega)]

private noncomputable def aNumeratorCoeff (a b : Bool) (j n : ℕ) : F :=
  let κ := periodValue a b true
  scalarCoeff (1 + κ j) n + windowCoeff (fun r => κ (j + r) + κ (7 - j + r)) n

private noncomputable def bNumeratorCoeff (a b : Bool) (j n : ℕ) : F :=
  let κ := periodValue a b true
  scalarCoeff (prefixParity a b j + 1 + κ 0) n + windowCoeff (fun r => κ (j + r)) n

private def maskNumeratorCoeff (mask n : ℕ) : F :=
  windowCoeff (maskBit mask) n + shiftCoeff 8 (windowCoeff (maskBit mask)) n

-- Both cleared polynomials have degree at most 15.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem mask_certificate :
    ∀ (a b : Bool) (j : Fin 8) (n : Fin 16),
      shiftCoeff 1 (binomialProduct 6 (aNumeratorCoeff a b j)) n =
          maskNumeratorCoeff (columnAMask a b j) n ∧
      binomialProduct 7 (bNumeratorCoeff a b j) n =
          maskNumeratorCoeff (columnBMask a b j) n := by
  decide +kernel

private theorem mask_certificate_all (a b : Bool) (j n : ℕ) (hj : j < 8) :
    shiftCoeff 1 (binomialProduct 6 (aNumeratorCoeff a b j)) n =
        maskNumeratorCoeff (columnAMask a b j) n ∧
    binomialProduct 7 (bNumeratorCoeff a b j) n =
        maskNumeratorCoeff (columnBMask a b j) n := by
  by_cases hn : n < 16
  · exact mask_certificate a b ⟨j, hj⟩ ⟨n, hn⟩
  · have hA : binomialProduct 6 (aNumeratorCoeff a b j) (n - 1) = 0 := by
      apply binomialProduct_eq_zero 6 8 _ _ _ (by omega)
      intro r hr
      simp [aNumeratorCoeff, scalarCoeff, windowCoeff, show r ≠ 0 by omega,
        show r ≠ 8 by omega, show ¬ r < 8 by omega]
    have hB : binomialProduct 7 (bNumeratorCoeff a b j) n = 0 := by
      apply binomialProduct_eq_zero 7 8 _ _ _ (by omega)
      intro r hr
      simp [bNumeratorCoeff, scalarCoeff, windowCoeff, show r ≠ 0 by omega,
        show r ≠ 8 by omega, show ¬ r < 8 by omega]
    simp [shiftCoeff, maskNumeratorCoeff, windowCoeff, hA, hB,
      show 1 ≤ n by omega, show 8 ≤ n by omega, show ¬ n < 8 by omega,
      show ¬ n - 8 < 8 by omega]

private theorem cleared_masks (a b : Bool) (j : ℕ) (hj : j < 8) :
    T ^ 1 * (P ^ 6 * PowerSeries.mk (aNumeratorCoeff a b j)) =
        P ^ 8 * window (maskBit (columnAMask a b j)) ∧
    P ^ 7 * PowerSeries.mk (bNumeratorCoeff a b j) =
        P ^ 8 * window (maskBit (columnBMask a b j)) := by
  constructor
  · apply PowerSeries.ext
    intro n
    rw [coeff_period_mul]
    simpa only [coeff_shift, coeff_P_pow_mul, PowerSeries.coeff_mk,
      window, maskNumeratorCoeff] using (mask_certificate_all a b j n hj).1
  · apply PowerSeries.ext
    intro n
    rw [coeff_period_mul]
    simpa only [coeff_P_pow_mul, PowerSeries.coeff_mk,
      window, maskNumeratorCoeff] using (mask_certificate_all a b j n hj).2

private theorem cancel_period_square {S R : Series}
    (h : (P ^ 8) ^ 2 * S = (P ^ 8) ^ 2 * R) : S = R := by
  have hinv : V ^ 16 * (P ^ 8) ^ 2 = 1 := by
    rw [← pow_mul, show 8 * 2 = 16 by rfl, ← mul_pow, mul_comm V P, P_V, one_pow]
  have hm := congrArg (fun z => V ^ 16 * z) h
  change V ^ 16 * ((P ^ 8) ^ 2 * S) = V ^ 16 * ((P ^ 8) ^ 2 * R) at hm
  simpa only [← mul_assoc, hinv, one_mul] using hm

private theorem regroup_columnA (p t v x : Series) :
    (p * p) * ((t * v) * x) = t * ((p * v) * (p * x)) := by
  ac_rfl

theorem cubic_mask_readout : CubicMaskReadout := by
  intro L i u a b hi hiL hL
  let κ := periodValue a b true
  let j := i % 8
  let m := 2 * L - 1 - i
  have hj : j < 8 := Nat.mod_lt _ (by decide)
  have hm : m % 8 = (7 - j) % 8 := by
    dsimp only [m, j]
    omega
  have hstart (x y : ℕ) (hxy : x % 8 = y % 8) (n : ℕ) :
      κ (x + n) = κ (y + n) := by
    apply periodValue_congr
    rw [Nat.add_mod x n 8, Nat.add_mod y n 8, hxy]
  have hκi : κ i = κ j := periodValue_congr a b (by simp [j])
  have hfromi : ∀ n, κ (i + n) = κ (j + n) :=
    hstart i j (by simp [j])
  have hfromm : ∀ n, κ (m + n) = κ (7 - j + n) :=
    hstart m (7 - j) hm
  have hs (x : ℕ) : P ^ 8 * seriesFrom κ x = window (fun n => κ (x + n)) := by
    exact clear_periodic _ (fun n => by
      apply periodValue_congr
      rw [Nat.add_mod x (n % 8) 8, Nat.add_mod x n 8, Nat.mod_mod])
  have hpA : P ^ 8 * V ^ 2 = P ^ 6 := by
    rw [show (8 : ℕ) = 6 + 2 by rfl, pow_add, mul_assoc, ← mul_pow, P_V, one_pow, mul_one]
  have hpB : P ^ 8 * V = P ^ 7 := by
    rw [show (8 : ℕ) = 7 + 1 by rfl, pow_add, pow_one, mul_assoc, P_V, mul_one]
  have ha : P ^ 8 * (1 + PowerSeries.C (κ i) + seriesFrom κ i + seriesFrom κ m) =
      PowerSeries.mk (aNumeratorCoeff a b j) := by
    have hc : (1 : Series) + PowerSeries.C (κ i) = PowerSeries.C (1 + κ i) := by simp
    rw [mul_add, mul_add, hc, hs i, hs m]
    apply PowerSeries.ext
    intro n
    simp only [map_add (PowerSeries.coeff n), coeff_period_scalar, window, PowerSeries.coeff_mk, hκi,
      aNumeratorCoeff, windowCoeff, hfromi, hfromm]
    by_cases hn : n < 8 <;> simp [κ, hn, add_assoc]
  have hb : P ^ 8 * (PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) +
      seriesFrom κ i) = PowerSeries.mk (bNumeratorCoeff a b j) := by
    have hc : PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) =
        PowerSeries.C (countPrefix κ i + 1 + κ 0) := by simp
    rw [mul_add, hc, hs i, countPrefix_mod a b i hi]
    apply PowerSeries.ext
    intro n
    simp only [map_add (PowerSeries.coeff n), coeff_period_scalar, window, PowerSeries.coeff_mk, hfromi,
      bNumeratorCoeff, j, κ]
  have hmask (mask : ℕ) :
      P ^ 8 * window (maskBit mask) =
        (P ^ 8) ^ 2 * PowerSeries.mk (maskBit mask) := by
    rw [← clear_periodic (maskBit mask) (by simp [maskBit]), pow_two, mul_assoc]
  have hA : columnA L i a b true = PowerSeries.mk (maskBit (columnAMask a b j)) := by
    apply cancel_period_square
    calc
      _ = T ^ 1 * ((P ^ 8 * V ^ 2) *
          (P ^ 8 * (1 + PowerSeries.C (κ i) + seriesFrom κ i + seriesFrom κ m))) := by
        rw [pow_two, pow_one, columnA]
        exact regroup_columnA (P ^ 8) T (V ^ 2) _
      _ = T ^ 1 * (P ^ 6 * PowerSeries.mk (aNumeratorCoeff a b j)) := by rw [hpA, ha]
      _ = P ^ 8 * window (maskBit (columnAMask a b j)) := (cleared_masks a b j hj).1
      _ = _ := hmask _
  have hB : columnB i a b true = PowerSeries.mk (maskBit (columnBMask a b j)) := by
    apply cancel_period_square
    calc
      _ = (P ^ 8 * V) * (P ^ 8 *
          (PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) + seriesFrom κ i)) := by
        rw [pow_two, columnB]
        exact mul_mul_mul_comm (P ^ 8) (P ^ 8) V _
      _ = P ^ 7 * PowerSeries.mk (bNumeratorCoeff a b j) := by rw [hpB, hb]
      _ = P ^ 8 * window (maskBit (columnBMask a b j)) := (cleared_masks a b j hj).2
      _ = _ := hmask _
  constructor
  · rw [hA, PowerSeries.coeff_mk]
    simp only [columnAMask, j, Nat.mod_mod]
  · rw [hB, PowerSeries.coeff_mk]
    simp only [columnBMask, j, Nat.mod_mod]

end BlattnerAffine.Cubic

end
