/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticResidueColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerQuadraticResidueColumns
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Quadratic Residue Columns for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicReadout

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

private def columnAMask (a : Bool) (i : ℕ) : ℕ :=
  if a == decide (i % 4 = 1 ∨ i % 4 = 2) then 0xee else 0x44

private def columnBMask (a : Bool) (i : ℕ) : ℕ :=
  if a then [0x88, 0x44, 0x22, 0x11][i % 4]! else [0xdd, 0xee, 0x77, 0xbb][i % 4]!

private def maskBit (k r : ℕ) : F := bit (k.testBit (r % 8))

private def QuadraticMaskReadout : Prop :=
  ∀ (L i u : ℕ) (a : Bool), 1 ≤ i → i < L - 1 → L % 4 = 0 →
    PowerSeries.coeff u (columnA L i a true false) = maskBit (columnAMask a i) u ∧
    PowerSeries.coeff u (columnB i a true false) = maskBit (columnBMask a i) u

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

private theorem periodValue_congr (a : Bool) {x y : ℕ} (h : x % 8 = y % 8) :
    periodValue a true false x = periodValue a true false y := by
  unfold periodValue
  rw [← period_mod a true false x, ← period_mod a true false y, h]

private theorem period_block :
    ∀ (a : Bool), (∑ j ∈ Finset.range 8, periodValue a true false (j + 1)) = 0 := by
  decide +kernel

private noncomputable def prefixParity (a : Bool) (j : ℕ) : F :=
  ∑ r ∈ Finset.range ((j + 7) % 8), periodValue a true false (r + 1)

private theorem countPrefix_mod (a : Bool) (i : ℕ) (hi : 1 ≤ i) :
    countPrefix (periodValue a true false) i = prefixParity a (i % 8) := by
  let κ := periodValue a true false
  have hshift (q r : ℕ) : κ (q * 8 + r + 1) = κ (r + 1) :=
    periodValue_congr a (by omega)
  have hblocks (q : ℕ) : (∑ r ∈ Finset.range (q * 8), κ (r + 1)) = 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simp only [hshift]
      exact period_block a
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

private noncomputable def aNumeratorCoeff (a : Bool) (j n : ℕ) : F :=
  let κ := periodValue a true false
  scalarCoeff (1 + κ j) n + windowCoeff (fun r => κ (j + r) + κ (7 - j + r)) n

private noncomputable def bNumeratorCoeff (a : Bool) (j n : ℕ) : F :=
  let κ := periodValue a true false
  scalarCoeff (prefixParity a j + 1 + κ 0) n + windowCoeff (fun r => κ (j + r)) n

private def maskNumeratorCoeff (mask n : ℕ) : F :=
  windowCoeff (maskBit mask) n + shiftCoeff 8 (windowCoeff (maskBit mask)) n

-- Both cleared polynomials have degree at most 15.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem mask_certificate :
    ∀ (a : Bool) (j : Fin 8) (n : Fin 16),
      shiftCoeff 1 (binomialProduct 6 (aNumeratorCoeff a j)) n =
          maskNumeratorCoeff (columnAMask a j) n ∧
      binomialProduct 7 (bNumeratorCoeff a j) n =
          maskNumeratorCoeff (columnBMask a j) n := by
  decide +kernel

private theorem mask_certificate_all (a : Bool) (j n : ℕ) (hj : j < 8) :
    shiftCoeff 1 (binomialProduct 6 (aNumeratorCoeff a j)) n =
        maskNumeratorCoeff (columnAMask a j) n ∧
    binomialProduct 7 (bNumeratorCoeff a j) n =
        maskNumeratorCoeff (columnBMask a j) n := by
  by_cases hn : n < 16
  · exact mask_certificate a ⟨j, hj⟩ ⟨n, hn⟩
  · have hA : binomialProduct 6 (aNumeratorCoeff a j) (n - 1) = 0 := by
      apply binomialProduct_eq_zero 6 8 _ _ _ (by omega)
      intro r hr
      simp [aNumeratorCoeff, scalarCoeff, windowCoeff, show r ≠ 0 by omega,
        show r ≠ 8 by omega, show ¬ r < 8 by omega]
    have hB : binomialProduct 7 (bNumeratorCoeff a j) n = 0 := by
      apply binomialProduct_eq_zero 7 8 _ _ _ (by omega)
      intro r hr
      simp [bNumeratorCoeff, scalarCoeff, windowCoeff, show r ≠ 0 by omega,
        show r ≠ 8 by omega, show ¬ r < 8 by omega]
    simp [shiftCoeff, maskNumeratorCoeff, windowCoeff, hA, hB,
      show 1 ≤ n by omega, show 8 ≤ n by omega, show ¬ n < 8 by omega,
      show ¬ n - 8 < 8 by omega]

private theorem cleared_masks (a : Bool) (j : ℕ) (hj : j < 8) :
    T ^ 1 * (P ^ 6 * PowerSeries.mk (aNumeratorCoeff a j)) =
        P ^ 8 * window (maskBit (columnAMask a j)) ∧
    P ^ 7 * PowerSeries.mk (bNumeratorCoeff a j) =
        P ^ 8 * window (maskBit (columnBMask a j)) := by
  constructor
  · apply PowerSeries.ext
    intro n
    rw [coeff_period_mul]
    simpa only [coeff_shift, coeff_P_pow_mul, PowerSeries.coeff_mk,
      window, maskNumeratorCoeff] using (mask_certificate_all a j n hj).1
  · apply PowerSeries.ext
    intro n
    rw [coeff_period_mul]
    simpa only [coeff_P_pow_mul, PowerSeries.coeff_mk,
      window, maskNumeratorCoeff] using (mask_certificate_all a j n hj).2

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

private theorem quadratic_mask_readout : QuadraticMaskReadout := by
  intro L i u a hi hiL hL
  let κ := periodValue a true false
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
  have hκi : κ i = κ j := periodValue_congr a (by simp [j])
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
      PowerSeries.mk (aNumeratorCoeff a j) := by
    have hc : (1 : Series) + PowerSeries.C (κ i) = PowerSeries.C (1 + κ i) := by simp
    rw [mul_add, mul_add, hc, hs i, hs m]
    apply PowerSeries.ext
    intro n
    simp only [map_add (PowerSeries.coeff n), coeff_period_scalar, window, PowerSeries.coeff_mk, hκi,
      aNumeratorCoeff, windowCoeff, hfromi, hfromm]
    by_cases hn : n < 8 <;> simp [κ, hn, add_assoc]
  have hb : P ^ 8 * (PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) +
      seriesFrom κ i) = PowerSeries.mk (bNumeratorCoeff a j) := by
    have hc : PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) =
        PowerSeries.C (countPrefix κ i + 1 + κ 0) := by simp
    rw [mul_add, hc, hs i, countPrefix_mod a i hi]
    apply PowerSeries.ext
    intro n
    simp only [map_add (PowerSeries.coeff n), coeff_period_scalar, window, PowerSeries.coeff_mk, hfromi,
      bNumeratorCoeff, j, κ]
  have hmask (mask : ℕ) :
      P ^ 8 * window (maskBit mask) =
        (P ^ 8) ^ 2 * PowerSeries.mk (maskBit mask) := by
    rw [← clear_periodic (maskBit mask) (by simp [maskBit]), pow_two, mul_assoc]
  have hA : columnA L i a true false = PowerSeries.mk (maskBit (columnAMask a j)) := by
    apply cancel_period_square
    calc
      _ = T ^ 1 * ((P ^ 8 * V ^ 2) *
          (P ^ 8 * (1 + PowerSeries.C (κ i) + seriesFrom κ i + seriesFrom κ m))) := by
        rw [pow_two, pow_one, columnA]
        exact regroup_columnA (P ^ 8) T (V ^ 2) _
      _ = T ^ 1 * (P ^ 6 * PowerSeries.mk (aNumeratorCoeff a j)) := by rw [hpA, ha]
      _ = P ^ 8 * window (maskBit (columnAMask a j)) := (cleared_masks a j hj).1
      _ = _ := hmask _
  have hB : columnB i a true false = PowerSeries.mk (maskBit (columnBMask a j)) := by
    apply cancel_period_square
    calc
      _ = (P ^ 8 * V) * (P ^ 8 *
          (PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) + seriesFrom κ i)) := by
        rw [pow_two, columnB]
        exact mul_mul_mul_comm (P ^ 8) (P ^ 8) V _
      _ = P ^ 7 * PowerSeries.mk (bNumeratorCoeff a j) := by rw [hpB, hb]
      _ = P ^ 8 * window (maskBit (columnBMask a j)) := (cleared_masks a j hj).2
      _ = _ := hmask _
  constructor
  · rw [hA, PowerSeries.coeff_mk]
    have hm4 : j % 4 = i % 4 := by dsimp [j]; omega
    simp only [columnAMask, hm4]
  · rw [hB, PowerSeries.coeff_mk]
    have hm4 : j % 4 = i % 4 := by dsimp [j]; omega
    simp only [columnBMask, hm4]


private theorem halfSize_mod_four (K : ℕ) (hK : 3 ≤ K) : halfSize K % 4 = 0 := by
  unfold halfSize
  rw [show K - 1 = 2 + (K - 3) by omega, pow_add]
  omega

theorem quadratic_column_formula (K : ℕ) (a : Bool) (hK : 3 ≤ K) :
    columnFormula (halfSize K) a := by
  intro e he u _ hu
  have hL := halfSize_mod_four K hK
  have h := column_coeff_series (halfSize K) (e+1) u a true false (by omega) (by omega)
    hu hL K (dyadicSize K (by omega))
  rw [(quadratic_mask_readout _ _ _ a (by omega) (by omega) hL).1,
    (quadratic_mask_readout _ _ _ a (by omega) (by omega) hL).2] at h
  exact h

end BlattnerAffine.Cubic

end

section

namespace BlattnerAffine.Cubic

private theorem prefix_one (L : ℕ) (z : ℕ → F) : prefixSum L z 1 = 0 := by
  simp [prefixSum, ind, show ∀ e : ℕ, ¬ e + 1 < 1 by omega]

private theorem prefix_top (L : ℕ) (z : ℕ → F) : prefixSum L z (L - 1) = total L z := by
  unfold prefixSum total
  apply Finset.sum_congr rfl
  intro e he
  have hh : e + 1 < L - 1 := by have := Finset.mem_range.mp he; omega
  simp [ind, hh]

theorem prefix_succ (L : ℕ) (z : ℕ → F) (u : ℕ) (hu : 0 < u) (huL : u < L - 1) :
    prefixSum L z (u+1) = prefixSum L z u + z (u-1) := by
  have hterm (e : ℕ) : z e * ind (e+1<u+1) =
      z e * ind (e+1<u) + (if e = u - 1 then z e else 0) := by
    by_cases h₁ : e + 1 < u
    · simp [ind, h₁, show e+1<u+1 by omega, show e ≠ u-1 by omega]
    · by_cases h₂ : e = u-1
      · simp [ind, h₂, show u-1+1<u+1 by omega, show ¬ u-1+1<u by omega]
      · simp [ind, h₁, h₂, show ¬ e+1<u+1 by omega]
  unfold prefixSum
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single_of_mem (u-1)
    (Finset.mem_range.mpr (by omega)) (fun e _ he => ite_eq_right he), ite_eq_left rfl]

private theorem prefix_pair (G : ℕ) (z : ℕ → F) (j : ℕ) (hj : j < 2*G-1) :
    prefixSum (4*G) z (2*j+1) + prefixSum (4*G) z (2*j+3) =
        z (2*j) + z (2*j+1) := by
  have h₁ := prefix_succ (4*G) z (2*j+1) (by omega) (by omega)
  have h₂ := prefix_succ (4*G) z (2*j+2) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h₁ h₂
  rw [show 2*j+3 = 2*j+2+1 by omega, h₂, show 2*j+2 = 2*j+1+1 by omega, h₁]
  rw [← add_assoc, ← add_assoc, add_self_binary, zero_add, Nat.add_sub_cancel]

private theorem oddCubicSupport_pair (j : ℕ) :
    oddCubicSupport (2*j+1) + oddCubicSupport (2*j+3) = ind (j % 2 = 0) := by
  have h := (show ∀ i : Fin 4,
    oddCubicSupport (2*i.val+1) + oddCubicSupport (2*i.val+3) = ind (i.val%2=0) by decide)
  simpa only [oddCubicSupport, show (2*(j%4)+1)%8 = (2*j+1)%8 by omega,
    show (2*(j%4)+3)%8 = (2*j+3)%8 by omega, show j%4%2=j%2 by omega]
    using h ⟨j%4, Nat.mod_lt _ (by decide)⟩

private theorem oddCubicSupport_reflect (G u : ℕ) (hG : G%2=0) (hu : u ≤ 4*G) :
    oddCubicSupport (4*G-u) = oddCubicSupport u := by
  simp only [oddCubicSupport]
  have hmod : (4*G-u)%8 = (8-u%8)%8 := by omega
  rw [hmod]
  have h : ∀ i : Fin 8,
      (ind ((8-i.val)%8 = 3 ∨ (8-i.val)%8 = 5) : F) =
        ind (i.val%8=3 ∨ i.val%8=5) := by decide
  simpa only [Nat.mod_mod] using h ⟨u%8, Nat.mod_lt _ (by decide)⟩

/-- The prefix equations supplied by the quadratic column readout. -/
def QuadraticPrefixes (L : ℕ) (a : Bool) (z : ℕ → F) (p q γ : F) : Prop :=
  ∀ u, 0 < u → u < L →
    (u % 4 = 2 → prefixSum L z (L-u) + total L z + pairedPrefix L z (u/2) = q) ∧
    (u % 4 = 0 → pairedPrefix L z u + pairedPrefix L z (u/2) = 0) ∧
    (u % 2 = 1 → a = true →
      midResidues L z + total L z + prefixSum L z (L-u) = p + γ * oddCubicSupport u) ∧
    (u % 2 = 1 → a = false →
      midResidues L z + pairedPrefix L z u = p + γ * oddCubicSupport u)

private theorem prefix_odd_true (G : ℕ) (hG : 0 < G) (hGe : G%2=0) (z : ℕ → F)
    (p q γ : F) (h : QuadraticPrefixes (4*G) true z p q γ) :
    ∀ u, 0 < u → u < 4*G → u%2=1 → prefixSum (4*G) z u = γ * oddCubicSupport u := by
  let L := 4*G
  have hs₁ := (h 1 (by omega) (by omega)).2.2.1 rfl rfl
  rw [prefix_top] at hs₁
  have hz₁ : oddCubicSupport 1 = 0 := by decide
  rw [hz₁, mul_zero, add_zero, add_assoc, add_self_binary, add_zero] at hs₁
  have hs₂ := (h (L-1) (by dsimp [L]; omega) (by dsimp [L]; omega)).2.2.1 (by dsimp [L]; omega) rfl
  have hzero : oddCubicSupport (L-1) = 0 := by
    rw [oddCubicSupport_reflect G 1 hGe (by omega), hz₁]
  change midResidues L z = p at hs₁
  change midResidues L z + total L z + prefixSum L z (L - (L-1)) = _ at hs₂
  rw [hzero, mul_zero, add_zero, show L-(L-1)=1 by dsimp [L]; omega, prefix_one, add_zero,
    hs₁, add_eq_left] at hs₂
  intro u hu hU huodd
  have hh := (h (L-u) (by dsimp [L]; omega) (by dsimp [L]; omega)).2.2.1 (by dsimp [L]; omega) rfl
  change midResidues L z + total L z + prefixSum L z (L - (L-u)) = _ at hh
  rw [show L-(L-u)=u by dsimp [L]; omega, hs₁, hs₂, add_zero,
    oddCubicSupport_reflect G u hGe (by omega), add_left_cancel_iff] at hh
  exact hh

private theorem prefix_odd_false (G : ℕ) (hG : 0 < G) (z : ℕ → F)
    (p q γ : F) (h : QuadraticPrefixes (4*G) false z p q γ) :
    ∀ u, 0 < u → u < 4*G → u%2=1 →
      pairedPrefix (4*G) z u = total (4*G) z + γ * oddCubicSupport u := by
  have hs := (h 1 (by omega) (by omega)).2.2.2 rfl rfl
  have hz : oddCubicSupport 1 = 0 := by decide
  rw [pairedPrefix, prefix_one, prefix_top, zero_add, hz, mul_zero, add_zero] at hs
  intro u hu hU he
  have hh := (h u hu hU).2.2.2 he rfl
  rw [← hs, add_assoc, add_left_cancel_iff] at hh
  exact hh

theorem flip_pairs_of_quadratic_prefixes (G : ℕ) (hG : 0 < G) (hGe : G%2=0)
    (a : Bool) (z : ℕ → F) (p q γ : F) (h : QuadraticPrefixes (4*G) a z p q γ)
    (j : ℕ) (hj : j < 2*G-1) :
    let r := 2*G-2-j
    let D (i : ℕ) := z (2*i) + z (2*i+1)
    (if a then D j else D j + D r) = γ * ind (j%2=0) := by
  dsimp only
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    let r := 2*G-2-j
    have hr : r < 2*G-1 := by dsimp [r]; omega
    rw [← prefix_pair G z j hj, ← prefix_pair G z r hr]
    have hleft := prefix_odd_false G hG z p q γ h (2*j+1) (by omega) (by omega) (by omega)
    have hright := prefix_odd_false G hG z p q γ h (2*j+3) (by omega) (by omega) (by omega)
    unfold pairedPrefix at hleft hright
    rw [show 4*G-(2*j+1)=2*r+3 by dsimp [r]; omega] at hleft
    rw [show 4*G-(2*j+3)=2*r+1 by dsimp [r]; omega] at hright
    calc
      _ = (prefixSum (4*G) z (2*j+1) + prefixSum (4*G) z (2*r+3)) +
          (prefixSum (4*G) z (2*j+3) + prefixSum (4*G) z (2*r+1)) := by abel
      _ = _ := by
        rw [hleft, hright, ← oddCubicSupport_pair, mul_add]
        simp only [← add_assoc]
        rw [add_comm _ (total (4*G) z), ← add_assoc, add_self_binary, zero_add]
  · simp only [ite_true]
    rw [← prefix_pair G z j hj, prefix_odd_true G hG hGe z p q γ h _ (by omega) (by omega)
      (by omega), prefix_odd_true G hG hGe z p q γ h _ (by omega) (by omega) (by omega),
      ← mul_add, oddCubicSupport_pair]

theorem zero_cubic_prefixes (G : ℕ) (hG : 0 < G) (z : ℕ → F) (p q : F)
    (h : QuadraticPrefixes (4*G) false z p q 0) :
    (∀ u, 0 < u → u < 4*G → u%4=2 → prefixSum (4*G) z u = q) ∧
    (∀ i, 1 ≤ i → i < 4*G-1 → z (i-1) + z (4*G-2-i) = total (4*G) z) := by
  have hodd (u : ℕ) (hu : 0 < u) (hU : u < 4*G) (hp : u%2=1) :
      pairedPrefix (4*G) z u = total (4*G) z := by
    simpa only [zero_mul, add_zero] using prefix_odd_false G hG z p q 0 h u hu hU hp
  have hmod (u : ℕ) (hu : 0 < u) (hU : u < 4*G) (hp : u%4=2) :
      prefixSum (4*G) z u = q := by
    have hh := (h (4*G-u) (by omega) (by omega)).1 (by omega)
    rw [show 4*G-(4*G-u)=u by omega, hodd _ (by omega) (by omega) (by omega),
      add_assoc, add_self_binary, add_zero] at hh
    exact hh
  refine ⟨hmod, ?_⟩
  have heven (u : ℕ) (hu : 0 < u) (hU : u < 4*G) (hp : u%2=0) :
      pairedPrefix (4*G) z u = 0 := by
    induction u using Nat.strong_induction_on with
    | h u ih =>
      by_cases hm : u%4=2
      · unfold pairedPrefix
        rw [hmod u hu hU hm, hmod (4*G-u) (by omega) (by omega) (by omega),
          add_self_binary]
      · have hh := (h u hu hU).2.1 (by omega)
        rw [ih (u/2) (by omega) (by omega) (by omega) (by omega), add_zero] at hh
        exact hh
  intro i hi hI
  let L := 4*G
  have hf := prefix_succ L z i (by omega) (by dsimp [L]; omega)
  have hg := prefix_succ L z (L-i-1) (by dsimp [L]; omega) (by dsimp [L]; omega)
  rw [show L-i-1+1=L-i by dsimp [L]; omega,
    show L-i-1-1=L-2-i by dsimp [L]; omega] at hg
  have heq : z (i-1) + z (L-2-i) = pairedPrefix L z i + pairedPrefix L z (i+1) := by
    unfold pairedPrefix
    rw [show L-(i+1)=L-i-1 by omega, hf, hg]
    have hz (x y : F) : x+y+x+y=0 := by
      rw [add_assoc x y x, add_comm y x, ← add_assoc, add_self_binary, zero_add, add_self_binary]
    calc
      _ = (prefixSum L z i + prefixSum L z (L-i-1) +
          prefixSum L z i + prefixSum L z (L-i-1)) + (z (i-1) + z (L-2-i)) := by
        rw [hz, zero_add]
      _ = _ := by ac_rfl
  rw [heq]
  by_cases hp : i%2=0
  · rw [heven i (by omega) (by omega) hp, hodd (i+1) (by omega) (by omega) (by omega), zero_add]
  · rw [hodd i (by omega) (by omega) (by omega), heven (i+1) (by omega) (by omega)
      (by omega), add_zero]

end BlattnerAffine.Cubic

end
