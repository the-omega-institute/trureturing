/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicReadout
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicReadout
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Readout for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicGeometricRows
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerOrderedFold

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable def periodValue (a b c : Bool) (j : ℕ) : F := bit (period a b c j)

theorem periodValue_reflect (a b c : Bool) (L j : ℕ) (hL : L % 4 = 0)
    (hj : j ≤ 2*L-1) : periodValue a b c (2*L-1-j) = periodValue a b c j := by
  by_cases h : L = 0
  · have hj' : j=0 := by omega
    simp [h, hj']
  have hres : (2*L-1-j)%8 = 7-j%8 := by omega
  have cert : ∀ (a b c : Bool) (r : Fin 8),
    period a b c (7-r.val) = period a b c r := by decide
  rw [periodValue, periodValue, ← period_mod a b c (2*L-1-j), ← period_mod a b c j, hres,
    cert a b c ⟨j%8, Nat.mod_lt _ (by decide)⟩]

private theorem geometric_step (L : ℕ) (κ : ℕ → F) (i : ℕ) :
    G L κ i = C₂ L (κ i) + t L * G L κ (i+1) := by
  have h := congrArg (trunc L) (seriesFrom_step κ i)
  simp only [map_add, map_mul] at h
  exact h

private theorem mul_pow_cutoff (L a b : ℕ) (h : L ≤ a+b) :
    t L^a * t L^b = 0 := by rw [← pow_add, trunc_pow_zero _ _ h]

private theorem central_pairs (L i : ℕ) (hi : 1 ≤ i) (hL : i < L-1) :
    scaledPair L (2*L-1) i (L-1) + scaledPair L (2*L-1) i L =
      E L 1 * t L^(L-i) := by
  unfold scaledPair
  rw [scale_double_ordered _ _ _ _ hi hL (by omega),
    scale_double_ordered _ _ _ _ hi (by omega) (by omega),
    show 2*L-1-(L-1)=L by omega, show 2*L-1-L=L-1 by omega,
    E_large L L le_rfl]
  have h₁ := mul_pow_cutoff L 2 (L-1) (by omega)
  have h₂ : t L^2 * t L^(L-1-i-1) = t L^(L-i) := by rw [← pow_add, show 2+(L-1-i-1)=L-i by omega]
  have h₃ : t L^2 * t L^(L-i-1) = t L * t L^(L-i) := by rw [← pow_add, ← pow_succ', show 2+(L-i-1)=L-i+1 by omega]
  have h₄ := mul_pow_cutoff L i (L-i) (by omega)
  simp only [E, pow_one]
  linear_combination
    (1+t L^i)*(1+t L^(L-i-1))*h₁ +
    (1+t L^i)*h₂ + (1+t L^i)*h₃ +
    (1+t L)*h₄ + t L^2*(1+t L^i)*trunc_two L

private theorem reflected_pair (L i : ℕ) (hi : 1 ≤ i) (hL : i < L-1) :
    scaledPair L (2*L-1) i (2*L-1-i) =
      t L^2 + t L^(2*i+2) + t L^(2*L-2*i) := by
  unfold scaledPair
  rw [scale_double_ordered _ _ _ _ hi (by omega) (by omega),
    show 2*L-1-(2*L-1-i)=i by omega, show 2*L-1-i-i-1=2*L-2-2*i by omega]
  have ha : t L^i * t L^i = t L^(2*i) := by rw [← pow_add, show i+i=2*i by omega]
  have hb : t L^2 * t L^(2*i) = t L^(2*i+2) := by rw [← pow_add, show 2+2*i=2*i+2 by omega]
  have hc : t L^2 * t L^(2*L-2-2*i) = t L^(2*L-2*i) := by rw [← pow_add, show 2+(2*L-2-2*i)=2*L-2*i by omega]
  have hd := mul_pow_cutoff L (2*i) (2*L-2-2*i) (by omega)
  simp only [E]
  linear_combination t L^2*(1+t L^(2*L-2-2*i))*ha + hb + hc +
    t L^2*hd + t L^2*t L^i*(1+t L^(2*L-2-2*i))*trunc_two L

set_option maxHeartbeats 3000000 in
theorem column_series (L i : ℕ) (a b c : Bool) (hi : 1 ≤ i) (hL : i < L-1)
    (hperiod : L % 4 = 0) (K : ℕ) (hdyad : 2 ^ K = 2*L) :
    let κ := periodValue a b c
    let j := 2*L-1-i
    trSub L (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1)) =
      t L * U L^2 * (1 + C₂ L (κ i) + G L κ i + G L κ j) +
      t L^(i+1) * U L * (C₂ L (countPrefix κ i) + 1 + C₂ L (κ 0) + G L κ i) +
      t L^(L-i) * U L + (t L^(2*i+2) + t L^(2*L-2*i)) * U L^2 := by
  dsimp only
  let m := 2*L-1
  let κ := periodValue a b c
  let j := m-i
  have hj : L+1 ≤ j := by dsimp [j,m]; omega
  have hiM : i ≤ m := by dsimp [m]; omega
  have hjM : j ≤ m := by dsimp [j,m]; omega
  have hm (k : ℕ) (hk : k ≤ m) : κ (m-k) = κ k :=
    periodValue_reflect a b c L k hperiod hk
  have hPi : E L 1 ^ (2*L) = 1 := by
    have h := congrArg (trunc L) (P_dyadic K)
    rw [hdyad] at h
    simp only [map_pow, map_add, map_one] at h
    change (1+t L)^(2*L) = 1+t L^(2*L) at h
    rw [trunc_pow_zero _ _ (by omega), add_zero] at h
    simpa only [E, pow_one] using h
  have hscale : E L 1 ^ (m+3) = E L 1 ^ 2 := by
    rw [show m+3=2*L+2 by dsimp [m]; omega, pow_add, hPi, one_mul]
  have H := scaled_column L i a b c hi hL hperiod
  change E L 1 ^ (m+3) * trSub L (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1)) =
    (1 + C₂ L (κ i)) * (t L * E L 1 * E L i * E L j) +
    scaledPair L m i (m-i) + scaledPair L m i (L-1) + scaledPair L m i L +
    ∑ k ∈ Finset.range (m-1), C₂ L (κ (k+1)) * scaledPair L m i (k+1) at H
  rw [hscale, scaled_weighted_split L m i κ hi (by omega) (fun k _ hk => hm k hk.le),
    E_large L j (by omega), one_mul,
    show scaledPair L m i (m-i) = _ from reflected_pair L i hi hL,
    add_assoc _ (scaledPair L m i (L-1)) (scaledPair L m i L),
    show scaledPair L m i (L-1) + scaledPair L m i L = _ from central_pairs L i hi hL,
    weightedPrefix_closed L κ m i hi hiM hm,
    weightedPrefix_closed L κ m j (by omega) hjM hm,
    E_large L (j-1) (by omega), mul_one,
    trunc_pow_zero L j (by omega), trunc_pow_zero L (j-1) (by omega),
    zero_mul, add_zero, zero_mul, add_zero,
    show m-j+1=i+1 by dsimp [j]; omega,
    show countPrefix κ j = countPrefix κ i + κ i from countPrefix_mirror κ L i hi hL hm,
    map_add] at H
  have hA := geometric_step L κ i
  have hB := geometric_step L κ j
  rw [show κ j=κ i from hm i hiM] at hB
  have hM : G L κ m = C₂ L (κ 0) + t L * G L κ 0 := by
    rw [geometric_step L κ m, show κ m=κ 0 by simpa only [Nat.sub_zero] using hm 0 (Nat.zero_le m)]
    congr 2
    apply congrArg (trunc L)
    ext u
    simp only [coeff_seriesFrom]
    have hres : (m+1+u)%8 = u%8 := by dsimp [m]; omega
    dsimp only [κ, periodValue]
    rw [← period_mod a b c (m+1+u), hres, period_mod, Nat.zero_add]
  have hip : t L^i = t L * t L^(i-1) := by rw [← pow_succ', show i-1+1=i by omega]
  have hlo : E L 1^2 * trSub L (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1)) =
    t L * (1+C₂ L (κ i)+G L κ i+G L κ j) +
    t L^(i+1)*E L 1*(C₂ L (countPrefix κ i)+1+C₂ L (κ 0)+G L κ i) +
    E L 1*t L^(L-i) + t L^(2*i+2)+t L^(2*L-2*i) := by
    have hip₁ : t L^(i+1) = t L^2*t L^(i-1) := by
      rw [← pow_add, show 2+(i-1)=i+1 by omega]
    rw [H, hM, show m-i+1=j+1 from rfl, hip₁]
    simp only [E, pow_one, hip, mul_one]
    linear_combination (norm := (ring_nf; simp [trunc_two]))
      (-t L-t L^2*t L^(i-1))*hA - t L*hB
  have hunit : E L 1^2 * U L^2 = 1 := by rw [← mul_pow, trunc_pu, one_pow]
  change trSub L (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1)) =
    t L*U L^2*(1+C₂ L (κ i)+G L κ i+G L κ j) +
    t L^(i+1)*U L*(C₂ L (countPrefix κ i)+1+C₂ L (κ 0)+G L κ i) +
    t L^(L-i)*U L + (t L^(2*i+2)+t L^(2*L-2*i))*U L^2
  calc
    _ = U L^2 * (E L 1^2 * trSub L (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1))) := by
      rw [← mul_assoc, mul_comm (U L^2), hunit, one_mul]
    _ = _ := by
      rw [hlo]
      have huv : U L^2 * E L 1 = U L := by
        rw [pow_two, mul_assoc, mul_comm (U L) (E L 1), trunc_pu, mul_one]
      linear_combination
        (t L^(i+1)*(C₂ L (countPrefix κ i)+1+C₂ L (κ 0)+G L κ i) + t L^(L-i))*huv

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

def ind (p : Prop) [Decidable p] : F := if p then 1 else 0

def oddCubicSupport (u : ℕ) : F := ind (u % 8 = 3 ∨ u % 8 = 5)

private def aMask (a : Bool) (i : ℕ) : ℕ :=
  if a == decide (i % 4 = 1 ∨ i % 4 = 2) then 0xee else 0x44

private def bMask (a : Bool) (i : ℕ) : ℕ :=
  if a then [0x88, 0x44, 0x22, 0x11][i % 4]! else [0xdd, 0xee, 0x77, 0xbb][i % 4]!

def quadraticColumn (L : ℕ) (a : Bool) (i u : ℕ) : F :=
  (bit ((aMask a i).testBit (u % 8)) : F) +
  (if i < u then (bit ((bMask a i).testBit ((u - i - 1) % 8)) : F) else 0) +
  ind (L - u ≤ i) +
  (if u % 2 = 0 then ind (i < u/2) + ind (L-u/2 ≤ i) else 0)

def prefixSum (L : ℕ) (z : ℕ → F) (u : ℕ) : F :=
  ∑ e ∈ Finset.range (L - 2), z e * ind (e + 1 < u)

def total (L : ℕ) (z : ℕ → F) : F := ∑ e ∈ Finset.range (L - 2), z e

def midResidues (L : ℕ) (z : ℕ → F) : F :=
  ∑ e ∈ Finset.range (L - 2), z e * ind ((e + 1) % 4 = 1 ∨ (e + 1) % 4 = 2)

def pairedPrefix (L : ℕ) (z : ℕ → F) (u : ℕ) : F :=
  prefixSum L z u + prefixSum L z (L - u)

private theorem ind_complement (i k : ℕ) : ind (k ≤ i) = 1 + ind (i < k) := by
  by_cases h : i < k
  · simp [ind, h, Nat.not_le_of_lt h]; decide
  · simp [ind, h, Nat.le_of_not_gt h]

private theorem local_stencil (a : Bool) (i u : ℕ) :
    (bit ((aMask a i).testBit (u % 8)) : F) +
      (if i < u then (bit ((bMask a i).testBit ((u - i - 1) % 8)) : F) else 0) =
      if u % 4 = 2 then 1 else
      if u % 4 = 0 then ind (i < u) else
      ind (i % 4 = 1 ∨ i % 4 = 2) + if a then 0 else 1 + ind (i < u) := by
  have cert : ∀ (a cut : Bool) (i u : Fin 8),
      (bit ((aMask a i).testBit u) : F) +
        (if cut then (bit ((bMask a i).testBit ((u.val + 7 - i.val) % 8)) : F) else 0) =
        if u.val % 4 = 2 then 1 else
        if u.val % 4 = 0 then (bit cut : F) else
        ind (i.val % 4 = 1 ∨ i.val % 4 = 2) + if a then 0 else 1 + (bit cut : F) := by decide
  have hi : (i % 8) % 4 = i % 4 := by omega
  have hu : (u % 8) % 4 = u % 4 := by omega
  have ha : aMask a (i%8) = aMask a i := by simp [aMask, hi]
  have hb : bMask a (i%8) = bMask a i := by simp [bMask, hi]
  by_cases h : i < u
  · have hshift : (u-i-1)%8 = (u%8+7-i%8)%8 := by omega
    simpa [ha, hb, hi, hu, ind, bit, h, hshift] using
      cert a true ⟨i%8, Nat.mod_lt _ (by decide)⟩ ⟨u%8, Nat.mod_lt _ (by decide)⟩
  · simpa [ha, hb, hi, hu, ind, bit, h] using
      cert a false ⟨i%8, Nat.mod_lt _ (by decide)⟩ ⟨u%8, Nat.mod_lt _ (by decide)⟩

theorem quadraticColumn_prefix (L : ℕ) (a : Bool) (z : ℕ → F) (u : ℕ) :
    ∑ e ∈ Finset.range (L - 2), z e * quadraticColumn L a (e + 1) u =
      if u % 4 = 2 then prefixSum L z (L-u) + total L z + pairedPrefix L z (u/2) else
      if u % 4 = 0 then pairedPrefix L z u + pairedPrefix L z (u/2) else
      if a then midResidues L z + total L z + prefixSum L z (L-u) else
        midResidues L z + pairedPrefix L z u := by
  have second (x : F) : (2 : ℤ) • x = 0 := by rw [two_zsmul, add_self_binary]
  have third (x : F) : (3 : ℤ) • x = x := by
    rw [show (3 : ℤ) = 2+1 by decide, add_zsmul, second, one_zsmul, zero_add]
  simp only [quadraticColumn, local_stencil, ind_complement]
  by_cases h₂ : u % 4 = 2
  · simp [h₂, show u%2=0 by omega, mul_add, Finset.sum_add_distrib, prefixSum, total, pairedPrefix]
    abel_nf
    simp only [third]
    simp_rw [Nat.add_comm 1]
    abel
  by_cases h₀ : u % 4 = 0
  · simp [h₀, show u%2=0 by omega, mul_add, Finset.sum_add_distrib, prefixSum, pairedPrefix]
    abel_nf
    simp only [second, zero_add]
    simp_rw [Nat.add_comm 1]
    abel
  have hodd : u % 2 ≠ 0 := by omega
  cases a
  · simp [h₂, h₀, hodd, mul_add, Finset.sum_add_distrib, prefixSum, pairedPrefix, midResidues]
    abel_nf
    simp only [second, zero_add]
    simp_rw [Nat.add_comm 1]
    abel
  · simp [h₂, h₀, hodd, mul_add, Finset.sum_add_distrib, prefixSum, total, midResidues]
    abel

private def monomialSupport (d u : ℕ) : F :=
  if d = 1 then ind (u % 2 = 1) else
  if d = 2 then ind (u % 4 = 2) else oddCubicSupport u

theorem subst_power_coeff (d u : ℕ) (hd₀ : 1 ≤ d) (hd₁ : d ≤ 3) :
    PowerSeries.coeff u (subst (X ^ d)) = monomialSupport d u := by
  rw [map_pow, subst_X, mul_pow, PowerSeries.coeff_X_pow_mul']
  by_cases h : d ≤ u
  · rw [ite_eq_left h, ← pow_mul, show 2*d = (2*d-1)+1 by omega, V_coeff,
      choose_cast_period (k := 3) (by change 2*d-1<8; omega)]
    have he : (2*d-1+(u-d)) % 8 = (d+u%8+7) % 8 := by omega
    change (((_ % 8).choose _) : F) = _
    rw [he]
    have cert : ∀ (d : Fin 4) (u : Fin 8), 1 ≤ d.val →
        (((d.val+u.val+7)%8).choose (2*d.val-1) : F) = monomialSupport d u := by decide
    have hu₂ : (u%8)%2 = u%2 := by omega
    have hu₄ : (u%8)%4 = u%4 := by omega
    simpa [monomialSupport, oddCubicSupport, hu₂, hu₄] using
      cert ⟨d, by omega⟩ ⟨u%8, Nat.mod_lt _ (by decide)⟩ hd₀
  · rw [ite_eq_right h]
    have cert : ∀ (d u : Fin 4), u.val < d.val → monomialSupport d u = 0 := by decide
    exact (cert ⟨d, by omega⟩ ⟨u, by omega⟩ (show u < d by omega)).symm

/-- The four prefix identities from the transformed column table and a cubic
difference quotient. The flip coefficients are indexed by the zero-based left edge. -/
theorem quadratic_prefix_of_columns (L : ℕ) (a : Bool) (z w : ℕ → Bool)
    (p q γ : F)
    (hcol : ∀ e < L-2, ∀ u, 0 < u → u < L →
      PowerSeries.coeff u (subst (flipColumn (L-1) (labelMismatch (L-1) a true false) e)) =
        quadraticColumn L a (e+1) u)
    (hpoly : (flipCorrection (L-1) (labelMismatch (L-1) a true false) z w : F[X]) =
      C p * X + C q * X^2 + C γ * X^3)
    (u : ℕ) (hu₀ : 0 < u) (hu₁ : u < L) :
    let v : ℕ → F := fun e => (bit (z e) : F) + (bit (w e) : F)
    (u % 4 = 2 → prefixSum L v (L-u) + total L v + pairedPrefix L v (u/2) = q) ∧
    (u % 4 = 0 → pairedPrefix L v u + pairedPrefix L v (u/2) = 0) ∧
    (u % 2 = 1 → a = true →
      midResidues L v + total L v + prefixSum L v (L-u) = p + γ * oddCubicSupport u) ∧
    (u % 2 = 1 → a = false →
      midResidues L v + pairedPrefix L v u = p + γ * oddCubicSupport u) := by
  dsimp only
  let v : ℕ → F := fun e => (bit (z e) : F) + (bit (w e) : F)
  let read : F[X] →+ F := (PowerSeries.coeff (R := F) u).toAddMonoidHom.comp subst.toAddMonoidHom
  have hcMul (c : F) (A : F[X]) : read (C c * A) = c * read A := by
    change PowerSeries.coeff u (subst (C c * A)) = _
    rw [map_mul, subst_C, PowerSeries.coeff_C_mul]
    rfl
  have h := congrArg read hpoly
  simp only [flipCorrection, map_sum, map_add read, hcMul] at h
  change (∑ e ∈ Finset.range (L-1-1), v e *
    PowerSeries.coeff u (subst (flipColumn (L-1) (labelMismatch (L-1) a true false) e))) =
    p * PowerSeries.coeff u (subst X) + q * PowerSeries.coeff u (subst (X^2)) +
      γ * PowerSeries.coeff u (subst (X^3)) at h
  rw [show L-1-1 = L-2 by omega, Finset.sum_congr rfl (fun e he => by
    rw [hcol e (Finset.mem_range.mp he) u hu₀ hu₁]), quadraticColumn_prefix] at h
  have h₁ : PowerSeries.coeff u (subst X) = monomialSupport 1 u := by
    simpa only [pow_one] using subst_power_coeff 1 u (by decide) (by decide)
  rw [h₁, subst_power_coeff 2 u (by decide) (by decide),
    subst_power_coeff 3 u (by decide) (by decide)] at h
  have hc (he : u%2=0) : oddCubicSupport u = 0 := by
    simp [oddCubicSupport, ind, show ¬ (u%8=3 ∨ u%8=5) by omega]
  refine ⟨fun h₂ => ?_, fun h₀ => ?_, fun ho ha => ?_, fun ho ha => ?_⟩
  · have he : u%2=0 := by omega
    simpa [monomialSupport, ind, h₂, he, hc he] using h
  · have he : u%2=0 := by omega
    simpa [monomialSupport, ind, show u%4≠2 by omega, h₀, he, hc he] using h
  · simpa [monomialSupport, ind, ho, show u%4≠2 by omega, show u%4≠0 by omega, ha] using h
  · simpa [monomialSupport, ind, ho, show u%4≠2 by omega, show u%4≠0 by omega, ha] using h

/-- Formula (A) identifies the degree-at-most-three quotient and keeps the
division by four over the integers. -/
theorem flipCorrection_eq_cubic (h : ℕ) (k z w : ℕ → Bool)
    (hz : z (h-1) = false) (hw : w (h-1) = false)
    (hd : (signed (fiberWord h k z) 0 (2*h+1)).natDegree ≤ 3)
    (href : (signed (fiberWord h k w) 0 (2*h+1)).natDegree ≤ 2) :
    let Dz := signed (fiberWord h k z) 0 (2*h+1)
    let Dw := signed (fiberWord h k w) 0 (2*h+1)
    let Q (d : ℕ) : F := (((Dz.coeff d - Dw.coeff d) / 4 : ℤ) : F)
    (4 : ℤ) ∣ Dz.coeff 3 ∧
    (flipCorrection h k z w : F[X]) =
      C (Q 1) * X + C (Q 2) * X^2 + C ((Dz.coeff 3 / 4 : ℤ) : F) * X^3 := by
  dsimp only
  let Dz := signed (fiberWord h k z) 0 (2*h+1)
  let Dw := signed (fiberWord h k w) 0 (2*h+1)
  change Dz.natDegree ≤ 3 at hd
  change Dw.natDegree ≤ 2 at href
  have hw₃ : Dw.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hA (d : ℕ) : (4 : ℤ) ∣ Dz.coeff d - Dw.coeff d ∧
      (((Dz.coeff d - Dw.coeff d)/4 : ℤ) : F) = (flipCorrection h k z w : F[X]).coeff d := by
    simpa only [coeff_sub] using normalized_flip_formula_A h k z w hz hw d
  have hx : (4 : ℤ) ∣ Dz.coeff 3 - Dw.coeff 3 := (hA 3).1
  refine ⟨by simpa only [hw₃, sub_zero] using hx, ?_⟩
  ext d
  rw [← (hA d).2]
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ 3<d by omega) with rfl|rfl|rfl|rfl|hh
  · simp [Dz, Dw]
  · simp [Dz, Dw]
  · simp [Dz, Dw]
  · simp [hw₃, Dz]
  · have h₁ : Dz.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h₂ : Dw.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h₁, h₂, show d ≠ 2 by omega, show d ≠ 3 by omega,
      show 1 ≠ d by omega]

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable def columnA (L i : ℕ) (a b c : Bool) : Series :=
  let κ := periodValue a b c
  T * V^2 * (1 + PowerSeries.C (κ i) + seriesFrom κ i + seriesFrom κ (2*L-1-i))

noncomputable def columnB (i : ℕ) (a b c : Bool) : Series :=
  let κ := periodValue a b c
  V * (PowerSeries.C (countPrefix κ i) + 1 + PowerSeries.C (κ 0) + seriesFrom κ i)

theorem coeff_V_one (u : ℕ) : PowerSeries.coeff u V = 1 := by
  simpa using V_coeff 0 u

theorem coeff_V_two (u : ℕ) : PowerSeries.coeff u (V^2) = ind (u%2=0) := by
  rw [V_coeff 1 u, Nat.choose_one_right]
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  by_cases h : u%2=0
  · rw [show ind (u%2=0) = 1 by simp [ind, h]]
    change (1+u)%2=1
    omega
  · rw [show ind (u%2=0) = 0 by simp [ind, h]]
    change (1+u)%2=0
    omega

/-- Coefficient form of the symbolic column equation. The two local periodic
series retain the dependence on the label and the four cutoffs are explicit. -/
theorem column_coeff_series (L i u : ℕ) (a b c : Bool) (hi : 1 ≤ i) (hiL : i < L-1)
    (hu : u < L) (hperiod : L%4=0) (K : ℕ) (hdyad : 2^K=2*L) :
    PowerSeries.coeff u (subst (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1))) =
      PowerSeries.coeff u (columnA L i a b c) +
      (if i < u then PowerSeries.coeff (u-i-1) (columnB i a b c) else 0) +
      ind (L-u ≤ i) +
      (if u%2=0 then ind (i<u/2) + ind (L-u/2 ≤ i) else 0) := by
  have h := column_series L i a b c hi hiL hperiod K hdyad
  let P₀ := columnA L i a b c + T^(i+1) * columnB i a b c +
      T^(L-i)*V + (T^(2*i+2)+T^(2*L-2*i))*V^2
  have htr : trunc L (subst (flipColumn (L-1) (labelMismatch (L-1) a b c) (i-1))) = trunc L P₀ := by
    dsimp only [P₀, columnA, columnB]
    simp only [map_mul, map_add, map_pow, map_one]
    dsimp only [trSub, C₂, RingHom.comp_apply, t, U, G] at h
    simpa only [← mul_assoc] using h
  rw [trunc_eq_coeff htr u hu]
  dsimp only [P₀]
  simp only [add_mul, map_add, PowerSeries.coeff_X_pow_mul', coeff_V_one, coeff_V_two]
  simp only [show i+1 ≤ u ↔ i<u by omega, show u-(i+1)=u-i-1 by omega]
  have h₀ : (if L-i ≤ u then (1 : F) else 0) = ind (L-u ≤ i) := by
    simp only [ind, show L-i ≤ u ↔ L-u ≤ i by omega]
  rw [h₀]
  by_cases h₂ : u%2=0
  · have ha : (u-(2*i+2)) % 2 = 0 ↔ 2*i+2 ≤ u ∨ u%2=0 := by omega
    have hb : (u-(2*L-2*i)) % 2 = 0 := by omega
    simp only [h₂, hb, ha, or_true, ite_true, ind,
      show 2*i+2 ≤ u ↔ i<u/2 by omega, show 2*L-2*i ≤ u ↔ L-u/2 ≤ i by omega, add_assoc]
  · by_cases ha : 2*i+2 ≤ u <;> by_cases hb : 2*L-2*i ≤ u <;>
      simp [h₂, ha, hb, ind, show (u-(2*i+2))%2=0 ↔ ¬ 2*i+2 ≤ u by omega,
        show (u-(2*L-2*i))%2=0 ↔ ¬ 2*L-2*i ≤ u by omega]

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

def columnFormula (L : ℕ) (a : Bool) : Prop :=
  ∀ e < L-2, ∀ u, 0 < u → u < L →
    PowerSeries.coeff u (subst (flipColumn (L-1) (labelMismatch (L-1) a true false) e)) =
      quadraticColumn L a (e+1) u

/-- For actual normalized signed words of the same quadratic label, a proved
column formula gives all four equations with the signed recurrence's quotients. -/
theorem quadratic_prefix_of_reference (s reference : ℕ → ℤ) (K : ℕ) (hK : 6 ≤ K)
    (a : Bool) (hs : EdgeSigns s K) (hr : EdgeSigns reference K)
    (hsL : ModFourLabel s K a true false) (hrL : ModFourLabel reference K a true false)
    (hsC : s (halfSize K - 2) = 1) (hrC : reference (halfSize K - 2) = 1)
    (hsD : (matchingPolynomial s K).natDegree ≤ 3)
    (hrD : (matchingPolynomial reference K).natDegree ≤ 2)
    (hcol : columnFormula (halfSize K) a) (u : ℕ) (hu₀ : 0 < u) (hu₁ : u < halfSize K) :
    let L := halfSize K
    let v : ℕ → F := fun e => (bit (negativeBit s e) : F) + (bit (negativeBit reference e) : F)
    let D := matchingPolynomial s K
    let R := matchingPolynomial reference K
    let p : F := (((D.coeff 1 - R.coeff 1) / 4 : ℤ) : F)
    let q : F := (((D.coeff 2 - R.coeff 2) / 4 : ℤ) : F)
    let γ : F := ((D.coeff 3 / 4 : ℤ) : F)
    (4 : ℤ) ∣ D.coeff 3 ∧
    (u % 4 = 2 → prefixSum L v (L-u) + total L v + pairedPrefix L v (u/2) = q) ∧
    (u % 4 = 0 → pairedPrefix L v u + pairedPrefix L v (u/2) = 0) ∧
    (u % 2 = 1 → a = true →
      midResidues L v + total L v + prefixSum L v (L-u) = p + γ * oddCubicSupport u) ∧
    (u % 2 = 1 → a = false →
      midResidues L v + pairedPrefix L v u = p + γ * oddCubicSupport u) := by
  dsimp only
  have h₁ := matchingPolynomial_eq_fiber s K a true false (by omega) hs hsL
  have h₂ := matchingPolynomial_eq_fiber reference K a true false (by omega) hr hrL
  rw [h₁] at hsD
  rw [h₂] at hrD
  rw [h₁, h₂]
  obtain ⟨hdiv, hpoly⟩ := flipCorrection_eq_cubic (halfSize K-1) _
    (negativeBit s) (negativeBit reference) (normalized_negativeBit hsC)
    (normalized_negativeBit hrC) hsD hrD
  exact ⟨hdiv, quadratic_prefix_of_columns (halfSize K) a _ _ _ _ _ hcol hpoly u hu₀ hu₁⟩

end BlattnerAffine.Cubic

end
