/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/SeidelParameters
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The arithmetic of uniformly excluded Seidel bands gives explicit quantitative gaps. -/
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.Spherical
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.KLLGap.SeidelProduct
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

namespace KLLChordalGap

open Finset

def seidelL (d : ℕ) : ℕ := Nat.clog 2 d

def seidelN (d : ℕ) : ℕ := if d < 64 then 2*d+1 else (seidelL d+2)*d+1

/-- Ceiling of the square root at positive integers. -/
def seidelRootCeil (n : ℕ) : ℕ := (n-1).sqrt+1

noncomputable def seidelWidth (d : ℕ) (evenSquare : Bool) : ℝ :=
  let n := seidelN d
  let D := (d : ℝ) + 2
  if d < 64 then 1 / (100 * n * D * ((n : ℝ)^2 + D))
  else if evenSquare then 1 / (100 * Real.sqrt D * seidelRootCeil n)
  else 1 / (100 * D * seidelRootCeil n)

noncomputable def seidelGap (d : ℕ) (evenSquare : Bool) : ℝ :=
  kllC d * (seidelWidth d evenSquare)^2 *
  if d < 64 then ((d : ℝ)-3)/(2*((d : ℝ)+2)) - 2*d*kllS d*seidelWidth d evenSquare
  else 1/(5*((seidelL d : ℝ)+2))

private theorem seidelRootCeil_pos (n : ℕ) : 0 < seidelRootCeil n := by
  unfold seidelRootCeil
  omega

theorem seidelRootCeil_sq_ge (n : ℕ) : n ≤ (seidelRootCeil n)^2 := by
  unfold seidelRootCeil
  have h := Nat.lt_succ_sqrt (n-1)
  rw [← pow_two, Nat.succ_eq_add_one] at h
  omega

private theorem seidelRootCeil_sq_le {n : ℕ} (hn : 0 < n) :
    (seidelRootCeil n)^2 ≤ 4*n := by
  unfold seidelRootCeil
  have h := Nat.sqrt_le' (n-1)
  have hh : (((n-1).sqrt : ℕ) : ℤ)^2 ≤ ((n-1 : ℕ) : ℤ) := by exact_mod_cast h
  have hh' : (((n-1).sqrt : ℕ) : ℤ)^2 ≤ (n : ℤ)-1 := by
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hh
  have hcalc : ((((n-1).sqrt : ℕ) : ℤ) + 1)^2 ≤ 4*(n : ℤ) := by
    nlinarith [sq_nonneg ((((n-1).sqrt : ℕ) : ℤ)-1)]
  exact_mod_cast hcalc

theorem seidelN_ge (d : ℕ) : 2*d+1 ≤ seidelN d := by
  unfold seidelN
  split <;> [rfl; skip]
  have h : 2*d ≤ (seidelL d+2)*d := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem seidelL_ge_six {d : ℕ} (hd : 64 ≤ d) : 6 ≤ seidelL d := by
  unfold seidelL
  rw [← Nat.clog_pow 2 6 (by decide : 1 < 2)]
  exact Nat.clog_monotone 2 (by simpa using hd)

theorem seidel_large_log_bounds {d : ℕ} (hd : 64 ≤ d) :
    4*(seidelL d+2) ≤ d+1 ∧ (seidelL d+2)^2 ≤ 2*d := by
  let L := seidelL d
  have hl6 : 6 ≤ L := seidelL_ge_six hd
  by_cases h6 : L = 6
  · change 4*(L+2) ≤ d+1 ∧ (L+2)^2 ≤ 2*d
    rw [h6]
    norm_num
    omega
  have hL : 7 ≤ L := by omega
  have h0 (k : ℕ) (hk : 7 ≤ k) : 4*(k+2) ≤ 2^(k-1)+2 ∧ (k+2)^2 ≤ 2^k+2 := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      obtain ⟨ih1,ih2⟩ := ih
      have hk1 : k + 1 - 1 = k := by omega
      have hk2 : k - 1 + 1 = k := by omega
      have hpow : 2^k = 2^(k-1)*2 := by
        nth_rw 1 [← hk2]
        rw [pow_succ]
      constructor
      · rw [hk1, hpow]
        omega
      · rw [pow_succ]
        have hh : (k+3)^2 ≤ 2*(k+2)^2-2 := by
          have hk' : (7:ℤ) ≤ k := by exact_mod_cast hk
          have hh' : ((k:ℤ)+3)^2 ≤ 2*((k:ℤ)+2)^2-2 := by
            nlinarith [sq_nonneg ((k:ℤ)-7)]
          have ha : 2 ≤ 2*(k+2)^2 := by
            have : 0 < (k+2)^2 := by positivity
            omega
          exact_mod_cast hh'
        change (k+3)^2 ≤ 2^k*2+2
        omega
  have hld : 2^(L-1) < d := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
    change L-1 < L
    omega
  have hpow : 2^L = 2^(L-1)*2 := by
    have h : L-1+1 = L := by omega
    nth_rw 1 [← h]
    rw [pow_succ]
  have hh := h0 L hL
  rw [hpow] at hh
  change 4*(L+2) ≤ d+1 ∧ (L+2)^2 ≤ 2*d
  exact ⟨by omega, by omega⟩

theorem seidel_large_dimension_bounds {d : ℕ} (hd : 64 ≤ d) :
    seidelN d ≤ d^2 ∧ seidelN d ≤ 2*(seidelL d+2)*d ∧
      seidelL d+2 ≤ seidelRootCeil (seidelN d) := by
  let L := seidelL d
  let n := seidelN d
  have hn : n = (L+2)*d+1 := by simp [n, L, seidelN, not_lt.mpr hd]
  have hLd : L+2 ≤ d-1 := by
    have hh := (seidel_large_log_bounds hd).1
    change 4*(L+2) ≤ d+1 at hh
    omega
  have hm : (L+2)*d ≤ (d-1)*d := Nat.mul_le_mul_right _ hLd
  have hds : (d-1)*d+1 ≤ d^2 := by
    have he : (d-1)*d + d = d^2 := by
      calc
        _ = (d-1)*d + 1*d := by rw [one_mul]
        _ = (d-1+1)*d := (Nat.add_mul ..).symm
        _ = _ := by rw [Nat.sub_add_cancel (by omega), pow_two]
    omega
  have hp : 1 ≤ (L+2)*d := by
    have : 0 < (L+2)*d := by positivity
    omega
  have ha : (L+2)^2 ≤ (seidelRootCeil n)^2 := by
    calc
      _ = (L+2)*(L+2) := pow_two _
      _ ≤ (L+2)*d := Nat.mul_le_mul_left _ (by omega)
      _ ≤ n := by omega
      _ ≤ _ := seidelRootCeil_sq_ge n
  change n ≤ d^2 ∧ n ≤ 2*(L+2)*d ∧ L+2 ≤ seidelRootCeil n
  refine ⟨by omega, ?_, ?_⟩
  · rw [hn, mul_assoc]
    omega
  · exact (pow_le_pow_iff_left₀ (show 0 ≤ L+2 by omega) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp ha

theorem seidelWidth_pos (d : ℕ) (evenSquare : Bool) : 0 < seidelWidth d evenSquare := by
  have hn : 0 < seidelN d := lt_of_lt_of_le (by omega : 0 < 2*d+1) (seidelN_ge d)
  have ha := seidelRootCeil_pos (seidelN d)
  unfold seidelWidth
  split
  · positivity
  · cases evenSquare <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> positivity

private theorem sqrt_dimension_bounds {d : ℕ} (hd : 4 ≤ d) :
    2 ≤ Real.sqrt ((d : ℝ)+2) ∧ Real.sqrt ((d : ℝ)+2) ≤ (d : ℝ) := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hq2 : (Real.sqrt ((d : ℝ)+2))^2 = (d : ℝ)+2 := Real.sq_sqrt (by positivity)
  have hq := Real.sqrt_nonneg ((d : ℝ)+2)
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ (d : ℝ)-4 by linarith) (show 0 ≤ (d : ℝ)+3 by positivity)]

theorem seidelWidth_le_inv_sqrt {d : ℕ} (hd : 4 ≤ d) (evenSquare : Bool) :
    seidelWidth d evenSquare ≤ kllS d := by
  let q := Real.sqrt ((d : ℝ)+2)
  let n := seidelN d
  let a := seidelRootCeil n
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from (by omega : 1 ≤ 2*d+1).trans (seidelN_ge d))
  have ha : (1:ℝ) ≤ a := by exact_mod_cast seidelRootCeil_pos n
  have hq : 2 ≤ q := (sqrt_dimension_bounds hd).1
  have hq2 : q^2 = (d : ℝ)+2 := Real.sq_sqrt (by positivity)
  have hmulN : q ≤ 100*(n : ℝ)*q^2*((n : ℝ)^2+q^2) := by
    have hh : (1 : ℝ) ≤ 100*(n : ℝ)*q*((n : ℝ)^2+q^2) := by
      have : (1 : ℝ) ≤ (n : ℝ)^2+q^2 := by nlinarith
      calc
        1 ≤ 100 * (1:ℝ)*1*1 := by norm_num
        _ ≤ _ := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ q by linarith)]
  have hmulQ : q ≤ 100*q*(a : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ q by linarith)]
  have hmulD : q ≤ 100*q^2*(a : ℝ) := by
    have hh : q ≤ q^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg q)]
  suffices seidelWidth d evenSquare ≤ q⁻¹ by exact this
  rw [← one_div]
  unfold seidelWidth
  change (if d < 64 then 1/(100*(n:ℝ)*((d:ℝ)+2)*((n:ℝ)^2+((d:ℝ)+2)))
    else if evenSquare then 1/(100*q*(a:ℝ)) else 1/(100*((d:ℝ)+2)*(a:ℝ))) ≤ 1/q
  rw [← hq2]
  split
  · exact one_div_le_one_div_of_le (by linarith) hmulN
  · cases evenSquare
    · exact one_div_le_one_div_of_le (by linarith) hmulD
    · exact one_div_le_one_div_of_le (by linarith) hmulQ

theorem seidelWidth_lt_one_sub {d : ℕ} (hd : 4 ≤ d) (evenSquare : Bool) :
    seidelWidth d evenSquare < 1 - kllS d := by
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hq2 := Real.sq_sqrt (show 0 ≤ (d : ℝ)+2 by positivity)
  have hq : 2 < Real.sqrt ((d : ℝ)+2) := by
    nlinarith [Real.sqrt_nonneg ((d : ℝ)+2)]
  have hs : kllS d < 1/2 := by
    unfold kllS
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hq
  linarith [seidelWidth_le_inv_sqrt hd evenSquare]

private theorem factor_le_of_near {x q : ℝ} (hq : 0 < q) (h : |x+q| < q) :
    |x^2-q^2| ≤ (3*q)*|x+q| := by
  have hh : |x-q| ≤ 3*q := by
    rw [abs_lt] at h
    rw [abs_le]
    constructor <;> linarith
  rw [show x^2-q^2 = (x-q)*(x+q) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

set_option maxHeartbeats 800000 in
/-- The two spectral factor obstructions for the exact Seidel band widths. -/
theorem seidel_spectrum_contradiction {d : ℕ} (hd : 4 ≤ d) (evenSquare : Bool)
    (ell : Fin (seidelN d) → ℝ) (near : Finset (Fin (seidelN d)))
    (hsize : near.card = seidelN d-d)
    (hell : ∀ i, |ell i| ≤ (seidelN d : ℝ)-1)
    (henergy : (∑ i ∈ near, (ell i + Real.sqrt ((d : ℝ)+2))^2) ≤
      ((d : ℝ)+2)*(seidelN d : ℝ)*((seidelN d : ℝ)-1)*(seidelWidth d evenSquare)^2)
    (hnonsq : evenSquare = false →
      (univ.filter fun i => ell i = -Real.sqrt ((d : ℝ)+2)).card =
        (univ.filter fun i => ell i = Real.sqrt ((d : ℝ)+2)).card ∧
      1 ≤ ∏ i ∈ univ.filter (fun i => ell i ^ 2 - (Real.sqrt ((d : ℝ)+2))^2 ≠ 0),
        |ell i ^ 2 - (Real.sqrt ((d : ℝ)+2))^2|)
    (heven : evenSquare = true →
      (univ.filter fun i => ell i = -Real.sqrt ((d : ℝ)+2)).card ≤ 1 ∧
      1 ≤ ∏ i ∈ univ.filter (fun i => ell i + Real.sqrt ((d : ℝ)+2) ≠ 0),
        |ell i + Real.sqrt ((d : ℝ)+2)|) :
    False := by
  classical
  let n := seidelN d
  let L := seidelL d
  let a := seidelRootCeil n
  let D := (d : ℝ)+2
  let q := Real.sqrt D
  let eta := seidelWidth d evenSquare
  have hn := seidelN_ge d
  change 2*d+1 ≤ n at hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnd2 : D ≤ (n:ℝ) := by
    dsimp [D]
    exact_mod_cast (by omega : d+2 ≤ n)
  have hq : 0 < q := by dsimp [q,D]; positivity
  have hq2 : q^2 = D := Real.sq_sqrt (by dsimp [D]; positivity)
  have hq1 : 1 ≤ q := le_trans (by norm_num : (1:ℝ) ≤ 2) (sqrt_dimension_bounds hd).1
  have hn0 : 0 < (n:ℝ) := by linarith
  have ha : 0 < (a:ℝ) := by exact_mod_cast seidelRootCeil_pos n
  have heta : 0 < eta := seidelWidth_pos _ _
  have hD : 1 ≤ D := by dsimp [D]; linarith [show 0 ≤ (d:ℝ) by positivity]
  have hD0 : 0 < D := by linarith
  have hqD : q ≤ D := by nlinarith [sq_nonneg (q-1)]
  have hsqN : (n:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast seidelRootCeil_sq_ge n
  have henergy' (i : Fin n) (hi : i ∈ near) : |ell i+q| ≤ q*n*eta := by
    have hsingle : (ell i+q)^2 ≤ ∑ j ∈ near, (ell j+q)^2 :=
      single_le_sum (fun j _ => sq_nonneg (ell j+q)) hi
    have hcap : D*(n:ℝ)*((n:ℝ)-1)*eta^2 ≤ (q*n*eta)^2 := by
      rw [mul_pow, mul_pow, hq2]
      have hm : (n:ℝ)*((n:ℝ)-1) ≤ (n:ℝ)^2 := by nlinarith
      calc
        _ = D*((n:ℝ)*((n:ℝ)-1))*eta^2 := by ring
        _ ≤ D*(n:ℝ)^2*eta^2 := by gcongr

    have hpair := (hsingle.trans henergy).trans hcap
    rw [← sq_abs (ell i+q)] at hpair
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp hpair
  have hquad_global (i : Fin n) : |ell i ^ 2 - q^2| ≤ (n:ℝ)^2+D := by
    have hsq : (ell i)^2 ≤ ((n:ℝ)-1)^2 := by
      rw [← sq_abs (ell i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hell i) _
    rw [abs_le, hq2]
    constructor <;> nlinarith
  have hlin_global (i : Fin n) : |ell i+q| ≤ (n:ℝ)-1+q := by
    calc
      _ ≤ |ell i| + |q| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos hq]; exact add_le_add_left (hell i) _
  by_cases hd64 : d < 64
  · have hw : eta = 1 / (100 * (n:ℝ) * D * ((n:ℝ)^2+D)) := by
      simp [eta, seidelWidth, n, D, hd64]
    let R := (n:ℝ)^2+D
    have hR : 1 ≤ R := by dsimp [R]; nlinarith
    have hR0 : 0 < R := by linarith
    have hneta : (n:ℝ)*eta = 1/(100*D*R) := by
      rw [hw]
      change (n:ℝ)*(1/(100*(n:ℝ)*D*R)) = _
      field_simp
    have hnear (i : Fin n) (hi : i ∈ near) : |ell i+q| < q := by
      have h1 : (n:ℝ)*eta < 1 := by
        rw [hneta, div_lt_iff₀ (by positivity)]
        have := mul_le_mul hD hR (by norm_num) hD0.le
        nlinarith
      exact (henergy' i hi).trans_lt (by nlinarith [mul_lt_mul_of_pos_left h1 hq])
    have hclose (i : Fin n) (hi : i ∈ near) : |ell i^2-q^2| < R⁻¹ := by
      calc
        _ ≤ (3*q)*|ell i+q| := factor_le_of_near hq (hnear i hi)
        _ ≤ (3*q)*(q*n*eta) := by gcongr; exact henergy' i hi
        _ = 3/(100*R) := by
          rw [show (3*q)*(q*n*eta)=3*q^2*((n:ℝ)*eta) by ring, hq2, hneta]
          field_simp
        _ < R⁻¹ := by rw [← one_div]; apply (div_lt_div_iff₀ (by positivity) hR0).2; linarith
    have hlin (i : Fin n) : |ell i+q| ≤ R :=
      (hlin_global i).trans (by dsimp [R]; nlinarith)
    have hlin' (i : Fin n) (hi : i ∈ near) : |ell i+q| < R⁻¹ := by
      calc
        _ ≤ q*n*eta := henergy' i hi
        _ = q/(100*D*R) := by rw [mul_assoc, hneta]; ring
        _ < R⁻¹ := by
          rw [← one_div]
          apply (div_lt_div_iff₀ (by positivity) hR0).2
          nlinarith [mul_pos hD0 hR0, mul_le_mul_of_nonneg_right hqD hR0.le]
    cases evenSquare
    · obtain ⟨hmul,hprod⟩ := hnonsq rfl
      exact nonsquare_product_contradiction_pointwise ell near hR hsize hn hmul
        (fun i hi he => by
          have h := hnear i hi
          rw [he, abs_of_pos (by positivity : 0 < q+q)] at h
          linarith)
        hquad_global hprod hclose
    · obtain ⟨hmul,hprod⟩ := heven rfl
      exact even_product_contradiction_pointwise ell near hR hsize hn (by omega)
        hmul hlin hprod hlin'
  · have hd64' : 64 ≤ d := Nat.le_of_not_gt hd64
    have hnlarge : n = (L+2)*d+1 := by simp [n, L, seidelN, hd64]
    have hnD : (n:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast (seidel_large_dimension_bounds hd64').1
    have hqle : q ≤ (d : ℝ) := (sqrt_dimension_bounds hd).2
    have hL : L+3 ≤ d := by
      have hh := (seidel_large_log_bounds hd64').1
      change 4*(L+2) ≤ d+1 at hh
      omega
    have hlwr : 1 ≤ L := by
      have := seidelL_ge_six hd64'
      change 6 ≤ L at this
      omega
    have hNd : L*d ≤ n-2*d := by
      have he : (L+2)*d = L*d+2*d := by ring
      omega
    have hNd' : L*d ≤ n-d-1 := by omega
    have hhN : (n:ℝ) ≤ 2*((n-2*d : ℕ):ℝ) := by
      have he : (L+2)*d = L*d+2*d := by ring
      have hL6 := seidelL_ge_six hd64'
      change 6 ≤ L at hL6
      have hh : 6*d ≤ L*d := Nat.mul_le_mul_right _ hL6
      exact_mod_cast (show n ≤ 2*(n-2*d) by omega)
    have hhN' : (n:ℝ) ≤ 2*((n-d-1 : ℕ):ℝ) := by
      have hN : n-2*d ≤ n-d-1 := by omega
      exact hhN.trans (by gcongr)
    have hpw : (d:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) d
    have hquad (i : Fin n) : |ell i^2-q^2| ≤ (16:ℝ)^L := by
      have hsq : (ell i)^2 ≤ ((n:ℝ)-1)^2 := by
        rw [← sq_abs (ell i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hell i) _
      calc
        _ ≤ (n:ℝ)^2 := by
          rw [abs_le, hq2]
          constructor <;> nlinarith
        _ ≤ (d:ℝ)^4 := by nlinarith [pow_le_pow_left₀ (show 0 ≤ (n:ℝ) by positivity) hnD 2]
        _ ≤ ((2:ℝ)^L)^4 := by gcongr
        _ = (16:ℝ)^L := by rw [← pow_mul, mul_comm L, pow_mul]; norm_num
    have hlin (i : Fin n) : |ell i+q| ≤ (4:ℝ)^L := by
      have hnq : (n:ℝ)-1+q ≤ (d:ℝ)^2 := by
        have hm := Nat.mul_le_mul_right d hL
        have hm' : ((L:ℝ)+3)*(d:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast (by simpa [pow_two] using hm)
        rw [show (n:ℝ) = ((L:ℝ)+2)*(d:ℝ)+1 by exact_mod_cast hnlarge]
        linarith
      calc
        _ ≤ (n:ℝ)-1+q := hlin_global i
        _ ≤ (d:ℝ)^2 := hnq
        _ ≤ ((2:ℝ)^L)^2 := by gcongr
        _ = (4:ℝ)^L := by rw [← pow_mul, mul_comm L, pow_mul]; norm_num
    have hsmall {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : (n:ℝ) ≤ 2*(k:ℝ))
        (hw : eta = 1/(100*r*(a:ℝ))) :
        r^2*(n:ℝ)*((n:ℝ)-1)*eta^2 ≤ 2*(k:ℝ)/10000 := by
      rw [hw]
      calc
        _ = ((n:ℝ)*((n:ℝ)-1))/(10000*(a:ℝ)^2) := by field_simp; ring
        _ ≤ _ := by
          apply (div_le_iff₀ (by positivity)).2
          have hh := mul_le_mul hk (show (n:ℝ)-1 ≤ (a:ℝ)^2 by linarith) (by linarith) (by positivity)
          nlinarith
    have hnear (hw : eta = 1/(100*D*(a:ℝ)))
        (i : Fin n) (hi : i ∈ near) : |ell i+q| < q := by
      have hs : |ell i+q| ^ 2 ≤ D*(n:ℝ)*((n:ℝ)-1)*eta^2 := by
        rw [sq_abs]
        exact (single_le_sum (fun j _ => sq_nonneg (ell j+q)) hi).trans henergy
      have hsmall1 : (n:ℝ)*((n:ℝ)-1)*eta^2 < 1 := by
        have ha' : (1:ℝ) ≤ a := by exact_mod_cast seidelRootCeil_pos n
        have hna : (n:ℝ) ≤ (a:ℝ)^2 := hsqN
        have haux : (n:ℝ)*((n:ℝ)-1) < (100*D*(a:ℝ))^2 := by
          have hDsq : (n:ℝ) ≤ D^2 := hnD.trans (by dsimp [D]; nlinarith)
          have hnprod := mul_le_mul hDsq (show (n:ℝ)-1 ≤ (a:ℝ)^2 by linarith)
            (by linarith) (sq_nonneg D)
          rw [mul_pow, mul_pow]
          have hp : 0 < D^2*(a:ℝ)^2 := by positivity
          nlinarith
        rw [hw, div_pow, one_pow, mul_one_div]
        exact (div_lt_iff₀ (by positivity)).2 (by simpa using haux)
      have hfinal : |ell i+q|^2 < q^2 := by rw [hq2]; nlinarith [mul_lt_mul_of_pos_left hsmall1 hD0]
      exact (pow_lt_pow_iff_left₀ (abs_nonneg _) hq.le (by decide : (2:ℕ) ≠ 0)).mp hfinal
    cases evenSquare
    · have hw : eta = 1/(100*D*(a:ℝ)) := by simp [eta,seidelWidth,D,n,a,hd64]
      obtain ⟨hmul,hprod⟩ := hnonsq rfl
      have hnear' := hnear hw
      have hpow : ((1/16:ℝ)^L)*(16:ℝ)^L ≤ 1 := by rw [← mul_pow]; norm_num
      refine nonsquare_product_contradiction (L := L) (a := (1/16:ℝ)) ell near
        (one_le_pow₀ (by norm_num)) (by norm_num) (by norm_num) hpow hsize hn hNd hmul ?_ hquad hprod ?_
      · intro i hi he
        have h := hnear' i hi
        rw [he, abs_of_pos (by positivity : 0 < q+q)] at h
        linarith
      · have hbound := hsmall hD0 hhN hw
        have hs : (∑ i ∈ near, |ell i^2-q^2|^2) ≤
            (3*q)^2 * ∑ i ∈ near, (ell i+q)^2 := by
          rw [Finset.mul_sum]
          apply sum_le_sum
          intro i hi
          rw [← sq_abs (ell i+q), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (factor_le_of_near hq (hnear' i hi)) _
        have hs' := hs.trans (mul_le_mul_of_nonneg_left henergy (sq_nonneg (3*q)))
        have hcalc : (3*q)^2 * (D*(n:ℝ)*((n:ℝ)-1)*eta^2) =
            9*(D^2*(n:ℝ)*((n:ℝ)-1)*eta^2) := by rw [mul_pow,hq2]; ring
        rw [hcalc] at hs'
        have hk : 0 < ((n-2*d : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-2*d)
        nlinarith
    · have hw : eta = 1/(100*q*(a:ℝ)) := by simp [eta,seidelWidth,D,n,a,q,hd64]
      obtain ⟨hmul,hprod⟩ := heven rfl
      have hpow : ((1/8:ℝ)^L)*(4:ℝ)^L ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      refine even_product_contradiction (L := L) (a := (1/8:ℝ)) ell near
        (one_le_pow₀ (by norm_num)) (by norm_num) (by norm_num) hpow hsize (by omega) hNd' hmul hlin hprod ?_
      have hbound := hsmall hq hhN' hw
      rw [hq2] at hbound
      have hk : 0 < ((n-d-1 : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-d-1)
      nlinarith

private theorem kllC_bounds {d : ℕ} (hd : 4 ≤ d) :
    let q := Real.sqrt ((d:ℝ)+2)
    q/8 ≤ kllC d ∧ kllC d ≤ q := by
  intro q
  have hq : 2 ≤ q := (sqrt_dimension_bounds hd).1
  have hq0 : 0 < q := by linarith
  have hs : 0 < q⁻¹ := inv_pos.mpr hq0
  have hs1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hC : kllC d = q / (2*(1+q⁻¹)^2) := by
    unfold kllC kllS
    change (2*q⁻¹*(1+q⁻¹)^2)⁻¹ = _
    field_simp
  rw [hC]
  have hp : 0 < 2*(1+q⁻¹)^2 := by positivity
  have h8 : 2*(1+q⁻¹)^2 ≤ 8 := by
    have hs2 := pow_le_pow_left₀ (by positivity : 0 ≤ 1+q⁻¹)
      (show 1+q⁻¹ ≤ 2 by linarith) 2
    linarith
  have h1 : 1 ≤ 2*(1+q⁻¹)^2 := by nlinarith [sq_nonneg q⁻¹]
  exact ⟨(div_le_div_iff₀ (by norm_num) hp).2 (by gcongr),
    (div_le_iff₀ hp).2 (by nlinarith [mul_le_mul_of_nonneg_left h1 hq0.le])⟩

/-- The explicit large-dimensional gap has the two reported inverse-power rates. -/
theorem seidelGap_large_rate {d : ℕ} (hd : 64 ≤ d) (b : Bool) :
    let q := Real.sqrt ((d:ℝ)+2)
    let L := (seidelL d : ℝ)+2
    1/(3200000 * q^(if b then 3 else 5 : ℕ)*L^2) ≤ seidelGap d b := by
  intro q L
  let n := seidelN d
  let a := seidelRootCeil n
  let r := if b then q else q^2
  have hd4 : 4 ≤ d := by omega
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2 = (d:ℝ)+2 := Real.sq_sqrt (by positivity)
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : 0 < r := by cases b <;> simp [r, hq, sq_pos_of_pos hq]
  have hn : 0 < n := (by omega : 0 < 2*d+1).trans_le (seidelN_ge d)
  have ha : 0 < (a:ℝ) := by exact_mod_cast seidelRootCeil_pos n
  have habd : (a:ℝ)^2 ≤ 8*L*q^2 := by
    have hs1 : (a:ℝ)^2 ≤ 4*(n:ℝ) := by exact_mod_cast seidelRootCeil_sq_le hn
    have hs2 : (n:ℝ) ≤ 2*L*(d:ℝ) := by
      dsimp only [L,n]
      exact_mod_cast (seidel_large_dimension_bounds hd).2.1
    have hs3 : (d:ℝ) ≤ q^2 := by linarith
    calc
      _ ≤ 4*(n:ℝ) := hs1
      _ ≤ 4*(2*L*(d:ℝ)) := by gcongr
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hs3 (show 0 ≤ 8*L by positivity)
        nlinarith only [hm]
  have hw : seidelWidth d b = 1/(100*r*(a:ℝ)) := by
    cases b <;> simp [seidelWidth, not_lt.mpr hd, r, a, n, q, hq2]
  have hgap : seidelGap d b = kllC d * (seidelWidth d b)^2 * (1/(5*L)) := by
    simp [seidelGap, L, not_lt.mpr hd]
  rw [hgap, hw]
  have hc := (kllC_bounds hd4).1
  have hden : 10000*r^2*(a:ℝ)^2*(5*L) ≤ 400000*r^2*L^2*q^2 := by
    calc
      _ = (50000*r^2*L)*(a:ℝ)^2 := by ring
      _ ≤ (50000*r^2*L)*(8*L*q^2) := by gcongr
      _ = _ := by ring
  have heq : r^2*q = q^(if b then 3 else 5 : ℕ) := by cases b <;> simp [r] <;> ring
  calc
    _ = (q/8)/(400000*r^2*L^2*q^2) := by
      rw [← heq]
      field_simp
      norm_num
    _ ≤ (q/8)/(10000*r^2*(a:ℝ)^2*(5*L)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ kllC d / (10000*r^2*(a:ℝ)^2*(5*L)) :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp; ring

private theorem seidelGap_small_lower {d : ℕ} (hd : 4 ≤ d) (hd64 : d < 64) (b : Bool) :
    (2:ℝ)^(-100:ℤ) ≤ seidelGap d b := by
  let n := seidelN d
  let D := (d:ℝ)+2
  let q := Real.sqrt D
  let eta := seidelWidth d b
  have hn : n = 2*d+1 := by simp [n,seidelN,hd64]
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd64' : (d:ℝ) < 64 := by exact_mod_cast hd64
  have hn' : (n:ℝ) = 2*(d:ℝ)+1 := by exact_mod_cast hn
  have hn9 : (9:ℝ) ≤ n := by linarith
  have hn128 : (n:ℝ) ≤ 128 := by
    have hd63 : (d:ℝ) ≤ 63 := by exact_mod_cast (by omega : d ≤ 63)
    linarith
  have hD6 : 6 ≤ D := by dsimp [D]; linarith
  have hD66 : D ≤ 66 := by dsimp [D]; linarith
  have hq : 2 ≤ q := (sqrt_dimension_bounds hd).1
  have hs : kllS d ≤ 1 := by unfold kllS; exact inv_le_one_of_one_le₀ (by linarith)
  have hs0 := (kllS_pos d).le
  have ho : 0 < (n:ℝ) := by linarith
  have hD0 : 0 < D := by linarith
  have hw : eta = 1/(100*(n:ℝ)*D*((n:ℝ)^2+D)) := by simp [eta,seidelWidth,n,D,hd64]
  have hden_hi : 100*(n:ℝ)*D*((n:ℝ)^2+D) ≤ (2:ℝ)^40 := by
    calc
      _ ≤ 100*(128:ℝ)*66*(128^2+66) := by gcongr
      _ ≤ _ := by norm_num
  have hden_lo : (469800:ℝ) ≤ 100*(n:ℝ)*D*((n:ℝ)^2+D) := by
    calc
      _ = 100*(9:ℝ)*6*(9^2+6) := by norm_num
      _ ≤ _ := by gcongr
  have hlow : 1/(2:ℝ)^40 ≤ eta := by
    rw [hw]
    exact one_div_le_one_div_of_le (by positivity) hden_hi
  have hhi : eta ≤ 1/469800 := by
    rw [hw]
    exact one_div_le_one_div_of_le (by norm_num) hden_lo
  have hc : (1/4:ℝ) ≤ kllC d := by linarith [(kllC_bounds hd).1]
  have hmargin : (1/1000:ℝ) ≤ ((d:ℝ)-3)/(2*D)-2*(d:ℝ)*kllS d*eta := by
    have h1 : 1/132 ≤ ((d:ℝ)-3)/(2*D) := by
      calc
        _ = (1:ℝ)/(2*66) := by norm_num
        _ ≤ 1/(2*D) := one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ ≤ _ := by gcongr; linarith
    have h2 : 2*(d:ℝ)*kllS d*eta ≤ 128/469800 := by
      calc
        _ ≤ 2*(64:ℝ)*1*(1/469800) := by gcongr
        _ = _ := by norm_num
    linarith
  unfold seidelGap
  simp only [hd64, ite_true]
  change _ ≤ kllC d * eta^2 * (((d:ℝ)-3)/(2*D)-2*(d:ℝ)*kllS d*eta)
  calc
    _ ≤ (1/4:ℝ)*(1/(2:ℝ)^40)^2*(1/1000) := by norm_num
    _ ≤ _ := by gcongr

/-- One explicit constant works throughout the two arithmetic dimension classes. -/
theorem seidelGap_uniform_rate {d : ℕ} (hd : 4 ≤ d) (b : Bool) :
    1 / ((2:ℝ)^100 * (Real.sqrt ((d:ℝ)+2))^7) ≤ seidelGap d b := by
  let q := Real.sqrt ((d:ℝ)+2)
  have hq1 : 1 ≤ q := (by norm_num : (1:ℝ) ≤ 2).trans (sqrt_dimension_bounds hd).1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hq2 : q^2 = (d:ℝ)+2 := Real.sq_sqrt (by positivity)
  by_cases hs : d < 64
  · refine le_trans ?_ (seidelGap_small_lower hd hs b)
    rw [zpow_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq1))
  · have hl : 64 ≤ d := Nat.le_of_not_gt hs
    let L := (seidelL d:ℝ)+2
    have hL : L^2 ≤ 2*q^2 := by
      have hc : L^2 ≤ 2*(d:ℝ) := by
        dsimp only [L]
        exact_mod_cast (seidel_large_log_bounds hl).2
      linarith
    refine le_trans ?_ (seidelGap_large_rate hl b)
    apply one_div_le_one_div_of_le (by positivity)
    have hp : q^(if b then 3 else 5 : ℕ) ≤ q^5 := by
      apply pow_le_pow_right₀ hq1
      cases b <;> decide
    calc
      _ ≤ 3200000*q^5*(2*q^2) := by gcongr
      _ = 6400000*q^7 := by ring
      _ ≤ _ := by gcongr; norm_num

theorem seidelGap_pos {d : ℕ} (hd : 4 ≤ d) (b : Bool) : 0 < seidelGap d b :=
  (by positivity : 0 < 1 / ((2:ℝ)^100 * (Real.sqrt ((d:ℝ)+2))^7)).trans_le
    (seidelGap_uniform_rate hd b)

end KLLChordalGap
