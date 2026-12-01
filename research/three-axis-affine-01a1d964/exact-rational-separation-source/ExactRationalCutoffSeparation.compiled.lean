/- GID: D5/S3/Arith/Robin/ExactRationalCutoffSeparation
   generality: G
   mirror-B: D5/B/S3/Arith/Robin/ExactRationalCutoffSeparation
   mirror-E: none(waiver:elementary-rational-arithmetic)
   anchors: []
   utility: none
   digest: A fixed-clock rational cutoff resonance has a quantitative logarithmic gap. -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer-power separation for the exact rational cutoff forms. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Robin.ExactRationalCutoffSeparation

private theorem cutoff_powers_ne {m h p j : ℕ} (hh : 0 < h) (hhm : h < m)
    (hhp : h < p) (hp3 : p < 3 * h) (hj : 0 < j) :
    ((2 * (m : ℚ)) / ((m : ℚ) + h)) ^ p ≠
      (((j : ℚ) * m) / ((m : ℚ) + p)) ^ h := by
  let A : ℚ := 2 * (m : ℚ) / ((m : ℚ) + h)
  let C : ℚ := (j : ℚ) * m / ((m : ℚ) + p)
  change A ^ p ≠ C ^ h
  have hm : (0 : ℚ) < m := by exact_mod_cast (hh.trans hhm)
  have hhq : (0 : ℚ) < h := by exact_mod_cast hh
  have hhmq : (h : ℚ) < m := by exact_mod_cast hhm
  have hmh : (0 : ℚ) < (m : ℚ) + h := by positivity
  have hmp : (0 : ℚ) < (m : ℚ) + p := by positivity
  have hAgt : 1 < A := by
    change (1 : ℚ) < 2 * (m : ℚ) / ((m : ℚ) + h)
    exact (lt_div_iff₀ hmh).2 (by linarith)
  have hAlt : A < 2 := by
    change 2 * (m : ℚ) / ((m : ℚ) + h) < 2
    exact (div_lt_iff₀ hmh).2 (by linarith)
  have hCpos : 0 < C := by dsimp [C]; positivity
  -- Cancel the common exponent before taking a rational root.
  let d := h.gcd p
  let H := h / d
  let P := p / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left p hh
  have hH : 0 < H := Nat.div_gcd_pos_of_pos_left p hh
  have hHfactor : H * d = h := Nat.div_mul_cancel (Nat.gcd_dvd_left h p)
  have hPfactor : P * d = p := Nat.div_mul_cancel (Nat.gcd_dvd_right h p)
  have hHP : H < P := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rwa [hHfactor, hPfactor]
  have hP3H : P < 3 * H := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rwa [Nat.mul_assoc, hPfactor, hHfactor]
  have hcoprime : H.Coprime P := Nat.coprime_div_gcd_div_gcd hd
  intro heq
  have hApos : 0 < A := zero_lt_one.trans hAgt
  have hreduced : A ^ P = C ^ H := by
    apply (pow_left_inj₀ (pow_pos hApos P).le (pow_pos hCpos H).le hd.ne').1
    rw [← pow_mul, ← pow_mul, hPfactor, hHfactor]
    exact heq
  obtain ⟨root, hAroot, hCroot⟩ := (pow_eq_pow_iff_of_coprime hcoprime.symm).1 hreduced
  let r : ℚ := |root|
  have hrH : r ^ H = A := by
    change |root| ^ H = A
    rw [← abs_pow, ← hAroot, abs_of_pos hApos]
  have hrP : r ^ P = C := by
    change |root| ^ P = C
    rw [← abs_pow, ← hCroot, abs_of_pos hCpos]
  have hr : 1 < r := by
    apply (one_lt_pow_iff_of_nonneg (abs_nonneg root) hH.ne').1
    change 1 < r ^ H
    rw [hrH]
    exact hAgt
  -- Eliminate m before clearing the reduced denominator of r.
  have hAclear : A * ((m : ℚ) + h) = 2 * (m : ℚ) := div_mul_cancel₀ _ hmh.ne'
  have hCclear : C * ((m : ℚ) + p) = (j : ℚ) * m := div_mul_cancel₀ _ hmp.ne'
  have hstep : r ^ (P - H) * A = C := by
    rw [← hrH, ← pow_add, Nat.sub_add_cancel hHP.le, hrP]
  have hCmh : C * ((m : ℚ) + h) = 2 * (m : ℚ) * r ^ (P - H) := by
    rw [← hstep, mul_assoc, hAclear, mul_comm (r ^ (P - H))]
  have hhfactor : (h : ℚ) = (H : ℚ) * (d : ℚ) := by exact_mod_cast hHfactor.symm
  have hpfactor : (p : ℚ) = (P : ℚ) * (d : ℚ) := by exact_mod_cast hPfactor.symm
  have hrel : ((P : ℚ) - (H : ℚ)) * C + (j : ℚ) * H =
      2 * (P : ℚ) * r ^ (P - H) := by
    apply mul_right_cancel₀ hm.ne'
    calc
      _ = C * ((P : ℚ) * ((m : ℚ) + h) - (H : ℚ) * ((m : ℚ) + p)) +
          (H : ℚ) * ((j : ℚ) * m) := by rw [hhfactor, hpfactor]; ring
      _ = (P : ℚ) * (C * ((m : ℚ) + h)) +
          (H : ℚ) * ((j : ℚ) * m - C * ((m : ℚ) + p)) := by ring
      _ = _ := by rw [hCmh, hCclear]; ring
  let u := r.num.natAbs
  let v := r.den
  have hv : 0 < v := r.den_pos
  have huv : u.Coprime v := r.reduced
  have hunum : (u : ℤ) = r.num :=
    Int.natAbs_of_nonneg (Rat.num_nonneg.2 (zero_le_one.trans hr.le))
  have huq : (u : ℚ) = (r.num : ℚ) := by exact_mod_cast hunum
  have hrv : (u : ℚ) / (v : ℚ) = r := by
    rw [huq]
    exact Rat.num_div_den r
  have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hclear (n : ℕ) : r ^ n * (v : ℚ) ^ n = (u : ℚ) ^ n := by
    rw [← hrv, div_pow]
    exact div_mul_cancel₀ _ (pow_ne_zero _ hvq)
  have hvsplit : (v : ℚ) ^ P = (v : ℚ) ^ (P - H) * (v : ℚ) ^ H := by
    rw [← pow_add, Nat.sub_add_cancel hHP.le]
  have hpolyQ : ((P : ℚ) - (H : ℚ)) * (u : ℚ) ^ P + (j : ℚ) * H * (v : ℚ) ^ P =
      2 * (P : ℚ) * (u : ℚ) ^ (P - H) * (v : ℚ) ^ H := by
    calc
      _ = (((P : ℚ) - (H : ℚ)) * C + (j : ℚ) * H) * (v : ℚ) ^ P := by
        rw [← hclear P, hrP]
        ring
      _ = (2 * (P : ℚ) * r ^ (P - H)) * (v : ℚ) ^ P := by rw [hrel]
      _ = 2 * (P : ℚ) * (r ^ (P - H) * (v : ℚ) ^ (P - H)) * (v : ℚ) ^ H := by
        rw [hvsplit]
        ring
      _ = _ := by rw [hclear]
  have hpoly : (P - H) * u ^ P + j * H * v ^ P = 2 * P * u ^ (P - H) * v ^ H := by
    rw [← Nat.cast_sub hHP.le] at hpolyQ
    exact_mod_cast hpolyQ
  have hvdvd : v ^ H ∣ v ^ P :=
    ⟨v ^ (P - H), by rw [← pow_add, Nat.add_sub_of_le hHP.le]⟩
  have hsumdvd : v ^ H ∣ (P - H) * u ^ P + j * H * v ^ P := by
    rw [hpoly]
    exact Nat.dvd_mul_left _ _
  have hproddvd : v ^ H ∣ (P - H) * u ^ P :=
    (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd hvdvd (j * H))).1 hsumdvd
  have hcoeffdvd : v ^ H ∣ P - H := (huv.symm.pow H P).dvd_of_dvd_mul_right hproddvd
  have hvone : v = 1 := by
    by_contra hne
    have htwo : 2 ≤ v := by omega
    have hbound : 2 * H ≤ 2 ^ H := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
      rw [hk, pow_succ]
      have hkpow : k < 2 ^ k := Nat.lt_two_pow_self
      omega
    have hlt : P - H < 2 * H := by omega
    have hle : v ^ H ≤ P - H := Nat.le_of_dvd (by omega) hcoeffdvd
    exact (not_lt_of_ge ((hbound.trans (Nat.pow_le_pow_left htwo H)).trans hle)) hlt
  have hru : r = (u : ℚ) := by simpa only [hvone, Nat.cast_one, div_one] using hrv.symm
  have huone : 1 < u := by
    have : (1 : ℚ) < (u : ℚ) := by simpa only [hru] using hr
    exact_mod_cast this
  have hrtwo : (2 : ℚ) ≤ r := by
    rw [hru]
    exact_mod_cast (show 2 ≤ u by omega)
  have hrle : r ≤ r ^ H := le_self_pow₀ hr.le hH.ne'
  rw [hrH] at hrle
  exact (not_lt_of_ge (hrtwo.trans hrle)) hAlt

private theorem cutoff_ratio_identity {K : Type*} [Field K] [CharZero K]
    {m h p j : ℕ} (hm : 0 < m) (hhp : h ≤ p) :
    ((2 ^ p * m ^ (p - h) * (m + p) ^ h : ℕ) : K) /
      ((j ^ h * (m + h) ^ p : ℕ) : K) =
    ((2 * (m : K)) / ((m : K) + h)) ^ p /
      (((j : K) * m) / ((m : K) + p)) ^ h := by
  have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hpow : (m : K) ^ (p - h) * (m : K) ^ h = (m : K) ^ p := by
    rw [← pow_add, Nat.sub_add_cancel hhp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
    div_pow, mul_pow, div_div_div_eq]
  symm
  calc
    _ = ((2 : K) ^ p * (m : K) ^ (p - h) * ((m : K) + p) ^ h * (m : K) ^ h) /
        (((j : K) ^ h * ((m : K) + h) ^ p) * (m : K) ^ h) := by
      rw [← hpow]
      congr 1 <;> ring
    _ = _ := mul_div_mul_right _ _ (pow_ne_zero _ hm0)

private theorem log_ratio_separation {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    1 / ((max u v : ℕ) : ℝ) ≤ |Real.log ((u : ℝ) / (v : ℝ))| := by
  have ordered {a b : ℕ} (ha : 0 < a) (hab : a < b) :
      1 / (b : ℝ) ≤ Real.log ((b : ℝ) / (a : ℝ)) := by
    have har : (0 : ℝ) < a := by exact_mod_cast ha
    have hbr : (0 : ℝ) < b := by exact_mod_cast (ha.trans hab)
    have hgap : (a : ℝ) + 1 ≤ (b : ℝ) := by
      exact_mod_cast (show a + 1 ≤ b by omega)
    calc
      _ ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hgap]) hbr.le
      _ = 1 - ((b : ℝ) / (a : ℝ))⁻¹ := by rw [inv_div, sub_div, div_self hbr.ne']
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos (div_pos hbr har)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]
    refine (ordered hu h).trans ?_
    rw [← inv_div (u : ℝ) (v : ℝ), Real.log_inv]
    exact neg_le_abs _
  · rw [max_eq_left h.le]
    exact (ordered hv h).trans (le_abs_self _)

/-- The exact finite separation bound for the Robin cutoff label `(m, h, p)`.
The positive natural mode `j` can in particular be `3` or `5`. -/
public theorem cutoff_resonance_separation {m h p j : ℕ} (hh : 0 < h) (hhm : h < m)
    (hhp : h < p) (hp3 : p < 3 * h) (hj : 0 < j) :
    let U : ℕ := 2 ^ p * m ^ (p - h) * (m + p) ^ h
    let W : ℕ := j ^ h * (m + h) ^ p
    U ≠ W ∧
      1 / ((max U W : ℕ) : ℝ) ≤
        |(p : ℝ) * Real.log (2 * (m : ℝ) / ((m : ℝ) + h)) -
          (h : ℝ) * Real.log ((j : ℝ) * m / ((m : ℝ) + p))| := by
  let U : ℕ := 2 ^ p * m ^ (p - h) * (m + p) ^ h
  let W : ℕ := j ^ h * (m + h) ^ p
  have hm : 0 < m := hh.trans hhm
  have hU : 0 < U := by dsimp [U]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hratio {K : Type} [Field K] [CharZero K] :
      (U : K) / (W : K) =
        ((2 * (m : K)) / ((m : K) + h)) ^ p /
          (((j : K) * m) / ((m : K) + p)) ^ h :=
    cutoff_ratio_identity hm hhp.le
  have hne : U ≠ W := by
    intro heq
    have hq := hratio (K := ℚ)
    have hWq : (W : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hW.ne'
    rw [heq, div_self hWq] at hq
    have hC : (0 : ℚ) < (j : ℚ) * m / ((m : ℚ) + p) := by positivity
    exact (cutoff_powers_ne hh hhm hhp hp3 hj)
      ((div_eq_one_iff_eq (pow_ne_zero _ hC.ne')).1 hq.symm)
  have hA : (0 : ℝ) < 2 * (m : ℝ) / ((m : ℝ) + h) := by positivity
  have hC : (0 : ℝ) < (j : ℝ) * m / ((m : ℝ) + p) := by positivity
  have hlog := log_ratio_separation hU hW hne
  rw [hratio (K := ℝ), Real.log_div (pow_ne_zero _ hA.ne') (pow_ne_zero _ hC.ne'),
    Real.log_pow, Real.log_pow] at hlog
  exact ⟨hne, hlog⟩

end D5.S3.Arith.Robin.ExactRationalCutoffSeparation
