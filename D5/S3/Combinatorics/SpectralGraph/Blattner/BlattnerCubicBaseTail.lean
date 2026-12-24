/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicBaseTail
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicBaseTail
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Cubic Base Tail for dyadic signed-path continuants. -/

import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicBaseTransfer
import Mathlib.Algebra.Divisibility.Units

section

open Polynomial

namespace BlattnerAffine.Cubic

noncomputable def periodicBase (a b : Bool) : Series8 :=
  PowerSeries.mk (fun u => lift4 (ind (u % 16 ∈ baseSupport a b)))

noncomputable def baseTarget (a b : Bool) : Series8 :=
  subst8 (labelPolynomial a b true) + periodicBase a b

/-- The normalized right-transfer identity (10) with the terms below the cutoff retained. -/
def CubicNormalizedBase : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K →
    t8 ^ (halfSize K - 2) ∣
      p8 ^ (2 * halfSize K) * subst8 (cubicBase K a b) - baseTarget a b

private theorem series_eight : (8 : Series8) = 0 := by
  rw [← map_ofNat (PowerSeries.C : R8 →+* Series8), show (8 : R8) = 0 by decide, map_zero]

private theorem four_mul_periodicBase (a b : Bool) : 4 * periodicBase a b = 0 := by
  rw [← map_ofNat (PowerSeries.C : R8 →+* Series8)]
  ext (u : ℕ)
  simp only [PowerSeries.coeff_C_mul, periodicBase, PowerSeries.coeff_mk, map_zero]
  have h : ∀ x : F, (4 : R8) * lift4 x = 0 := by decide
  exact h _

private theorem four_mul_subst_label (a b : Bool) :
    4 * subst8 (labelPolynomial a b true) = 4 := by
  simp only [labelPolynomial, map_add, map_mul, map_one, map_ofNat]
  linear_combination
    (subst8 (C (bit a : ℤ)) * subst8 X + subst8 (C (bit b : ℤ)) * subst8 (X ^ 2) +
      subst8 (C (bit true : ℤ)) * subst8 (X ^ 3)) * series_eight

private theorem p8_dyadic_cutoff (K : ℕ) (hK : 7 ≤ K) :
    t8 ^ (halfSize K - 2) ∣ p8 ^ (2 * halfSize K) - (1 + 4 * t8 ^ (halfSize K / 2)) := by
  let H := halfSize K / 2
  have hL : halfSize K = 2 * (2 ^ (K - 2)) := by
    rw [halfSize, show K - 1 = K - 2 + 1 by omega, pow_succ, Nat.mul_comm]
  have hH : H = 2 ^ (K - 2) := by
    change halfSize K / 2 = _
    omega
  have hj : K - 3 + 1 = K - 2 := by omega
  have hp : 2 ^ (K - 3) + 2 ^ (K - 3) = H := by
    rw [hH, ← hj, pow_succ (2 : ℕ) (K - 3)]
    omega
  have hd := p8_dyadic (K - 3)
  rw [hj, hp] at hd
  have hExp : 4 * 2 ^ (K - 2) = 2 * halfSize K := by omega
  rw [hExp] at hd
  rw [hd]
  have hdiv : t8 ^ (halfSize K - 2) ∣ (t8 ^ H)^2 := by
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨q * (6 + 4 * t8 ^ H + (t8 ^ H)^2), ?_⟩
  change _ - (1 + 4 * t8 ^ H) = _
  linear_combination (6 + 4 * t8 ^ H + (t8 ^ H)^2) * hq

theorem cubic_transfer8_of_normalized_base (hbase : CubicNormalizedBase) : CubicBaseTransfer8 := by
  intro K a b hK u hu
  let L := halfSize K
  let H := L / 2
  let W : Series8 := 1 + 4 * t8 ^ H
  let D := subst8 (cubicBase K a b)
  let F₀ := baseTarget a b
  obtain ⟨A, hA⟩ := hbase K a b hK
  obtain ⟨B, hB⟩ := p8_dyadic_cutoff K hK
  change p8 ^ (2 * L) * D - F₀ = t8 ^ (L - 2) * A at hA
  change p8 ^ (2 * L) - W = t8 ^ (L - 2) * B at hB
  have hW : W ^ 2 = 1 := by
    change (1 + 4 * t8 ^ H)^2 = 1
    linear_combination (t8 ^ H + 2 * (t8 ^ H)^2) * series_eight
  have hF₀ : 4 * F₀ = 4 := by
    change 4 * (_ + _) = _
    rw [mul_add, four_mul_subst_label, four_mul_periodicBase, add_zero]
  have hmain : t8 ^ (L - 2) ∣ D - (F₀ + 4 * t8 ^ H) := by
    refine ⟨W * A - W * D * B, ?_⟩
    have hWF : W * F₀ = F₀ + 4 * t8 ^ H := by
      change (1 + 4 * t8 ^ H) * F₀ = _
      linear_combination t8 ^ H * hF₀
    rw [← hWF]
    linear_combination W * hA - W * D * hB - D * hW
  have heq := PowerSeries.X_pow_dvd_iff.mp hmain u hu
  change PowerSeries.coeff u (D - (F₀ + 4 * t8 ^ H)) = 0 at heq
  simp only [map_sub, map_add, sub_eq_zero] at heq
  rw [map_sub, map_sub, heq]
  rw [show F₀ = subst8 (labelPolynomial a b true) + periodicBase a b from rfl]
  rw [map_add]
  have hshift : PowerSeries.coeff u (4 * t8 ^ H) = lift4 (ind (u = H)) := by
    rw [← map_ofNat (PowerSeries.C : R8 →+* Series8), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    by_cases h : u = H
    · simpa only [h, ite_eq_left, ind, ite_true, PowerSeries.coeff_X_pow, mul_one] using
        (show (4 : R8) = lift4 1 by decide)
    · simp [ind, h]
  rw [hshift, baseValue, map_add, periodicBase, PowerSeries.coeff_mk]
  change _ = _ + lift4 (ind (u = H))
  abel

end BlattnerAffine.Cubic

end

section

open Polynomial BlattnerContinuants

namespace BlattnerAffine.Cubic

noncomputable def advanceStep (z : ℤ) (v : Series8 × Series8) : Series8 × Series8 :=
  (p8 * v.1 + PowerSeries.C (z : R8) * t8 * v.2, v.1)

noncomputable def advance (s : ℕ → ℤ) (i : ℕ) : ℕ → Series8 × Series8 → Series8 × Series8
  | 0, v => v
  | n + 1, v => advanceStep (s (i+n)) (advance s i n v)

def periodicSign (a b : Bool) (n : ℕ) : ℤ :=
  if period a b true (n + 1) then -1 else 1

def centerSign (a : Bool) : ℤ := if a then 1 else -1

private theorem advance_normalized (s : ℕ → ℤ) (i n : ℕ) :
    advance s i n (normalized s (i + 1), normalized s i) =
      (normalized s (i + n + 1), normalized s (i + n)) := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, ih]
    change (_, _) = _
    rw [show i + (n + 1) + 1 = i + n + 2 by omega,
      show i + (n + 1) = i + n + 1 by omega]
    exact congrArg (fun x => (x, normalized s (i+n+1))) (normalized_step s (i+n)).symm

private theorem advance_congr (s z : ℕ → ℤ) (i j n : ℕ) (v : Series8 × Series8)
    (h : ∀ e < n, s (i+e) = z (j+e)) :
    advance s i n v = advance z j n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance, advance, h n (by omega), ih (fun e he => h e (by omega))]

private theorem advanceStep_scale (z : ℤ) (c : Series8) (v : Series8 × Series8) :
    advanceStep z (c*v.1, c*v.2) = (c*(advanceStep z v).1, c*(advanceStep z v).2) := by
  apply Prod.ext
  · simp only [advanceStep]
    ring
  · rfl

private theorem advance_scale (s : ℕ → ℤ) (i n : ℕ) (c : Series8) (v : Series8 × Series8) :
    advance s i n (c*v.1, c*v.2) = (c*(advance s i n v).1, c*(advance s i n v).2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [advance, ih, advanceStep_scale, ← advance]

private theorem advanceStep_dvd (z : ℤ) (q : Series8) (v w : Series8 × Series8)
    (h₁ : q ∣ v.1 - w.1) (h₂ : q ∣ v.2 - w.2) :
    (q ∣ (advanceStep z v).1 - (advanceStep z w).1) ∧
      q ∣ (advanceStep z v).2 - (advanceStep z w).2 := by
  refine ⟨?_, h₁⟩
  obtain ⟨A, hA⟩ := h₁
  obtain ⟨B, hB⟩ := h₂
  refine ⟨p8 * A + PowerSeries.C (z : R8) * t8 * B, ?_⟩
  change p8 * v.1 + PowerSeries.C (z : R8) * t8 * v.2 -
    (p8 * w.1 + PowerSeries.C (z : R8) * t8 * w.2) = _
  linear_combination p8 * hA + (PowerSeries.C (z : R8) * t8) * hB

private theorem advance_dvd (s : ℕ → ℤ) (i n : ℕ) (q : Series8) (v w : Series8 × Series8)
    (h₁ : q ∣ v.1 - w.1) (h₂ : q ∣ v.2 - w.2) :
    (q ∣ (advance s i n v).1 - (advance s i n w).1) ∧
      q ∣ (advance s i n v).2 - (advance s i n w).2 := by
  induction n with
  | zero => exact ⟨h₁, h₂⟩
  | succ n ih =>
    simp only [advance]
    exact advanceStep_dvd _ q _ _ ih.1 ih.2

private theorem positive_normalized (s : ℕ → ℤ) (n : ℕ) (hs : ∀ e, e + 2 ≤ n → s e = 1) :
    (1 + t8) * normalized s n = 1 - (-t8) ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp only [normalized_one]; ring
  | more n ih₀ ih₁ =>
    rw [normalized_step, hs n (by omega)]
    simp only [Int.cast_one, map_one, one_mul]
    have h₀ := ih₀ (fun e he => hs e (by omega))
    have h₁ := ih₁ (fun e he => hs e (by omega))
    simp only [pow_succ]
    simp only [pow_succ] at h₁
    linear_combination p8 * h₁ + t8 * h₀

/-- The periodic tail applied to the fixed state after the central connector. -/
def CubicPeriodicTail : Prop :=
  ∀ (K : ℕ) (a b : Bool), 7 ≤ K →
    t8 ^ (halfSize K - 2) ∣
      p8 * (advance (periodicSign a b) 0 (halfSize K - 2) (advanceStep (centerSign a) (1, 1))).1 -
        (1 + t8) * baseTarget a b

theorem cubic_normalized_base_of_periodic_tail (htransfer : CubicPeriodicTail) :
    CubicNormalizedBase := by
  intro K a b hK
  let L := halfSize K
  let s := fiberWord (L - 1) (labelMismatch (L - 1) a b true) (fun _ => false)
  let q := t8 ^ (L - 2)
  have hL : L = 64 * 2 ^ (K - 7) := by
    change halfSize K = _
    rw [halfSize, show K - 1 = 6 + (K - 7) by omega, pow_add]
    rfl
  have hp := Nat.two_pow_pos (K - 7)
  have hprefix (n : ℕ) (hn : n = L ∨ n = L - 1) :
      q ∣ (1 + t8) * normalized s n - 1 := by
    rw [positive_normalized s n (fun e he => by
      have hw := cubicBase_word K a b hK e (by change e < 2 * (L - 1); omega)
      simpa only [s, show halfSize K = L from rfl, ite_eq_left (show e < L - 1 by omega)]
        using hw)]
    rw [show 1 - (-t8) ^ (n+1) - 1 = -((-t8) ^ (n+1)) by ring, neg_pow]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have hcenter : s (L - 1) = centerSign a := by
    have hw := cubicBase_word K a b hK (L - 1) (by change L-1 < 2 * (L-1); omega)
    simpa [s, centerSign, show halfSize K = L from rfl] using hw
  have hperiod (e : ℕ) (he : e < L - 2) : s (L + e) = periodicSign a b (0 + e) := by
    have hw := cubicBase_word K a b hK (L + e) (by change L + e < 2 * (L - 1); omega)
    have hres : (L + e + 1) % 8 = (e + 1) % 8 := by omega
    simp only [s, show halfSize K = L from rfl, ite_eq_right (show ¬ L + e < L - 1 by omega),
      ite_eq_right (show L + e ≠ L - 1 by omega)] at hw ⊢
    rw [hw, periodicSign, Nat.zero_add, ← period_mod a b true (L + e + 1), hres, period_mod]
  let v := ((1+t8)*normalized s L, (1+t8)*normalized s (L-1))
  have hv : advanceStep (centerSign a) v =
      ((1+t8)*normalized s (L+1), (1+t8)*normalized s L) := by
    change advanceStep (centerSign a)
      ((1+t8)*normalized s L, (1+t8)*normalized s (L-1)) = _
    rw [advanceStep_scale _ _ (normalized s L, normalized s (L-1)), ← hcenter]
    have hstep := normalized_step s (L-1)
    rw [show L-1+1 = L by omega, show L-1+2 = L+1 by omega] at hstep
    simp only [advanceStep, hstep]
  have hcentral := advanceStep_dvd (centerSign a) q v (1,1) (hprefix L (Or.inl rfl))
    (hprefix (L-1) (Or.inr rfl))
  have htail := (advance_dvd (periodicSign a b) 0 (L-2) q _ _ hcentral.1 hcentral.2).1
  rw [hv, ← advance_congr s (periodicSign a b) L 0 (L-2) _ hperiod,
    advance_scale _ _ _ _ (normalized s (L+1), normalized s L),
    advance_normalized, show L+(L-2)+1 = 2*(L-1)+1 by omega] at htail
  have hnorm : p8 * normalized s (2 * (L-1)+1) = p8 ^ (2*L) * subst8 (cubicBase K a b) := by
    unfold normalized
    have hb : cubicBase K a b = signed s 0 (2*(L-1)+1) := rfl
    rw [hb, ← mul_assoc, ← pow_succ', show 2*(L-1)+1+1 = 2*L by omega]
  obtain ⟨A, hA⟩ := htail
  obtain ⟨B, hB⟩ := htransfer K a b hK
  change _ - (1+t8)*baseTarget a b = q * B at hB
  have hsum : q ∣ (1+t8) * (p8 ^ (2*L) * subst8 (cubicBase K a b) - baseTarget a b) := by
    refine ⟨p8*A+B, ?_⟩
    rw [← hnorm]
    linear_combination p8*hA + hB
  obtain ⟨Z, hZ⟩ := hsum
  let iv : Series8 := PowerSeries.mk (fun n => (-1 : R8) ^ n)
  have hiv : iv * (1 + t8) = 1 := PowerSeries.mk_neg_one_pow_mul_one_add_eq_one R8
  refine ⟨iv * Z, ?_⟩
  change p8 ^ (2*L) * subst8 (cubicBase K a b) - baseTarget a b = q * (iv * Z)
  linear_combination iv * hZ -
    (p8 ^ (2*L) * subst8 (cubicBase K a b) - baseTarget a b) * hiv

end BlattnerAffine.Cubic

end

section

namespace BlattnerAffine.Cubic

noncomputable def blockOutput (a b : Bool) (n : ℕ) : Series8 :=
  (advance (periodicSign a b) 0 (32*n + 30) (advanceStep (centerSign a) (1,1))).1

/-- The recurrence obtained from the characteristic polynomial of (B_8^4). -/
def CubicBlockRecurrence : Prop :=
  ∀ (a b : Bool) (n : ℕ), blockOutput a b (n+2) =
    (1 + t8^32) * blockOutput a b (n+1) - t8^32 * blockOutput a b n

/-- The trailing 30 signs raise the discarded projection's order to 30. -/
def CubicBlockCutoff : Prop :=
  ∀ a b : Bool, t8^30 ∣ blockOutput a b 0 - blockOutput a b 1

/-- The four fixed rational identities with denominator (1-T^{32}). -/
def CubicBlockReadout : Prop :=
  ∀ a b : Bool, p8 * (blockOutput a b 1 - t8^32 * blockOutput a b 0) =
    (1 - t8^32) * (1 + t8) * baseTarget a b

private theorem solve_block_recurrence (r : Series8) (f : ℕ → Series8)
    (h : ∀ n, f (n+2) = (1+r)*f (n+1) - r*f n) (n : ℕ) :
    (1-r) * f n = (f 1 - r*f 0) + r^n * (f 0 - f 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [pow_zero, one_mul]; ring
  | one => simp only [pow_one]; ring
  | more n h₀ h₁ =>
    rw [h n, pow_succ, pow_succ r n]
    rw [pow_succ] at h₁
    linear_combination (1+r)*h₁ - r*h₀

theorem cubic_periodic_tail_of_blocks (hrec : CubicBlockRecurrence)
    (hcut : CubicBlockCutoff) (hreadout : CubicBlockReadout) : CubicPeriodicTail := by
  intro K a b hK
  let L := halfSize K
  let n := 2 ^ (K - 6) - 1
  have hL : L = 32 * 2 ^ (K - 6) := by
    change halfSize K = _
    rw [halfSize, show K - 1 = 5 + (K - 6) by omega, pow_add]
    rfl
  have hp := Nat.two_pow_pos (K - 6)
  have hlen : L - 2 = 32*n+30 := by dsimp only [n]; omega
  change t8^(L-2) ∣ p8 * (advance (periodicSign a b) 0 (L-2)
    (advanceStep (centerSign a) (1,1))).1 - (1+t8)*baseTarget a b
  rw [hlen]
  change t8^(32*n+30) ∣ p8 * blockOutput a b n - (1+t8)*baseTarget a b
  have hu : IsUnit (1 - t8^32) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp
  apply hu.dvd_mul_left.mp
  obtain ⟨c, hc⟩ := hcut a b
  have hs := solve_block_recurrence (t8^32) (blockOutput a b) (hrec a b) n
  have hr := hreadout a b
  refine ⟨p8*c, ?_⟩
  rw [pow_add, pow_mul]
  linear_combination p8*hs + hr + (p8*(t8^32)^n)*hc

end BlattnerAffine.Cubic

end

section

namespace BlattnerAffine.Cubic.Dense

abbrev Coeffs := List R8

noncomputable def eval : Coeffs → Series8
  | [] => 0
  | c :: cs => PowerSeries.C c + t8 * eval cs

def add : Coeffs → Coeffs → Coeffs
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: add xs ys

def scale (c : R8) (xs : Coeffs) : Coeffs := xs.map (c * ·)

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | x :: xs, ys => add (scale x ys) (0 :: mul xs ys)

def xp (n : ℕ) : Coeffs := List.replicate n 0 ++ [1]

theorem eval_add (xs ys : Coeffs) : eval (add xs ys) = eval xs + eval ys := by
  induction xs generalizing ys with
  | nil => simp [add, eval]
  | cons x xs ih =>
    cases ys with
    | nil => simp [add, eval]
    | cons y ys =>
      simp only [add, eval, ih, map_add, mul_add]
      abel

theorem eval_scale (c : R8) (xs : Coeffs) : eval (scale c xs) = PowerSeries.C c * eval xs := by
  induction xs with
  | nil => simp [scale, eval]
  | cons x xs ih =>
    change PowerSeries.C (c * x) + t8 * eval (scale c xs) =
      PowerSeries.C c * (PowerSeries.C x + t8 * eval xs)
    rw [ih, map_mul]
    ring

theorem eval_mul (xs ys : Coeffs) : eval (mul xs ys) = eval xs * eval ys := by
  induction xs with
  | nil => simp [mul, eval]
  | cons x xs ih =>
    simp only [mul, eval_add, eval_scale, eval, map_zero, zero_add, ih]
    ring

theorem eval_xp (n : ℕ) : eval (xp n) = t8^n := by
  induction n with
  | zero => simp [xp, eval]
  | succ n ih =>
    simp only [xp, List.replicate_succ, List.cons_append, eval, map_zero, zero_add]
    rw [show eval (List.replicate n 0 ++ [1]) = t8^n from ih, pow_succ']

theorem eval_eq_zero (xs : Coeffs) (h : xs.all (· == 0) = true) : eval xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [eval, h.1, ih h.2]

theorem eval_dvd (n : ℕ) (xs : Coeffs) (h : (xs.take n).all (· == 0) = true) :
    t8^n ∣ eval xs := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp [eval]
    | cons x xs =>
      simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simpa only [eval, h.1, map_zero, zero_add, pow_succ'] using
        mul_dvd_mul_left t8 (ih xs h.2)


def sub (xs ys : Coeffs) : Coeffs := add xs (scale (-1) ys)

def pow (xs : Coeffs) : ℕ → Coeffs
  | 0 => [1]
  | n+1 => mul (pow xs n) xs

@[simp] theorem eval_one : eval [1] = 1 := by simp [eval]

theorem eval_sub (xs ys : Coeffs) : eval (sub xs ys) = eval xs - eval ys := by
  simp [sub, eval_add, eval_scale, sub_eq_add_neg]

theorem eval_pow (xs : Coeffs) (n : ℕ) : eval (pow xs n) = eval xs ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

theorem eval_coeff (xs : Coeffs) (n : ℕ) :
    PowerSeries.coeff n (eval xs) = xs[n]?.getD 0 := by
  induction xs generalizing n with
  | nil => simp [eval]
  | cons x xs ih =>
    cases n with
    | zero =>
      simp [eval, PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      simp [eval, ih]

end BlattnerAffine.Cubic.Dense

end
