/- GID: D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers
   generality: I
   mirror-B: D5/B/S1/Recurrence/Glampe/GlampeGeneralMultipliers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.LinearRecurrence]
   utility: none
   digest: Actual gibonacci polynomial multipliers on all nonunit torsion-ratio branches admit exact symbolic congruence classifications. -/

import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
open scoped BigOperators
def recurrence (r s : ℤ) : LinearRecurrence ℤ where
  order := 2
  coeffs := ![s,r]
def gib (a b r s : ℤ) : ℕ → ℤ := (recurrence r s).mkSol ![a,b]
@[simp] theorem gib_zero (a b r s : ℤ) : gib a b r s 0 = a := by
  exact (recurrence r s).mkSol_eq_init ![a,b] (0 : Fin 2)
@[simp] theorem gib_one (a b r s : ℤ) : gib a b r s 1 = b := by
  exact (recurrence r s).mkSol_eq_init ![a,b] (1 : Fin 2)
theorem gib_step (a b r s : ℤ) (n : ℕ) :
    gib a b r s (n+2) = r * gib a b r s (n+1) + s * gib a b r s n := by
  have h := (recurrence r s).is_sol_mkSol ![a,b] n
  change gib a b r s (n+2) =
    ∑ i : Fin 2, (![s,r] : Fin 2 → ℤ) i * gib a b r s (n+i.val) at h
  rw [Fin.sum_univ_two] at h
  simpa [add_comm] using h
def Admits (K : Type*) [Field K] [CharZero K] (a b r s : ℤ) (k : ℕ) : Prop :=
  ∃ (c : Fin (k+1) → K) (mask : Fin (k+1) → Bool), ∀ n : ℕ,
    (gib a b r s (k*n) : K) =
      ∑ i, c i * (if mask i then (-1 : K)^n else 1) * (gib a b r s n : K)^i.val
theorem gib_shift_lift (a b r s M : ℤ) (L : ℕ)
    (h0 : gib a b r s L = M*a) (h1 : gib a b r s (1+L) = M*b) :
    ∀ n : ℕ, gib a b r s (n+L) = M * gib a b r s n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more n hn hn1 =>
    rw [show n + 2 + L = (n+L)+2 by omega, gib_step, gib_step]
    rw [show n+L+1 = n+1+L by omega, hn1, hn]
    ring
theorem gib_shift_mul (a b r s M : ℤ) (L : ℕ)
    (h : ∀ n : ℕ, gib a b r s (n+L) = M*gib a b r s n) (n j : ℕ) :
    gib a b r s (n+L*j) = M^j * gib a b r s n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih, pow_succ]
    ring
theorem gib_even_nonzero (a b r s : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (hr : r ≠ 0) :
    ∃ n : ℕ, n < 4 ∧ Even n ∧ gib a b r s n ≠ 0 := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (fun h => h ha)
    refine ⟨2, by decide, by decide, ?_⟩
    rw [show (2:ℕ)=0+2 by decide, gib_step]
    simp [ha, hr, hb]
  · exact ⟨0, by decide, by decide, by simpa using ha⟩
theorem gib_odd_nonzero (a b r s : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    ∃ n : ℕ, n < 4 ∧ Odd n ∧ gib a b r s n ≠ 0 := by
  by_cases hb : b = 0
  · have ha : a ≠ 0 := hab.resolve_right (fun h => h hb)
    refine ⟨3, by decide, by decide, ?_⟩
    rw [show (3:ℕ)=1+2 by decide, gib_step, show (1:ℕ)+1=0+2 by decide, gib_step]
    simp [hb,hr,hs,ha]
  · exact ⟨1, by decide, by decide, by simpa using hb⟩
private noncomputable def maskPoly {K : Type*} [Field K] (k n : ℕ)
    (c : Fin (k+1) → K) (mask : Fin (k+1) → Bool) : Polynomial K :=
  ∑ i, Polynomial.C (c i * (if mask i then (-1 : K)^n else 1)) * Polynomial.X^i.val
private theorem maskPoly_eval {K : Type*} [Field K] (k n : ℕ)
    (c : Fin (k+1) → K) (mask : Fin (k+1) → Bool) (x : K) :
    (maskPoly k n c mask).eval x =
      ∑ i, c i * (if mask i then (-1 : K)^n else 1) * x^i.val := by
  simp [maskPoly, Polynomial.eval_finsetSum]
private theorem maskPoly_coeff {K : Type*} [Field K] (k n : ℕ)
    (c : Fin (k+1) → K) (mask : Fin (k+1) → Bool) :
    (maskPoly k n c mask).coeff k = c (Fin.last k) *
      (if mask (Fin.last k) then (-1 : K)^n else 1) := by
  unfold maskPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (Fin.last k)]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro i _ hi
    have hi' : i.val ≠ k := by
      intro he
      apply hi
      apply Fin.ext
      simpa using he
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hi']
  · simp
private theorem maskPoly_shift {K : Type*} [Field K] (k n L j : ℕ)
    (c : Fin (k+1) → K) (mask : Fin (k+1) → Bool) (hL : Even L) :
    maskPoly k (n+L*j) c mask = maskPoly k n c mask := by
  have hE : Even (L*j) := hL.mul_right j
  simp [maskPoly, pow_add, hE.neg_one_pow]
private theorem maskPoly_of_nonzero {K : Type*} [Field K] [CharZero K]
    (a b r s M : ℤ) (k L n : ℕ) (hM : 2 ≤ M.natAbs) (hL : Even L)
    (hshift : ∀ n : ℕ, gib a b r s (n+L) = M*gib a b r s n)
    (c : Fin (k+1) → K) (mask : Fin (k+1) → Bool)
    (H : ∀ n : ℕ, (gib a b r s (k*n) : K) =
       ∑ i, c i * (if mask i then (-1 : K)^n else 1) * (gib a b r s n : K)^i.val)
    (hn : gib a b r s n ≠ 0) :
    maskPoly k n c mask =
      Polynomial.C ((gib a b r s (k*n) : K)/(gib a b r s n : K)^k) * Polynomial.X^k := by
  have hnK : (gib a b r s n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem
    (f := fun j : ℕ => (M : K)^j * (gib a b r s n : K))
  · intro i j hij
    have hj : (M : K)^i = (M : K)^j := mul_right_cancel₀ hnK hij
    apply Int.pow_right_injective hM
    exact Int.cast_injective (show ((M^i : ℤ) : K) = ((M^j : ℤ) : K) from by rw [Int.cast_pow, Int.cast_pow]; exact hj)
  · intro j
    have H' := H (n+L*j)
    rw [← maskPoly_eval k (n+L*j) c mask, maskPoly_shift k n L j c mask hL] at H'
    rw [gib_shift_mul a b r s M L hshift n j, Int.cast_mul, Int.cast_pow] at H'
    rw [show k*(n+L*j) = k*n+L*(k*j) by ring,
      gib_shift_mul a b r s M L hshift (k*n) (k*j), Int.cast_mul, Int.cast_pow] at H'
    change (maskPoly k n c mask).eval ((M:K)^j * (gib a b r s n : K)) =
       (Polynomial.C _ * Polynomial.X^k).eval _
    rw [← H']
    simp [mul_pow, ← pow_mul, Nat.mul_comm k j, div_mul_eq_mul_div]
    rw [show (gib a b r s (k*n) : K) * ((M:K)^(j*k) * (gib a b r s n : K)^k) = ((M:K)^(j*k) * (gib a b r s (k*n) : K)) * (gib a b r s n : K)^k by ring, mul_div_cancel_right₀ _ (pow_ne_zero _ hnK)]

/-- The literal two-parity monomial condition, at every index. -/
def MonomialPattern (K : Type*) [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) : Prop :=
  ∃ C₀ C₁ : K, (C₁ = C₀ ∨ C₁ = -C₀) ∧
    ∀ n : ℕ, (gib a b r s (k*n) : K) =
      (if Even n then C₀ else C₁) * (gib a b r s n : K)^k
theorem monomialPattern_admits {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (H : MonomialPattern K a b r s k) :
    Admits K a b r s k := by
  rcases H with ⟨C₀,C₁,hC,h⟩
  rcases hC with he | he
  · refine ⟨fun i => if i = Fin.last k then C₀ else 0, fun _ => false, ?_⟩
    intro n
    rw [h, he, Finset.sum_eq_single (Fin.last k)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  · refine ⟨fun i => if i = Fin.last k then C₀ else 0, fun _ => true, ?_⟩
    intro n
    rw [h, he, Finset.sum_eq_single (Fin.last k)]
    · by_cases hn : Even n
      · simp [hn, hn.neg_one_pow]
      · have ho : Odd n := Nat.not_even_iff_odd.mp hn
        simp [hn, ho.neg_one_pow]
    · intro i _ hi; simp [hi]
    · simp
theorem admits_monomial_of_scaling {K : Type*} [Field K] [CharZero K]
    (a b r s M : ℤ) (k L : ℕ) (hM : 2 ≤ M.natAbs) (hL : Even L)
    (hab : a ≠ 0 ∨ b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hshift : ∀ n : ℕ, gib a b r s (n+L) = M*gib a b r s n)
    (H : Admits K a b r s k) :
    MonomialPattern K a b r s k := by
  obtain ⟨n₀,_,hE,h₀⟩ := gib_even_nonzero a b r s hab hr
  obtain ⟨n₁,_,hO,h₁⟩ := gib_odd_nonzero a b r s hab hr hs
  obtain ⟨c,mask,H⟩ := H
  let C₀ : K := (gib a b r s (k*n₀) : K)/(gib a b r s n₀ : K)^k
  let C₁ : K := (gib a b r s (k*n₁) : K)/(gib a b r s n₁ : K)^k
  have hP₀ : maskPoly k n₀ c mask = Polynomial.C C₀ * Polynomial.X^k :=
    maskPoly_of_nonzero a b r s M k L n₀ hM hL hshift c mask H h₀
  have hP₁ : maskPoly k n₁ c mask = Polynomial.C C₁ * Polynomial.X^k :=
    maskPoly_of_nonzero a b r s M k L n₁ hM hL hshift c mask H h₁
  have hc₀ := congrArg (fun p : Polynomial K => p.coeff k) hP₀
  have hc₁ := congrArg (fun p : Polynomial K => p.coeff k) hP₁
  simp [maskPoly_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hE.neg_one_pow] at hc₀
  simp [maskPoly_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hO.neg_one_pow] at hc₁
  refine ⟨C₀,C₁,?_,?_⟩
  · by_cases hbit : mask (Fin.last k)
    · right
      simpa [hbit, hc₀] using hc₁.symm
    · left
      simpa [hbit, hc₀] using hc₁.symm
  · intro n
    have hN := H n
    rw [← maskPoly_eval k n c mask] at hN
    by_cases he : Even n
    · have hp : maskPoly k n c mask = maskPoly k n₀ c mask := by
        simp [maskPoly, he.neg_one_pow, hE.neg_one_pow]
      rw [hp,hP₀] at hN
      simpa [he] using hN
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hp : maskPoly k n c mask = maskPoly k n₁ c mask := by
        simp [maskPoly, ho.neg_one_pow, hO.neg_one_pow]
      rw [hp,hP₁] at hN
      simpa [he] using hN

/-- Actual gibonacci scaling forces the full Eq.10 polynomial to be monomial
on each parity, and these parity monomials suffice. -/
theorem admits_iff_monomial_of_scaling {K : Type*} [Field K] [CharZero K]
    (a b r s M : ℤ) (k L : ℕ) (hM : 2 ≤ M.natAbs) (hL : Even L)
    (hab : a ≠ 0 ∨ b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hshift : ∀ n : ℕ, gib a b r s (n+L) = M*gib a b r s n) :
    Admits K a b r s k ↔ MonomialPattern K a b r s k :=
  ⟨admits_monomial_of_scaling a b r s M k L hM hL hab hr hs hshift,
    monomialPattern_admits a b r s k⟩
theorem torsion_three_half_shift (a b r C : ℤ) (hR : r^2 = C) (n : ℕ) :
    gib a b r (-C) (n+3) = -r*C*gib a b r (-C) n := by
  have h₂ := gib_step a b r (-C) n
  have h₃ := gib_step a b r (-C) (n+1)
  rw [show n+1+2 = n+3 by omega, show n+1+1=n+2 by omega] at h₃
  linear_combination h₃ + r*h₂ + gib a b r (-C) (n+1)*hR
theorem torsion_four_half_shift (a b r C : ℤ) (hR : r^2 = 2*C) (n : ℕ) :
    gib a b r (-C) (n+4) = -(C^2)*gib a b r (-C) n := by
  have h₂ := gib_step a b r (-C) n
  have h₃ := gib_step a b r (-C) (n+1)
  have h₄ := gib_step a b r (-C) (n+2)
  rw [show n+1+2 = n+3 by omega, show n+1+1=n+2 by omega] at h₃
  rw [show n+2+2 = n+4 by omega, show n+2+1=n+3 by omega] at h₄
  linear_combination h₄ + r*h₃ + (r^2-C)*h₂ +
    (r*gib a b r (-C) (n+1)-C*gib a b r (-C) n)*hR
theorem torsion_six_half_shift (a b r C : ℤ) (hR : r^2 = 3*C) (n : ℕ) :
    gib a b r (-C) (n+6) = -(C^3)*gib a b r (-C) n := by
  have h₂ := gib_step a b r (-C) n
  have h₃ := gib_step a b r (-C) (n+1)
  have h₄ := gib_step a b r (-C) (n+2)
  have h₅ := gib_step a b r (-C) (n+3)
  have h₆ := gib_step a b r (-C) (n+4)
  rw [show n+1+2 = n+3 by omega, show n+1+1=n+2 by omega] at h₃
  rw [show n+2+2 = n+4 by omega, show n+2+1=n+3 by omega] at h₄
  rw [show n+3+2 = n+5 by omega, show n+3+1=n+4 by omega] at h₅
  rw [show n+4+2 = n+6 by omega, show n+4+1=n+5 by omega] at h₆
  linear_combination h₆ + r*h₅ + (r^2-C)*h₄ + (r^3-2*r*C)*h₃ +
    (r^4-3*r^2*C+C^2)*h₂ +
    (r*(r^2-C)*gib a b r (-C) (n+1)-C*r^2*gib a b r (-C) n)*hR
theorem torsion_three_shift (a b r C : ℤ) (hR : r^2 = C) (n : ℕ) :
    gib a b r (-C) (n+6) = C^3*gib a b r (-C) n := by
  rw [show n+6=(n+3)+3 by omega, torsion_three_half_shift a b r C hR,
    torsion_three_half_shift a b r C hR]
  linear_combination C^2*gib a b r (-C) n*hR
theorem torsion_four_shift (a b r C : ℤ) (hR : r^2 = 2*C) (n : ℕ) :
    gib a b r (-C) (n+8) = C^4*gib a b r (-C) n := by
  rw [show n+8=(n+4)+4 by omega, torsion_four_half_shift a b r C hR,
    torsion_four_half_shift a b r C hR]
  ring
theorem torsion_six_shift (a b r C : ℤ) (hR : r^2 = 3*C) (n : ℕ) :
    gib a b r (-C) (n+12) = C^6*gib a b r (-C) n := by
  rw [show n+12=(n+6)+6 by omega, torsion_six_half_shift a b r C hR,
    torsion_six_half_shift a b r C hR]
  ring

/-- The genuinely finite two-parity test for a scaling recurrence. -/
def FinitePattern (K : Type*) [Field K] [CharZero K]
    (a b r s : ℤ) (k L : ℕ) : Prop :=
  ∃ C₀ C₁ : K, (C₁ = C₀ ∨ C₁ = -C₀) ∧
    ∀ n : ℕ, n < L → (gib a b r s (k*n) : K) =
      (if Even n then C₀ else C₁) * (gib a b r s n : K)^k
theorem monomialPattern_iff_finitePattern {K : Type*} [Field K] [CharZero K]
    (a b r s M : ℤ) (k L : ℕ) (hL : Even L) (hpos : 0 < L)
    (hshift : ∀ n : ℕ, gib a b r s (n+L) = M*gib a b r s n) :
    MonomialPattern K a b r s k ↔ FinitePattern K a b r s k L := by
  constructor
  · rintro ⟨C₀,C₁,hC,h⟩
    exact ⟨C₀,C₁,hC,fun n _ => h n⟩
  · rintro ⟨C₀,C₁,hC,h⟩
    refine ⟨C₀,C₁,hC,?_⟩
    intro n
    let j := n % L
    let t := n / L
    have hnt : n = j+L*t := (Nat.mod_add_div n L).symm
    have hj : j < L := Nat.mod_lt n hpos
    have he : Even (j+L*t) ↔ Even j := by simp [Nat.even_add, hL.mul_right t]
    have hval := h j hj
    rw [hnt, show k*(j+L*t)=k*j+L*(k*t) by ring,
        gib_shift_mul a b r s M L hshift (k*j) (k*t),
        gib_shift_mul a b r s M L hshift j t,
        Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_pow,
        if_congr he rfl rfl, hval, mul_pow, ← pow_mul, Nat.mul_comm t k]
    ring
private theorem natAbs_power_ge_two (C : ℤ) (hC : 2 ≤ C) (q : ℕ) (hq : 0 < q) :
    2 ≤ (C^q).natAbs := by
  have hCA := (show C ≤ (C.natAbs : ℤ) from Int.le_natAbs)
  have hcN : 2 ≤ C.natAbs := by omega
  rw [Int.natAbs_pow]
  exact hcN.trans (Nat.le_pow hq)
theorem admits_torsion_three_iff_finite {K : Type*} [Field K] [CharZero K]
    (a b r C : ℤ) (k : ℕ) (hC : 2 ≤ C) (hR : r^2 = C) (hab : a ≠ 0 ∨ b ≠ 0) :
    Admits K a b r (-C) k ↔ FinitePattern K a b r (-C) k 6 := by
  have hr : r ≠ 0 := by intro h; simp [h] at hR; omega
  have hs : -C ≠ 0 := by omega
  exact (admits_iff_monomial_of_scaling a b r (-C) (C^3) k 6
    (natAbs_power_ge_two C hC 3 (by decide)) (by decide) hab hr hs
    (torsion_three_shift a b r C hR)).trans
      (monomialPattern_iff_finitePattern a b r (-C) (C^3) k 6 (by decide) (by decide)
        (torsion_three_shift a b r C hR))
theorem admits_torsion_four_iff_finite {K : Type*} [Field K] [CharZero K]
    (a b r C : ℤ) (k : ℕ) (hC : 2 ≤ C) (hR : r^2 = 2*C) (hab : a ≠ 0 ∨ b ≠ 0) :
    Admits K a b r (-C) k ↔ FinitePattern K a b r (-C) k 8 := by
  have hr : r ≠ 0 := by intro h; simp [h] at hR; omega
  have hs : -C ≠ 0 := by omega
  exact (admits_iff_monomial_of_scaling a b r (-C) (C^4) k 8
    (natAbs_power_ge_two C hC 4 (by decide)) (by decide) hab hr hs
    (torsion_four_shift a b r C hR)).trans
      (monomialPattern_iff_finitePattern a b r (-C) (C^4) k 8 (by decide) (by decide)
        (torsion_four_shift a b r C hR))
theorem admits_torsion_six_iff_finite {K : Type*} [Field K] [CharZero K]
    (a b r C : ℤ) (k : ℕ) (hC : 2 ≤ C) (hR : r^2 = 3*C) (hab : a ≠ 0 ∨ b ≠ 0) :
    Admits K a b r (-C) k ↔ FinitePattern K a b r (-C) k 12 := by
  have hr : r ≠ 0 := by intro h; simp [h] at hR; omega
  have hs : -C ≠ 0 := by omega
  exact (admits_iff_monomial_of_scaling a b r (-C) (C^6) k 12
    (natAbs_power_ge_two C hC 6 (by decide)) (by decide) hab hr hs
    (torsion_six_shift a b r C hR)).trans
      (monomialPattern_iff_finitePattern a b r (-C) (C^6) k 12 (by decide) (by decide)
        (torsion_six_shift a b r C hR))
set_option maxHeartbeats 1000000 in
/-- A finite-image positive power orbit can only be at its fixed point. -/
theorem finite_power_fixed (f : ℕ → ℚ) (c : ℚ) (L k : ℕ)
    (hL : 0 < L) (hk : 2 ≤ k) (hc : 0 < c)
    (hnonneg : ∀ n, 0 ≤ f n)
    (hper : ∀ n, f (n%L) = f n)
    (hpow : ∀ n, f (k*n) = c * (f n)^k) (n : ℕ) (_hn : 0 < f n) :
    f n = c * (f n)^k := by
  let u : ℕ → ℚ := fun i => f (k^i*n)
  have u0 : u 0 = f n := by simp [u]
  have uS (i : ℕ) : u (i+1) = c * (u i)^k := by
    simp only [u]
    rw [pow_succ, show k^i*k*n = k*(k^i*n) by ring, hpow]
  have uN (i : ℕ) : 0 ≤ u i := hnonneg _
  have notinj : ¬ Function.Injective u := by
    intro hi
    let v : ℕ → Fin L := fun i => ⟨k^i*n%L, Nat.mod_lt _ hL⟩
    apply not_injective_infinite_finite v
    intro a b hab
    apply hi
    have he : k^a*n%L = k^b*n%L := congrArg Fin.val hab
    change f (k^a*n) = f (k^b*n)
    rw [←hper (k^a*n), ←hper (k^b*n), he]
  by_contra h
  have hinit : u 0 ≠ u 1 := by rw [uS,u0]; exact h
  rcases lt_or_gt_of_ne hinit with hl | hg
  · apply notinj
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro i
    induction i with
    | zero => exact hl
    | succ i ih =>
      calc
        u (i+1) = c*(u i)^k := uS i
        _ < c*(u (i+1))^k := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ih (uN i) (n:=k) (by omega)) hc
        _ = u (i+1+1) := (uS (i+1)).symm
  · apply notinj
    apply StrictAnti.injective
    apply strictAnti_nat_of_succ_lt
    intro i
    induction i with
    | zero => exact hg
    | succ i ih =>
      calc
        u (i+1+1) = c*(u (i+1))^k := uS (i+1)
        _ < c*(u i)^k := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ih (uN (i+1)) (n:=k) (by omega)) hc
        _ = u (i+1) := (uS i).symm
theorem equal_positive_of_power_fixed (x y c : ℚ) (k : ℕ)
    (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) (hk : 2 ≤ k)
    (hxF : x = c*x^k) (hyF : y = c*y^k) : x = y := by
  have hx1 : c*x^(k-1) = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hx)
    rw [show x*(c*x^(k-1)) = c*x^k by
      calc
        x*(c*x^(k-1)) = c*(x^(k-1)*x) := by ring
        _ = c*x^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)], mul_one]
    exact hxF.symm
  have hy1 : c*y^(k-1) = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hy)
    rw [show y*(c*y^(k-1)) = c*y^k by
      calc
        y*(c*y^(k-1)) = c*(y^(k-1)*y) := by ring
        _ = c*y^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)], mul_one]
    exact hyF.symm
  have hxy : x^(k-1) = y^(k-1) := mul_left_cancel₀ (ne_of_gt hc) (hx1.trans hy1.symm)
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h (le_of_lt hx) (n:=k-1) (by omega))) hxy)
  · exact h
  · exact False.elim ((ne_of_lt (pow_lt_pow_left₀ h (le_of_lt hy) (n:=k-1) (by omega))) hxy.symm)
def sqNorm (a b r C : ℤ) (n : ℕ) : ℚ :=
  (gib a b r (-C) n : ℚ)^2 / (C : ℚ)^n
theorem sqNorm_nonneg (a b r C : ℤ) (hC : 0 < C) (n : ℕ) :
    0 ≤ sqNorm a b r C n := by
  unfold sqNorm
  exact div_nonneg (sq_nonneg _) (pow_nonneg (by exact_mod_cast le_of_lt hC) _)
theorem sqNorm_pos (a b r C : ℤ) (hC : 0 < C) (n : ℕ) (h : gib a b r (-C) n ≠ 0) :
    0 < sqNorm a b r C n := by
  unfold sqNorm
  exact div_pos (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr h)) (pow_pos (by exact_mod_cast hC) _)
theorem sqNorm_period (a b r C : ℤ) (q : ℕ) (hC : 0 < C) (_hq : 0 < q)
    (hshift : ∀ n : ℕ, gib a b r (-C) (n+2*q) = C^q*gib a b r (-C) n)
    (n : ℕ) : sqNorm a b r C (n%(2*q)) = sqNorm a b r C n := by
  let L := 2*q
  let j := n%L
  let t := n/L
  have hn : n = j+L*t := (Nat.mod_add_div n L).symm
  have hCq : (C : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hC
  change sqNorm a b r C j = sqNorm a b r C n
  rw [hn]
  unfold sqNorm
  rw [gib_shift_mul a b r (-C) (C^q) L hshift j t,
    Int.cast_mul, Int.cast_pow, Int.cast_pow, mul_pow, pow_add, ←pow_mul, ←pow_mul]
  change (gib a b r (-C) j : ℚ)^2 / (C:ℚ)^j =
    (C:ℚ)^(q*(t*2)) * (gib a b r (-C) j : ℚ)^2 / ((C:ℚ)^j * (C:ℚ)^(L*t))
  rw [show q*(t*2) = L*t by dsimp [L]; ring]
  field_simp
theorem sqNorm_power (a b r C : ℤ) (k : ℕ) (_hC : 0 < C)
    (C₀ C₁ : ℚ) (hC01 : C₁ = C₀ ∨ C₁ = -C₀)
    (H : ∀ n : ℕ, (gib a b r (-C) (k*n) : ℚ) =
      (if Even n then C₀ else C₁) * (gib a b r (-C) n : ℚ)^k) (n : ℕ) :
    sqNorm a b r C (k*n) = C₀^2 * (sqNorm a b r C n)^k := by
  have hp : (if Even n then C₀ else C₁)^2 = C₀^2 := by
    rcases hC01 with h|h <;> by_cases he : Even n <;> simp [he,h]
  unfold sqNorm
  rw [H n, mul_pow, hp, div_pow, ←pow_mul, ←pow_mul, ←pow_mul, Nat.mul_comm 2 k, Nat.mul_comm n k]
  rw [mul_div_assoc]
theorem sqNorm_positive_equal_of_monomial (a b r C : ℤ) (q k : ℕ)
    (hC : 0 < C) (hq : 0 < q) (hk : 2≤ k)
    (hshift : ∀ n : ℕ, gib a b r (-C) (n+2*q) = C^q*gib a b r (-C) n)
    (C₀ C₁ : ℚ) (hnz : C₀ ≠ 0) (hC01 : C₁ = C₀ ∨ C₁ = -C₀)
    (H : ∀ n : ℕ, (gib a b r (-C) (k*n) : ℚ) =
      (if Even n then C₀ else C₁) * (gib a b r (-C) n : ℚ)^k)
    (i j : ℕ) (hi : gib a b r (-C) i ≠ 0) (hj : gib a b r (-C) j ≠ 0) :
    sqNorm a b r C i = sqNorm a b r C j := by
  let f := sqNorm a b r C
  have hiF : 0 < f i := sqNorm_pos a b r C hC i hi
  have hjF : 0 < f j := sqNorm_pos a b r C hC j hj
  have hc : 0 < C₀^2 := sq_pos_of_ne_zero hnz
  have fixed (n : ℕ) (hn : 0 < f n) := finite_power_fixed f (C₀^2) (2*q) k
    (by omega) hk hc (sqNorm_nonneg a b r C hC)
    (sqNorm_period a b r C q hC hq hshift)
    (sqNorm_power a b r C k hC C₀ C₁ hC01 H) n hn
  exact equal_positive_of_power_fixed _ _ _ k hiF hjF hc hk (fixed i hiF) (fixed j hjF)
theorem norm_cross (a b r C : ℤ) (hC : 0 < C) (i j : ℕ)
    (h : sqNorm a b r C i = sqNorm a b r C j) :
    gib a b r (-C) i^2 * C^j = gib a b r (-C) j^2 * C^i := by
  have hc : (C:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hC
  unfold sqNorm at h
  have he := (div_eq_div_iff (pow_ne_zero i hc) (pow_ne_zero j hc)).mp h
  exact_mod_cast he
theorem gib_two (a b r C : ℤ) : gib a b r (-C) 2 = r*b-C*a := by
  rw [show (2:ℕ)=0+2 by decide, gib_step]
  simp
  ring
theorem gib_three (a b r C : ℤ) :
    gib a b r (-C) 3 = (r^2-C)*b-r*C*a := by
  rw [show (3:ℕ)=1+2 by decide, gib_step, show (1:ℕ)+1=2 by decide, gib_two]
  simp
  ring
theorem unequal_nonunit_norm_four_six (a b r C d : ℤ) (hC : 0 < C)
    (hd : d = 2 ∨ d = 3) (hR : r^2 = d*C) (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ (∀ i j : ℕ, gib a b r (-C) i ≠ 0 → gib a b r (-C) j ≠ 0 →
        sqNorm a b r C i = sqNorm a b r C j) := by
  intro H
  have hr : r ≠ 0 := by
    intro hz
    rcases hd with hd|hd <;> simp [hz,hd] at hR <;> omega
  have hc : C ≠ 0 := ne_of_gt hC
  have hdc : d ≠ 1 := by omega
  have hdc4 : d ≠ 4 := by omega
  by_cases ha : a=0
  · have hb : b ≠ 0 := hab.resolve_left (fun h => h ha)
    have h₂ : gib a b r (-C) 2 ≠ 0 := by
      rw [gib_two,ha]; simp [hr,hb]
    have h := norm_cross a b r C hC 1 2 (H 1 2 (by simpa using hb) h₂)
    rw [gib_one,gib_two,ha] at h
    have he : (d-1)*(C^2*b^2)=0 := by
      linear_combination -h - C*b^2*hR
    exact (mul_ne_zero (sub_ne_zero.mpr hdc) (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hb))) he
  · by_cases hb : b=0
    · have h₂ : gib a b r (-C) 2 ≠ 0 := by rw [gib_two,hb]; simp [hc,ha]
      have h₃ : gib a b r (-C) 3 ≠ 0 := by rw [gib_three,hb]; simp [hr,hc,ha]
      have h := norm_cross a b r C hC 2 3 (H 2 3 h₂ h₃)
      rw [gib_two,gib_three,hb] at h
      have he : (d-1)*(C^5*a^2)=0 := by
        linear_combination -h - C^4*a^2*hR
      exact (mul_ne_zero (sub_ne_zero.mpr hdc) (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ha))) he
    · have h₀₁ := norm_cross a b r C hC 0 1 (H 0 1 (by simpa using ha) (by simpa using hb))
      simp at h₀₁
      have hprod : (r*b)^2 = d*C^2*a^2 := by
        rw [mul_pow,hR,← h₀₁]
        ring
      by_cases hz : gib a b r (-C) 2 = 0
      · rw [gib_two] at hz
        have hsq : (r*b)^2 = (C*a)^2 := congrArg (fun z : ℤ => z^2) (sub_eq_zero.mp hz)
        have he : (d-1)*(C^2*a^2)=0 := by linear_combination -hprod + hsq
        exact (mul_ne_zero (sub_ne_zero.mpr hdc) (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ha))) he
      · have h₀₂ := norm_cross a b r C hC 0 2 (H 0 2 (by simpa using ha) hz)
        simp [gib_two] at h₀₂
        have hsq : (r*b-C*a)^2 = (C*a)^2 := by linear_combination -h₀₂
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1|h2
        · have hh : r*b = 2*C*a := by linear_combination h1
          have hh2 := congrArg (fun z : ℤ => z^2) hh
          have he : (d-4)*(C^2*a^2)=0 := by linear_combination -hprod + hh2
          exact (mul_ne_zero (sub_ne_zero.mpr hdc4) (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ha))) he
        · have hh : r*b=0 := by linear_combination h2
          exact (mul_ne_zero hr hb) hh
theorem equal_nonunit_norm_three_seed_rays (a b r C : ℤ) (hC : 0 < C)
    (hR : r^2 = C)
    (H : ∀ i j : ℕ, gib a b r (-C) i ≠ 0 → gib a b r (-C) j ≠ 0 →
        sqNorm a b r C i = sqNorm a b r C j) :
    a=0 ∨ b=0 ∨ b=r*a := by
  by_cases ha : a=0
  · exact Or.inl ha
  by_cases hb : b=0
  · exact Or.inr (Or.inl hb)
  have h₀₁ := norm_cross a b r C hC 0 1 (H 0 1 (by simpa using ha) (by simpa using hb))
  simp at h₀₁
  have hsq : b^2 = (r*a)^2 := by rw [mul_pow,hR,←h₀₁]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact Or.inr (Or.inr h)
  · have hc : C ≠ 0 := ne_of_gt hC
    have h₂ : gib a b r (-C) 2 = -2*C*a := by
      rw [gib_two,h]
      linear_combination -a*hR
    have hz : gib a b r (-C) 2 ≠ 0 := by rw [h₂]; simp [hc,ha]
    have h₀₂ := norm_cross a b r C hC 0 2 (H 0 2 (by simpa using ha) hz)
    simp [h₂] at h₀₂
    have he : 3*(C^2*a^2)=0 := by linear_combination -h₀₂
    exact False.elim ((mul_ne_zero (by decide) (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ ha))) he)
theorem zero_iff_mod_of_shift (b r C M : ℤ) (q : ℕ) (hq : 0 < q) (hM : M ≠ 0)
    (hshift : ∀ n, gib 0 b r (-C) (n+q) = M*gib 0 b r (-C) n)
    (hres : ∀ n : ℕ, n < q → (gib 0 b r (-C) n = 0 ↔ n=0)) (n : ℕ) :
    gib 0 b r (-C) n = 0 ↔ q ∣ n := by
  let j := n%q
  let t := n/q
  have hnt : n=j+q*t := (Nat.mod_add_div n q).symm
  have hj : j<q := Nat.mod_lt n hq
  have hv : gib 0 b r (-C) n = M^t*gib 0 b r (-C) j := by
    rw [show n = j+q*t from hnt, gib_shift_mul 0 b r (-C) M q hshift]
  rw [hv, mul_eq_zero, or_iff_right (pow_ne_zero _ hM), hres j hj]
  exact Nat.dvd_iff_mod_eq_zero.symm
theorem zero_torsion_three_iff (b r C : ℤ) (hC : 0 < C) (hR : r^2=C) (hb : b≠0) (n : ℕ) :
    gib 0 b r (-C) n = 0 ↔ 3 ∣ n := by
  have hr : r≠0 := by intro h; simp [h] at hR; omega
  have hc : C≠0 := ne_of_gt hC
  apply zero_iff_mod_of_shift b r C (-r*C) 3 (by decide) (by simp [hr,hc])
    (torsion_three_half_shift 0 b r C hR)
  intro j hj
  interval_cases j <;> simp [hb,hr,gib_two]
theorem zero_torsion_four_iff (b r C : ℤ) (hC : 0 < C) (hR : r^2=2*C) (hb : b≠0) (n : ℕ) :
    gib 0 b r (-C) n = 0 ↔ 4 ∣ n := by
  have hr : r≠0 := by intro h; simp [h] at hR; omega
  have hc : C≠0 := ne_of_gt hC
  apply zero_iff_mod_of_shift b r C (-(C^2)) 4 (by decide) (by simp [hc])
    (torsion_four_half_shift 0 b r C hR)
  intro j hj
  have hg₃ : gib 0 b r (-C) 3 = C*b := by rw [gib_three,hR]; ring
  interval_cases j <;> simp [hb,hr,hc,gib_two,hg₃]
theorem gib_four (a b r C : ℤ) : gib a b r (-C) 4 =
    (r^3-2*r*C)*b+(C^2-r^2*C)*a := by
  rw [show (4:ℕ)=2+2 by decide,gib_step,show (2:ℕ)+1=3 by decide,gib_three,gib_two]
  ring
theorem gib_five (a b r C : ℤ) : gib a b r (-C) 5 =
    (r^4-3*r^2*C+C^2)*b+(2*r*C^2-r^3*C)*a := by
  rw [show (5:ℕ)=3+2 by decide,gib_step,show (3:ℕ)+1=4 by decide,gib_four,gib_three]
  ring
theorem zero_torsion_six_iff (b r C : ℤ) (hC : 0 < C) (hR : r^2=3*C) (hb : b≠0) (n : ℕ) :
    gib 0 b r (-C) n = 0 ↔ 6 ∣ n := by
  have hr : r≠0 := by intro h; simp [h] at hR; omega
  have hc : C≠0 := ne_of_gt hC
  apply zero_iff_mod_of_shift b r C (-(C^3)) 6 (by decide) (by simp [hc])
    (torsion_six_half_shift 0 b r C hR)
  intro j hj
  have hg₃ : gib 0 b r (-C) 3 = 2*C*b := by rw [gib_three,hR]; ring
  have hg₄ : gib 0 b r (-C) 4 = r*C*b := by
    rw [gib_four]; linear_combination r*b*hR
  have hg₅ : gib 0 b r (-C) 5 = C^2*b := by
    rw [gib_five]; linear_combination ((r^2)*b)*hR
  interval_cases j <;> simp [hb,hr,hc,gib_two,hg₃,hg₄,hg₅]
private theorem rat_cast_int_pow {K : Type*} [Field K] [CharZero K] (z : ℤ) (n : ℕ) :
    (((z:ℚ)^n : ℚ) : K) = (z:K)^n := by
  change (Rat.castHom K) ((z:ℚ)^n) = _
  rw [map_pow]
  change ((z:ℚ):K)^n = _
  rw [Rat.cast_intCast]
theorem monomialPattern_rat_of_field {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (hab : a≠0 ∨ b≠0) (hr : r≠0) (hs : s≠0)
    (H : MonomialPattern K a b r s k) : MonomialPattern ℚ a b r s k := by
  obtain ⟨n₀,_,he,h₀⟩ := gib_even_nonzero a b r s hab hr
  obtain ⟨n₁,_,ho,h₁⟩ := gib_odd_nonzero a b r s hab hr hs
  obtain ⟨C₀,C₁,hC,H⟩ := H
  let Q₀ : ℚ := (gib a b r s (k*n₀):ℚ)/(gib a b r s n₀:ℚ)^k
  let Q₁ : ℚ := (gib a b r s (k*n₁):ℚ)/(gib a b r s n₁:ℚ)^k
  have hqc₀ : (Q₀:K)=C₀ := by
    simp only [Q₀, Rat.cast_div, Rat.cast_intCast, rat_cast_int_pow]
    apply (div_eq_iff (pow_ne_zero k (show (gib a b r s n₀:K) ≠ 0 from Int.cast_ne_zero.mpr h₀))).mpr
    simpa [he] using H n₀
  have hqc₁ : (Q₁:K)=C₁ := by
    simp only [Q₁, Rat.cast_div, Rat.cast_intCast, rat_cast_int_pow]
    apply (div_eq_iff (pow_ne_zero k (show (gib a b r s n₁:K) ≠ 0 from Int.cast_ne_zero.mpr h₁))).mpr
    simpa [Nat.not_even_iff_odd.mpr ho] using H n₁
  refine ⟨Q₀,Q₁,?_,?_⟩
  · rcases hC with h|h
    · left
      apply Rat.cast_injective (α:=K)
      rw [hqc₀,hqc₁,h]
    · right
      apply Rat.cast_injective (α:=K)
      push_cast
      rw [hqc₀,hqc₁,h]
  · intro n
    have h := H n
    apply Rat.cast_injective (α:=K)
    by_cases he' : Even n
    · simp only [ite_eq_left he'] at h ⊢
      simp only [Rat.cast_mul,Rat.cast_intCast,rat_cast_int_pow,hqc₀]
      exact h
    · simp only [ite_eq_right he'] at h ⊢
      simp only [Rat.cast_mul,Rat.cast_intCast,rat_cast_int_pow,hqc₁]
      exact h
theorem monomialPattern_field_of_rat {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (H : MonomialPattern ℚ a b r s k) : MonomialPattern K a b r s k := by
  obtain ⟨Q₀,Q₁,hQ,H⟩ := H
  refine ⟨(Q₀:K),(Q₁:K),?_,?_⟩
  · rcases hQ with h|h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro n
    have h := congrArg (fun z : ℚ => (z:K)) (H n)
    by_cases he : Even n <;> simp only [he,ite_true,ite_false,Rat.cast_mul,Rat.cast_intCast,rat_cast_int_pow] at h ⊢ <;> exact h
theorem admits_one {K : Type*} [Field K] [CharZero K] (a b r s : ℤ) :
    Admits K a b r s 1 := by
  apply monomialPattern_admits
  refine ⟨1,1,Or.inl rfl,?_⟩; intro n; simp
theorem admits_of_zero_target {K : Type*} [Field K] [CharZero K]
    (a b r s : ℤ) (k : ℕ) (h : ∀ n, gib a b r s (k*n)=0) :
    Admits K a b r s k := by
  apply monomialPattern_admits
  refine ⟨0,0,Or.inl rfl,?_⟩; intro n; simp [h]
theorem admits_torsion_four_symbolic {K : Type*} [Field K] [CharZero K]
    (a b r C : ℤ) (k : ℕ) (hC : 2 ≤ C) (hR : r^2=2*C) (hab : a≠0 ∨ b≠0) (hk : 0<k) :
    Admits K a b r (-C) k ↔ k=1 ∨ (a=0 ∧ 4 ∣ k) := by
  constructor
  · intro H
    by_cases hk1 : k=1
    · exact Or.inl hk1
    have hr : r≠0 := by intro h; simp [h] at hR; omega
    have hs : -C≠0 := by omega
    have hM : MonomialPattern K a b r (-C) k :=
      admits_monomial_of_scaling a b r (-C) (C^4) k 8
        (natAbs_power_ge_two C hC 4 (by decide)) (by decide) hab hr hs (torsion_four_shift a b r C hR) H
    obtain ⟨C₀,C₁,hC01,hm⟩ := monomialPattern_rat_of_field a b r (-C) k hab hr hs hM
    by_cases hz : C₀=0
    · have hz' : C₁=0 := by rcases hC01 with h|h <;> simp_all
      have hzero (n : ℕ) : gib a b r (-C) (k*n)=0 := by
        have h := hm n
        by_cases he : Even n <;> simp [hz,hz',he] at h <;> exact_mod_cast h
      have ha : a=0 := by simpa using hzero 0
      have hb : b≠0 := hab.resolve_left (fun h => h ha)
      right; refine ⟨ha,?_⟩
      apply (zero_torsion_four_iff b r C (by omega) hR hb k).mp
      simpa [ha] using hzero 1
    · exfalso
      apply unequal_nonunit_norm_four_six a b r C 2 (by omega) (Or.inl rfl) hR hab
      intro i j hi hj
      exact sqNorm_positive_equal_of_monomial a b r C 4 k (by omega) (by decide) (by omega)
        (by simpa using torsion_four_shift a b r C hR) C₀ C₁ hz hC01 hm i j hi hj
  · rintro (rfl|⟨rfl,hdiv⟩)
    · exact admits_one _ _ _ _
    · have hb : b≠0 := hab.resolve_left (by simp)
      apply admits_of_zero_target
      intro n
      exact (zero_torsion_four_iff b r C (by omega) hR hb (k*n)).mpr (dvd_mul_of_dvd_left hdiv n)
theorem admits_torsion_six_symbolic {K : Type*} [Field K] [CharZero K]
    (a b r C : ℤ) (k : ℕ) (hC : 2 ≤ C) (hR : r^2=3*C) (hab : a≠0 ∨ b≠0) (hk : 0<k) :
    Admits K a b r (-C) k ↔ k=1 ∨ (a=0 ∧ 6 ∣ k) := by
  constructor
  · intro H
    by_cases hk1 : k=1
    · exact Or.inl hk1
    have hr : r≠0 := by intro h; simp [h] at hR; omega
    have hs : -C≠0 := by omega
    have hM : MonomialPattern K a b r (-C) k :=
      admits_monomial_of_scaling a b r (-C) (C^6) k 12
        (natAbs_power_ge_two C hC 6 (by decide)) (by decide) hab hr hs (torsion_six_shift a b r C hR) H
    obtain ⟨C₀,C₁,hC01,hm⟩ := monomialPattern_rat_of_field a b r (-C) k hab hr hs hM
    by_cases hz : C₀=0
    · have hz' : C₁=0 := by rcases hC01 with h|h <;> simp_all
      have hzero (n : ℕ) : gib a b r (-C) (k*n)=0 := by
        have h := hm n
        by_cases he : Even n <;> simp [hz,hz',he] at h <;> exact_mod_cast h
      have ha : a=0 := by simpa using hzero 0
      have hb : b≠0 := hab.resolve_left (fun h => h ha)
      right; refine ⟨ha,?_⟩
      apply (zero_torsion_six_iff b r C (by omega) hR hb k).mp
      simpa [ha] using hzero 1
    · exfalso
      apply unequal_nonunit_norm_four_six a b r C 3 (by omega) (Or.inr rfl) hR hab
      intro i j hi hj
      exact sqNorm_positive_equal_of_monomial a b r C 6 k (by omega) (by decide) (by omega)
        (by simpa using torsion_six_shift a b r C hR) C₀ C₁ hz hC01 hm i j hi hj
  · rintro (rfl|⟨rfl,hdiv⟩)
    · exact admits_one _ _ _ _
    · have hb : b≠0 := hab.resolve_left (by simp)
      apply admits_of_zero_target
      intro n
      exact (zero_torsion_six_iff b r C (by omega) hR hb (k*n)).mpr (dvd_mul_of_dvd_left hdiv n)
def normThree (a b r : ℤ) (n : ℕ) : ℚ :=
  (gib a b r (-(r^2)) n : ℚ)/(r:ℚ)^n
theorem normThree_zero (a b r : ℤ) : normThree a b r 0 = a := by
  simp [normThree]
theorem normThree_one (a b r : ℤ) : normThree a b r 1 = (b:ℚ)/(r:ℚ) := by
  simp [normThree]
theorem normThree_step (a b r : ℤ) (hr : r≠0) (n : ℕ) :
    normThree a b r (n+2) = normThree a b r (n+1)-normThree a b r n := by
  have hrQ : (r:ℚ)≠0 := Int.cast_ne_zero.mpr hr
  simp only [normThree,gib_step,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_pow,pow_add]
  norm_num
  field_simp
  ring
theorem normThree_half (a b r : ℤ) (hr : r≠0) (n : ℕ) :
    normThree a b r (n+3) = -normThree a b r n := by
  have h₂ := normThree_step a b r hr n
  have h₃ := normThree_step a b r hr (n+1)
  rw [show n+1+2=n+3 by omega,show n+1+1=n+2 by omega] at h₃
  linear_combination h₂+h₃
theorem normThree_mod (a b r : ℤ) (hr : r≠0) (n : ℕ) :
    normThree a b r n = normThree a b r (n%6) := by
  have hshift (i : ℕ) : normThree a b r (i+6)=normThree a b r i := by
    rw [show i+6=(i+3)+3 by omega,normThree_half a b r hr,normThree_half a b r hr,neg_neg]
  have hiter (i j : ℕ) : normThree a b r (i+6*j)=normThree a b r i := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,←Nat.add_assoc,hshift,ih]
  calc
    normThree a b r n = normThree a b r (n%6+6*(n/6)) := by rw [Nat.mod_add_div]
    _ = normThree a b r (n%6) := hiter _ _
def hexValue (A B : ℚ) (n : ℕ) : ℚ :=
  match n%6 with
  | 0 => A
  | 1 => B
  | 2 => B-A
  | 3 => -A
  | 4 => -B
  | _ => A-B
theorem normThree_hexValue (a b r : ℤ) (hr : r≠0) (n : ℕ) :
    normThree a b r n = hexValue (a:ℚ) ((b:ℚ)/(r:ℚ)) n := by
  rw [normThree_mod a b r hr n]
  unfold hexValue
  have h0 := normThree_zero a b r
  have h1 := normThree_one a b r
  have h2 := normThree_step a b r hr 0
  have h3 := normThree_half a b r hr 0
  have h4 := normThree_half a b r hr 1
  have h5 := normThree_half a b r hr 2
  norm_num at h2 h3 h4 h5
  have hh : n%6<6 := Nat.mod_lt _ (by decide)
  generalize n%6 = j at *
  interval_cases j <;> simp_all
theorem normThree_monomial_iff (a b r : ℤ) (hr : r≠0) (k : ℕ) (C₀ C₁ : ℚ) :
    (∀ n : ℕ, (gib a b r (-(r^2)) (k*n) : ℚ) =
      (if Even n then C₀ else C₁) * (gib a b r (-(r^2)) n : ℚ)^k) ↔
    (∀ n : ℕ, normThree a b r (k*n) =
      (if Even n then C₀ else C₁) * (normThree a b r n)^k) := by
  have hrQ : (r:ℚ)≠0 := Int.cast_ne_zero.mpr hr
  constructor
  · intro h n
    unfold normThree
    rw [h n,div_pow,←pow_mul,Nat.mul_comm n k,mul_div_assoc]
  · intro h n
    have hn := h n
    unfold normThree at hn
    rw [div_pow,←pow_mul,Nat.mul_comm n k,←mul_div_assoc] at hn
    exact (div_left_inj' (pow_ne_zero _ hrQ)).mp hn
theorem hexValue_scale (u A B : ℚ) (n : ℕ) :
    hexValue (u*A) (u*B) n = u*hexValue A B n := by
  unfold hexValue
  have hn : n%6<6 := Nat.mod_lt _ (by decide)
  generalize n%6=j at *
  interval_cases j <;> simp <;> ring
def HexPattern (A B : ℚ) (k : ℕ) : Prop :=
  ∃ C₀ C₁ : ℚ, (C₁=C₀ ∨ C₁=-C₀) ∧ ∀ n,
    hexValue A B (k*n)=(if Even n then C₀ else C₁)*(hexValue A B n)^k
theorem hexPattern_scale (u A B : ℚ) (k : ℕ) (hu : u≠0) :
    HexPattern (u*A) (u*B) k ↔ HexPattern A B k := by
  constructor
  · rintro ⟨C₀,C₁,hC,H⟩
    refine ⟨C₀*u^k/u,C₁*u^k/u,?_,?_⟩
    · rcases hC with h|h
      · left; rw [h]
      · right; rw [h]; ring
    · intro n
      have h := H n
      rw [hexValue_scale,hexValue_scale,mul_pow] at h
      by_cases he : Even n <;> simp [he] at h ⊢ <;>
        rw [div_mul_eq_mul_div] <;> apply (eq_div_iff hu).mpr <;> linear_combination h
  · rintro ⟨C₀,C₁,hC,H⟩
    refine ⟨C₀*u/u^k,C₁*u/u^k,?_,?_⟩
    · rcases hC with h|h
      · left; rw [h]
      · right; rw [h]; ring
    · intro n
      have h := H n
      rw [hexValue_scale,hexValue_scale,mul_pow,h]
      have hne : u^k ≠ 0 := pow_ne_zero _ hu
      by_cases he : Even n <;> simp [he] <;> field_simp
theorem monomialPattern_three_iff_hex (a b r : ℤ) (hr : r≠0) (k : ℕ) :
    MonomialPattern ℚ a b r (-(r^2)) k ↔ HexPattern (a:ℚ) ((b:ℚ)/(r:ℚ)) k := by
  constructor
  · rintro ⟨C₀,C₁,hC,H⟩
    refine ⟨C₀,C₁,hC,?_⟩
    have h := (normThree_monomial_iff a b r hr k C₀ C₁).mp H
    intro n
    simpa only [normThree_hexValue a b r hr] using h n
  · rintro ⟨C₀,C₁,hC,H⟩
    refine ⟨C₀,C₁,hC,?_⟩
    apply (normThree_monomial_iff a b r hr k C₀ C₁).mpr
    intro n
    simpa only [normThree_hexValue a b r hr] using H n
theorem hexPattern_zero_one (k : ℕ) (hk : 0<k) :
    HexPattern 0 1 k ↔ Odd k ∨ 3 ∣ k := by
  constructor
  · rintro ⟨C₀,C₁,hC,H⟩
    by_contra h
    have he : Even k := Nat.not_odd_iff_even.mp (fun h' => h (Or.inl h'))
    have hnod : ¬ 3 ∣ k := fun h' => h (Or.inr h')
    have hr : k%6=2 ∨ k%6=4 := by
      rw [Nat.even_iff] at he
      rw [Nat.dvd_iff_mod_eq_zero] at hnod
      omega
    have h2 := H 2
    have h4 := H 4
    rcases hr with hr|hr <;>
      simp [hexValue,Nat.mul_mod k 2,Nat.mul_mod k 4,hr,he.neg_one_pow,show Even (2:ℕ) by decide,show Even (4:ℕ) by decide] at h2 h4 <;>
      linarith
  · intro h
    have hr : k%6=0 ∨ k%6=1 ∨ k%6=3 ∨ k%6=5 := by
      rcases h with h|h
      · rw [Nat.odd_iff] at h; omega
      · rw [Nat.dvd_iff_mod_eq_zero] at h; omega
    let c : ℚ := if k%6=1 then 1 else if k%6=5 then -1 else 0
    refine ⟨c,c,Or.inl rfl,?_⟩
    intro n
    have hn : n%6<6 := Nat.mod_lt _ (by decide)
    rcases hr with hr|hr|hr|hr
    · have he : Even k := Nat.even_iff.mpr (by omega)
      simp only [hexValue,Nat.mul_mod k n,hr,zero_mul,Nat.zero_mod,c]
      generalize n%6=j at *
      interval_cases j <;> norm_num [zero_pow (by omega : k≠0),he.neg_one_pow]
    · have ho : Odd k := Nat.odd_iff.mpr (by omega)
      simp only [hexValue,Nat.mul_mod k n,hr,one_mul,c]
      generalize n%6=j at *
      interval_cases j <;> norm_num [zero_pow (by omega : k≠0),ho.neg_one_pow]
    · have ho : Odd k := Nat.odd_iff.mpr (by omega)
      simp only [hexValue,Nat.mul_mod k n,hr,c]
      generalize n%6=j at *
      interval_cases j <;> norm_num [zero_pow (by omega : k≠0),ho.neg_one_pow]
    · have ho : Odd k := Nat.odd_iff.mpr (by omega)
      simp only [hexValue,Nat.mul_mod k n,hr,c]
      generalize n%6=j at *
      interval_cases j <;> norm_num [zero_pow (by omega : k≠0),ho.neg_one_pow]
theorem hexPattern_one_zero (k : ℕ) (hk : 0<k) :
    HexPattern 1 0 k ↔ k%6=1 := by
  constructor
  · rintro ⟨C₀,C₁,hC,H⟩
    have h1 := H 1
    have hzero : hexValue 1 0 k = 0 := by
      simpa [hexValue,zero_pow (by omega : k≠0)] using h1
    have hr : k%6=1 ∨ k%6=4 := by
      unfold hexValue at hzero
      have hklt : k%6<6 := Nat.mod_lt _ (by decide)
      generalize k%6=j at *
      interval_cases j <;> norm_num at hzero <;> norm_num
    rcases hr with hr|hr
    · exact hr
    · have he : Even k := Nat.even_iff.mpr (by omega)
      have h0 := H 0
      have h2 := H 2
      simp [hexValue,Nat.mul_mod k 2,hr,he.neg_one_pow,show Even (2:ℕ) by decide] at h0 h2
      linarith
  · intro hr
    have ho : Odd k := Nat.odd_iff.mpr (by omega)
    refine ⟨1,1,Or.inl rfl,?_⟩
    intro n
    have hn : n%6<6 := Nat.mod_lt _ (by decide)
    simp only [hexValue,Nat.mul_mod k n,hr,one_mul]
    generalize n%6=j at *
    interval_cases j <;> norm_num [zero_pow (by omega : k≠0),ho.neg_one_pow]
theorem hexPattern_one_one (k : ℕ) (hk : 0<k) :
    HexPattern 1 1 k ↔ k%6=1 := by
  constructor
  · rintro ⟨C₀,C₁,hC,H⟩
    have h2 := H 2
    have hzero : hexValue 1 1 (k*2)=0 := by
      simpa [hexValue,zero_pow (by omega : k≠0)] using h2
    have hr : k%6=1 ∨ k%6=4 := by
      unfold hexValue at hzero
      rw [Nat.mul_mod k 2] at hzero
      have hklt : k%6<6 := Nat.mod_lt _ (by decide)
      generalize k%6=j at *
      interval_cases j <;> norm_num at hzero <;> norm_num
    rcases hr with hr|hr
    · exact hr
    · have he : Even k := Nat.even_iff.mpr (by omega)
      have h0 := H 0
      have h4 := H 4
      simp [hexValue,Nat.mul_mod k 4,hr,he.neg_one_pow,show Even (4:ℕ) by decide] at h0 h4
      linarith
  · intro hr
    have ho : Odd k := Nat.odd_iff.mpr (by omega)
    refine ⟨1,1,Or.inl rfl,?_⟩
    intro n
    have hn : n%6<6 := Nat.mod_lt _ (by decide)
    simp only [hexValue,Nat.mul_mod k n,hr,one_mul]
    generalize n%6=j at *
    interval_cases j <;> norm_num [zero_pow (by omega : k≠0),ho.neg_one_pow]
theorem hexPattern_seed_zero_left (b r : ℤ) (hb : b≠0) (hr : r≠0) (k : ℕ) (hk : 0<k) :
    HexPattern 0 ((b:ℚ)/(r:ℚ)) k ↔ Odd k ∨ 3 ∣ k := by
  have hd : (b:ℚ)/(r:ℚ)≠0 := div_ne_zero (Int.cast_ne_zero.mpr hb) (Int.cast_ne_zero.mpr hr)
  have h := hexPattern_scale ((b:ℚ)/(r:ℚ)) 0 1 k hd
  simpa using h.trans (hexPattern_zero_one k hk)
theorem hexPattern_seed_zero_right (a : ℤ) (ha : a≠0) (k : ℕ) (hk : 0<k) :
    HexPattern (a:ℚ) 0 k ↔ k%6=1 := by
  have h := hexPattern_scale (a:ℚ) 1 0 k (Int.cast_ne_zero.mpr ha)
  simpa using h.trans (hexPattern_one_zero k hk)
theorem hexPattern_seed_equal (a : ℤ) (ha : a≠0) (k : ℕ) (hk : 0<k) :
    HexPattern (a:ℚ) (a:ℚ) k ↔ k%6=1 := by
  have h := hexPattern_scale (a:ℚ) 1 1 k (Int.cast_ne_zero.mpr ha)
  simpa using h.trans (hexPattern_one_one k hk)
theorem admits_torsion_three_symbolic {K : Type*} [Field K] [CharZero K]
    (a b r C : ℤ) (k : ℕ) (hC : 2 ≤ C) (hR : r^2=C) (hab : a≠0 ∨ b≠0) (hk : 0<k) :
    Admits K a b r (-C) k ↔
      k=1 ∨ (a=0 ∧ (Odd k ∨ 3∣k)) ∨ (a≠0 ∧ (b=0 ∨ b=r*a) ∧ k%6=1) := by
  have hr : r≠0 := by intro h; simp [h] at hR; omega
  have hs : -C≠0 := by omega
  have hrQ : (r:ℚ)≠0 := Int.cast_ne_zero.mpr hr
  have eq_hex (H : Admits K a b r (-C) k) : HexPattern (a:ℚ) ((b:ℚ)/(r:ℚ)) k := by
    have hM : MonomialPattern K a b r (-C) k :=
      admits_monomial_of_scaling a b r (-C) (C^3) k 6
        (natAbs_power_ge_two C hC 3 (by decide)) (by decide) hab hr hs (torsion_three_shift a b r C hR) H
    have hQ := monomialPattern_rat_of_field a b r (-C) k hab hr hs hM
    rw [←hR] at hQ
    exact (monomialPattern_three_iff_hex a b r hr k).mp hQ
  have of_hex (H : HexPattern (a:ℚ) ((b:ℚ)/(r:ℚ)) k) : Admits K a b r (-C) k := by
    have hQ := (monomialPattern_three_iff_hex a b r hr k).mpr H
    rw [hR] at hQ
    exact monomialPattern_admits a b r (-C) k (monomialPattern_field_of_rat a b r (-C) k hQ)
  constructor
  · intro H
    by_cases hk1 : k=1
    · exact Or.inl hk1
    have hh := eq_hex H
    by_cases ha : a=0
    · have hb : b≠0 := hab.resolve_left (fun h => h ha)
      right; left
      refine ⟨ha,?_⟩
      apply (hexPattern_seed_zero_left b r hb hr k hk).mp
      simpa [ha] using hh
    · have hM : MonomialPattern K a b r (-C) k :=
        admits_monomial_of_scaling a b r (-C) (C^3) k 6
          (natAbs_power_ge_two C hC 3 (by decide)) (by decide) hab hr hs (torsion_three_shift a b r C hR) H
      obtain ⟨C₀,C₁,hC01,hm⟩ := monomialPattern_rat_of_field a b r (-C) k hab hr hs hM
      have hnz : C₀≠0 := by
        intro hz
        have h := hm 0
        simp [hz] at h
        exact ha (by exact_mod_cast h)
      have hseed := equal_nonunit_norm_three_seed_rays a b r C (by omega) hR
        (fun i j hi hj => sqNorm_positive_equal_of_monomial a b r C 3 k (by omega) (by decide) (by omega)
          (by simpa using torsion_three_shift a b r C hR) C₀ C₁ hnz hC01 hm i j hi hj)
      rcases hseed.resolve_left (fun h => ha h) with hb|hb
      · right; right
        refine ⟨ha,Or.inl hb,?_⟩
        apply (hexPattern_seed_zero_right a ha k hk).mp
        simpa [hb] using hh
      · have heq : (b:ℚ)/(r:ℚ)=(a:ℚ) := by
          rw [hb,Int.cast_mul,mul_comm,mul_div_cancel_right₀ _ hrQ]
        right; right
        refine ⟨ha,Or.inr hb,?_⟩
        apply (hexPattern_seed_equal a ha k hk).mp
        simpa [heq] using hh
  · rintro (rfl|⟨ha,hk'⟩|⟨ha,hb|hb,hk'⟩)
    · exact admits_one a b r (-C)
    · have hb : b≠0 := hab.resolve_left (fun h => h ha)
      apply of_hex
      simpa [ha] using (hexPattern_seed_zero_left b r hb hr k hk).mpr hk'
    · apply of_hex
      simpa [hb] using (hexPattern_seed_zero_right a ha k hk).mpr hk'
    · have heq : (b:ℚ)/(r:ℚ)=(a:ℚ) := by
        rw [hb,Int.cast_mul,mul_comm,mul_div_cancel_right₀ _ hrQ]
      apply of_hex
      simpa [heq] using (hexPattern_seed_equal a ha k hk).mpr hk'
end D5.S1.Recurrence.Glampe.GlampeGeneralMultipliers
