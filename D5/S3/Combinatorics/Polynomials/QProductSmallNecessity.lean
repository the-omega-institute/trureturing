/- GID: D5/S3/Combinatorics/Polynomials/QProductSmallNecessity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polynomials/QProductSmallNecessity
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.BigOperators]
   utility: none
   digest: At most three factors force the divisibility-or-floor bound. -/

/- result
   proof_shape: content
   escape_witness: ordered_drop gives the exact difference min u (r - w) at
     indices r * (x + y + z) + u + w - 2 and r * (x + y + z) + u + w - 1.
   admission_basis: escape-witness
   Direct frozen dependencies: D5/S0/Certificates/Polynomials/QProductNecessityRefutation
     statement_id sha256:78fe675c4042f40ffa8bfe50974b886ff9bddda08b1591bae84e8ca7058fc255.
     The reused declarations are qInteger, qStride, qProduct, Unimodal and necessaryCondition.
-/

import OmegaBuild.Commands
import D5.S0.Certificates.Polynomials.QProductNecessityRefutation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

compile_only_with_mathlib

/-! An exact coefficient drop and reflection for products with at most three ordinary factors. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polynomials.QProductSmallNecessity

open Polynomial Finset D5.S0.Certificates.Polynomials.QProductNecessityRefutation
open scoped BigOperators

private theorem stride_succ (r b : ℕ) :
    qStride r (b + 1) = qStride r b + X ^ (r * b) := by
  simp only [qStride, sum_range_succ]

private theorem stride_front (r b : ℕ) :
    qStride r (b + 1) = 1 + qStride r b * X ^ r := by
  unfold qStride
  rw [sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, Nat.mul_succ, pow_add, add_comm, mul_comm]
  rw [mul_sum]

private theorem integer_stride (a : ℕ) : qInteger a = qStride 1 a := by
  simp [qInteger, qStride]

private theorem integer_add (a b : ℕ) :
    qInteger (a + b) = qInteger a + qInteger b * X ^ a := by
  induction b with
  | zero => simp [qInteger]
  | succ b ih =>
    simp only [qInteger, Nat.add_succ, sum_range_succ] at ih ⊢
    rw [ih, add_mul]
    simp only [pow_add, mul_comm ((X : ℕ[X]) ^ a), add_assoc]

/-- The geometric decomposition keeps the stride and removes one quotient unit. -/
private theorem geometric_split (r A b : ℕ) :
    qInteger (r + A) * qStride r (b + 1) =
      qInteger (r + A + r * b) + qInteger A * qStride r b * X ^ r := by
  induction b with
  | zero => simp [qStride]
  | succ b ih =>
    rw [stride_succ r (b + 1), mul_add, ih, stride_succ r b, Nat.mul_succ,
      ← Nat.add_assoc (r + A) (r * b) r, integer_add (r + A + r * b) r]
    have h : qInteger (r + A) = qInteger A + qInteger r * X ^ A := by
      rw [Nat.add_comm r A, integer_add]
    conv_lhs => rhs; rw [h]
    simp only [pow_add]
    ring

private theorem coeff_integer (a n : ℕ) :
    (qInteger a).coeff n = if n < a then 1 else 0 := by
  classical
  simp [qInteger, coeff_X_pow]

private theorem stride_monic (r b : ℕ) (hr : 0 < r) :
    (qStride r (b + 1)).Monic ∧ (qStride r (b + 1)).natDegree = r * b := by
  have hd : (qStride r (b + 1)).natDegree ≤ r * b := by
    unfold qStride
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [natDegree_X_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))
  have hc : (qStride r (b + 1)).coeff (r * b) = 1 := by
    classical
    rw [qStride, finsetSum_coeff]
    simp [coeff_X_pow, hr.ne']
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hd hc,
    natDegree_eq_of_le_of_coeff_ne_zero hd (by simp [hc])⟩

private theorem integer_monic (a : ℕ) (ha : 0 < a) :
    (qInteger a).Monic ∧ (qInteger a).natDegree = a - 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  simpa [integer_stride] using stride_monic 1 b (by decide)

private theorem stride_reflect (r b : ℕ) :
    (qStride r (b + 1)).reflect (r * b) = qStride r (b + 1) := by
  let reflection : ℕ[X] →+ ℕ[X] :=
    ⟨⟨reflect (r * b), reflect_zero⟩, fun p q => reflect_add p q _⟩
  change reflection (qStride r (b + 1)) = _
  unfold qStride
  rw [map_sum, ← sum_range_reflect (fun j => (X : ℕ[X]) ^ (r * j)) (b + 1)]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  change (reflect (r * b) (X ^ (r * j))) = _
  rw [reflect_monomial, revAt_le (Nat.mul_le_mul_left r hj'), ← Nat.mul_sub]
  congr 2

private theorem integer_reflect (a : ℕ) (ha : 0 < a) :
    (qInteger a).reflect (a - 1) = qInteger a := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  simpa [integer_stride] using stride_reflect 1 b

private theorem plateau (R : ℕ[X]) (L n : ℕ)
    (hlo : R.natDegree ≤ n) (hhi : n < L) :
    (R * qInteger L).coeff n = ∑ i ∈ range (R.natDegree + 1), R.coeff i := by
  conv_lhs => lhs; rw [R.as_sum_range_C_mul_X_pow]
  rw [sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  have hin : i ≤ n := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hlo
  rw [mul_assoc, mul_comm (X ^ i), coeff_C_mul, coeff_mul_X_pow', ite_eq_left hin,
    coeff_integer, ite_eq_left (by omega : n - i < L), mul_one]

private theorem coeff_two_low (u v n : ℕ) (hu : n < u) (hv : n < v) :
    (qInteger u * qInteger v).coeff n = n + 1 := by
  unfold qInteger at ⊢
  change ((∑ j ∈ range u, (X : ℕ[X]) ^ j) * qInteger v).coeff n = _
  rw [sum_mul, finsetSum_coeff]
  calc
    _ = ∑ j ∈ range (n + 1), (X ^ j * qInteger v).coeff n := by
      symm
      apply sum_subset (range_mono (by omega))
      intro j _ hj
      rw [coeff_X_pow_mul', ite_eq_right]
      simpa using hj
    _ = ∑ _j ∈ range (n + 1), (1 : ℕ) := by
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [coeff_X_pow_mul', ite_eq_left hj', coeff_integer, ite_eq_left (by omega : n - j < v)]
    _ = n + 1 := by simp

private theorem coeff_stride_window (H : ℕ[X]) (r B n : ℕ) (hn : n < r + r) :
    (H * qStride r (B + 2)).coeff n =
      H.coeff n + if r ≤ n then H.coeff (n - r) else 0 := by
  rw [show B + 2 = (B + 1) + 1 by omega, stride_front r (B + 1), stride_front r B]
  have h : H * (1 + (1 + qStride r B * X ^ r) * X ^ r) =
      H + H * X ^ r + H * qStride r B * X ^ (r + r) := by
    rw [pow_add]
    ring
  simp only [h, coeff_add, coeff_mul_X_pow', ite_eq_right (show ¬ r + r ≤ n by omega),
    add_zero]

private theorem base_drop (r u v w b : ℕ)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < r) (hb : 2 ≤ b) :
    let n := u + w - 1
    let p := qInteger u * qInteger v * qInteger w * qStride r b
    p.coeff (n - 1) = p.coeff n + min u (r - w) := by
  let n := u + w - 1
  let H := qInteger u * qInteger v
  let F := H * qStride r b
  let p := qInteger u * qInteger v * qInteger w * qStride r b
  change p.coeff (n - 1) = p.coeff n + min u (r - w)
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnw : w ≤ n := by dsimp [n]; omega
  have hn2 : n < r + r := by dsimp [n]; omega
  have hv : 0 < v := by omega
  have hH : H.natDegree = (u - 1) + (v - 1) := by
    obtain ⟨hmu, hdu⟩ := integer_monic u hu
    obtain ⟨hmv, hdv⟩ := integer_monic v hv
    dsimp [H]
    rw [hmu.natDegree_mul hmv, hdu, hdv]
  have hwindow (i : ℕ) (hi : i < r + r) :
      F.coeff i = H.coeff i + if r ≤ i then H.coeff (i - r) else 0 := by
    have h : b - 2 + 2 = b := by omega
    simpa only [h] using coeff_stride_window H r (b - 2) i hi
  have hfirst : F.coeff (n - w) = u := by
    rw [hwindow _ (by omega), ite_eq_right (by omega), add_zero]
    change (qInteger u * qInteger v).coeff (n - w) = u
    rw [coeff_two_low _ _ _ (by dsimp [n]; omega) (by dsimp [n]; omega)]
    dsimp [n]
    omega
  have hsecond : F.coeff n = (u + w) - r := by
    rw [hwindow _ hn2, coeff_eq_zero_of_natDegree_lt (by rw [hH]; dsimp [n]; omega), zero_add]
    split_ifs with hh
    · change (qInteger u * qInteger v).coeff (n - r) = _
      rw [coeff_two_low _ _ _ (by dsimp [n] at *; omega) (by dsimp [n] at *; omega)]
      dsimp [n] at *
      omega
    · dsimp [n] at *
      omega
  have hgeom : qInteger w + X ^ w = 1 + qInteger w * X := by
    simpa [qInteger, geom_sum_succ', add_comm, mul_comm] using
      (geom_sum_succ (x := (X : ℕ[X])) (n := w))
  have hpF : p = F * qInteger w := by dsimp [p, F, H]; ring
  have heq : p + F * X ^ w = F + p * X := by
    calc
      p + F * X ^ w = F * (qInteger w + X ^ w) := by rw [hpF, mul_add]
      _ = F + p * X := by
        rw [hgeom, mul_add, mul_one, hpF]
        exact congrArg (F + ·) (mul_assoc F (qInteger w) X).symm
  have hc := congrArg (fun f : ℕ[X] => f.coeff n) heq
  change (p + F * X ^ w).coeff n = (F + p * X).coeff n at hc
  have hshift : (p * X).coeff n = p.coeff (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    exact coeff_mul_X _ _
  rw [coeff_add, coeff_add, coeff_mul_X_pow', ite_eq_left hnw, hshift,
    hfirst, hsecond] at hc
  omega

private theorem lift_drop (R : ℕ[X]) (r A b n d : ℕ) (hn : 1 ≤ n)
    (hlo : R.natDegree ≤ n + r - 1) (hhi : n + r < r + A + r * b)
    (h : (R * qInteger A * qStride r b).coeff (n - 1) =
      (R * qInteger A * qStride r b).coeff n + d) :
    (R * qInteger (r + A) * qStride r (b + 1)).coeff (n + r - 1) =
      (R * qInteger (r + A) * qStride r (b + 1)).coeff (n + r) + d := by
  have hp : R * qInteger (r + A) * qStride r (b + 1) =
      R * qInteger (r + A + r * b) + R * qInteger A * qStride r b * X ^ r := by
    rw [mul_assoc, geometric_split, mul_add]
    simp only [mul_assoc]
  rw [hp, coeff_add, coeff_add, plateau _ _ _ hlo (by omega), plateau _ _ _ (by omega) hhi,
    coeff_mul_X_pow', coeff_mul_X_pow', ite_eq_left (by omega : r ≤ n + r - 1),
    ite_eq_left (by omega : r ≤ n + r)]
  rw [show n + r - 1 - r = n - 1 by omega, Nat.add_sub_cancel, h, add_assoc]

/-- The exact drop survives every unit reduction of the quotient sum. -/
private theorem ordered_drop (r u v w x y z b : ℕ)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < r)
    (hb : x + y + z + 2 ≤ b) :
    let n := r * (x + y + z) + u + w - 1
    let p := qInteger (r * x + u) * qInteger (r * y + v) *
      qInteger (r * z + w) * qStride r b
    p.coeff (n - 1) = p.coeff n + min u (r - w) := by
  generalize hQ : x + y + z = Q at hb ⊢
  induction Q using Nat.strong_induction_on generalizing x y z b with
  | h Q ih =>
    cases Q with
    | zero =>
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      have hz : z = 0 := by omega
      subst x
      subst y
      subst z
      simpa using base_drop r u v w b hu huv hvw hw hb
    | succ Q =>
      obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      let n := r * Q + u + w - 1
      have hn : 1 ≤ n := by dsimp [n]; omega
      have hN : r * Q.succ + u + w - 1 = n + r := by
        dsimp [n]
        rw [Nat.mul_succ]
        omega
      have hB : r * (Q + 2) ≤ r * B := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_two] at hB
      rw [hN]
      have step (s t A : ℕ) (hst : 1 ≤ s) (htt : 1 ≤ t) (hA : 1 ≤ A)
          (hsum : s + t + A = r * Q + u + v + w)
          (h : (qInteger s * qInteger t * qInteger A * qStride r B).coeff (n - 1) =
            (qInteger s * qInteger t * qInteger A * qStride r B).coeff n +
              min u (r - w)) :=
        lift_drop (qInteger s * qInteger t) r A B n (min u (r - w)) hn
          (by
            obtain ⟨ms, ds⟩ := integer_monic s hst
            obtain ⟨mt, dt⟩ := integer_monic t htt
            rw [ms.natDegree_mul mt, ds, dt]
            dsimp [n]
            omega)
          (by dsimp [n]; omega) h
      cases x with
      | succ x =>
        have hq : x + y + z = Q := by omega
        have h := ih Q (by omega) x y z B hq (by omega)
        dsimp at h
        have hs : r * y + v + (r * z + w) + (r * x + u) = r * Q + u + v + w := by
          rw [← hq]; simp only [Nat.mul_add]; omega
        have h' := step (r * y + v) (r * z + w) (r * x + u) (by omega) (by omega)
          (by omega) hs (by simpa [n, mul_assoc, mul_left_comm, mul_comm] using h)
        simpa [Nat.mul_succ, mul_assoc, mul_left_comm, mul_comm, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using h'
      | zero =>
        cases y with
        | succ y =>
          have hq : 0 + y + z = Q := by omega
          have h := ih Q (by omega) 0 y z B hq (by omega)
          dsimp at h
          have hs : u + (r * z + w) + (r * y + v) = r * Q + u + v + w := by
            rw [← hq]; simp only [Nat.mul_add, Nat.mul_zero]; omega
          have h' := step u (r * z + w) (r * y + v) hu (by omega)
            (by omega) hs (by simpa [n, mul_assoc, mul_left_comm, mul_comm] using h)
          simpa [Nat.mul_succ, mul_assoc, mul_left_comm, mul_comm, Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using h'
        | zero =>
          cases z with
          | zero => omega
          | succ z =>
            have hq : 0 + 0 + z = Q := by omega
            have h := ih Q (by omega) 0 0 z B hq (by omega)
            dsimp at h
            have hs : u + v + (r * z + w) = r * Q + u + v + w := by
              rw [← hq]; simp only [Nat.mul_add, Nat.mul_zero]; omega
            have h' := step u v (r * z + w) hu (by omega)
              (by omega) hs (by simpa [n] using h)
            simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

private theorem not_unimodal_of_reflected_drop (p : ℕ[X]) (n D : ℕ)
    (hn : 1 ≤ n) (hmiddle : 2 * n ≤ D) (hsym : p.reflect D = p)
    (hdrop : p.coeff n < p.coeff (n - 1)) : ¬ Unimodal p := by
  rintro ⟨m, hinc, hdec⟩
  have hleft : m ≤ n - 1 := by
    by_contra! h
    have h' := hinc (n - 1) h
    rw [show n - 1 + 1 = n by omega] at h'
    omega
  have hreflect (i : ℕ) (hi : i ≤ D) : p.coeff (D - i) = p.coeff i := by
    simpa only [coeff_reflect, revAt_le hi] using congrArg (fun f : ℕ[X] => f.coeff i) hsym
  have hright := hdec (D - n) (by omega)
  rw [show D - n + 1 = D - (n - 1) by omega, hreflect _ (by omega),
    hreflect _ (by omega)] at hright
  omega

private theorem ordered_not_unimodal (r u v w x y z b : ℕ)
    (hu : 1 ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hw : w < r)
    (hb : x + y + z + 2 ≤ b) :
    ¬ Unimodal (qInteger (r * x + u) * qInteger (r * y + v) *
      qInteger (r * z + w) * qStride r b) := by
  let A := r * x + u
  let B := r * y + v
  let C := r * z + w
  let n := r * (x + y + z) + u + w - 1
  let D := ((A - 1) + (B - 1) + (C - 1)) + r * (b - 1)
  have hA : 0 < A := by dsimp [A]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hC : 0 < C := by dsimp [C]; omega
  have hb1 : b - 1 + 1 = b := by omega
  have hr : 0 < r := by omega
  obtain ⟨mA, dA⟩ := integer_monic A hA
  obtain ⟨mB, dB⟩ := integer_monic B hB
  obtain ⟨mC, dC⟩ := integer_monic C hC
  obtain ⟨ms, ds⟩ := stride_monic r (b - 1) hr
  rw [hb1] at ms ds
  have dAB : (qInteger A * qInteger B).natDegree = (A - 1) + (B - 1) := by
    rw [mA.natDegree_mul mB, dA, dB]
  have dABC : (qInteger A * qInteger B * qInteger C).natDegree =
      (A - 1) + (B - 1) + (C - 1) := by
    rw [(mA.mul mB).natDegree_mul mC, dAB, dC]
  have hd : (qInteger A * qInteger B * qInteger C * qStride r b).natDegree = D := by
    rw [((mA.mul mB).mul mC).natDegree_mul ms, dABC, ds]
  apply not_unimodal_of_reflected_drop _ n
    (qInteger A * qInteger B * qInteger C * qStride r b).natDegree
  · dsimp [n]; omega
  · rw [hd]
    have hm := Nat.mul_le_mul_left r (show x + y + z + 1 ≤ b - 1 by omega)
    simp only [Nat.mul_add, Nat.mul_one] at hm
    dsimp [n, D, A, B, C]
    simp only [Nat.mul_add]
    omega
  · rw [hd]
    unfold D
    have hs := stride_reflect r (b - 1)
    rw [hb1] at hs
    rw [reflect_mul _ _ dABC.le ds.le, reflect_mul _ _ dAB.le dC.le,
      reflect_mul _ _ dA.le dB.le, integer_reflect _ hA, integer_reflect _ hB,
      integer_reflect _ hC, hs]
  · have h := ordered_drop r u v w x y z b hu huv hvw hw hb
    have hpositive : 0 < min u (r - w) := lt_min (by omega) (by omega)
    dsimp [A, B, C, n] at *
    omega

/-- All three factors are retained even when residues repeat. -/
private theorem three_not_unimodal (r a c e b : ℕ)
    (hr : 2 ≤ r) (ha : ¬ r ∣ a) (hc : ¬ r ∣ c) (he : ¬ r ∣ e)
    (hb : a / r + c / r + e / r + 2 ≤ b) :
    ¬ Unimodal (qInteger a * qInteger c * qInteger e * qStride r b) := by
  have ordered (a c e : ℕ) (ha : ¬ r ∣ a) (hc : ¬ r ∣ c) (he : ¬ r ∣ e)
      (h₁ : a % r ≤ c % r) (h₂ : c % r ≤ e % r)
      (hb : a / r + c / r + e / r + 2 ≤ b) :
      ¬ Unimodal (qInteger a * qInteger c * qInteger e * qStride r b) := by
    have hpos : 1 ≤ a % r := by
      have h := mt Nat.dvd_iff_mod_eq_zero.mpr ha
      omega
    simpa only [Nat.div_add_mod] using ordered_not_unimodal r (a % r) (c % r) (e % r)
      (a / r) (c / r) (e / r) b hpos h₁ h₂ (Nat.mod_lt _ (by omega)) hb
  by_cases h₁ : a % r ≤ c % r
  · by_cases h₂ : c % r ≤ e % r
    · exact ordered a c e ha hc he h₁ h₂ hb
    · by_cases h₃ : a % r ≤ e % r
      · simpa [mul_assoc, mul_left_comm, mul_comm] using
          ordered a e c ha he hc h₃ (by omega) (by omega)
      · simpa [mul_assoc, mul_left_comm, mul_comm] using
          ordered e a c he ha hc (by omega) h₁ (by omega)
  · by_cases h₂ : a % r ≤ e % r
    · simpa [mul_assoc, mul_left_comm, mul_comm] using
        ordered c a e hc ha he (by omega) h₂ (by omega)
    · by_cases h₃ : c % r ≤ e % r
      · simpa [mul_assoc, mul_left_comm, mul_comm] using
          ordered c e a hc he ha h₃ (by omega) (by omega)
      · simpa [mul_assoc, mul_left_comm, mul_comm] using
          ordered e c a he hc ha (by omega) (by omega) (by omega)

/-- The necessity direction in Conjecture 5.4 holds for one, two or three factors. -/
theorem result (r k : ℕ) (a : Fin k → ℕ) (b : ℕ) :
    2 ≤ r → 1 ≤ k → k ≤ 3 → (∀ i, 1 ≤ a i) → 1 ≤ b →
    Unimodal (qProduct r a b) → necessaryCondition r a b := by
  intro hr hk hk3 _ha _hb hunimodal
  by_contra h
  have hn : ∀ i, ¬ r ∣ a i := fun i hi => h (Or.inl ⟨i, hi⟩)
  have hsum : (∑ i, a i / r) + 2 ≤ b := by
    have hi : ¬ b ≤ 1 + ∑ i, a i / r := fun hi => h (Or.inr hi)
    omega
  have hunit : ¬ r ∣ 1 := by simp; omega
  have hdiv : 1 / r = 0 := Nat.div_eq_of_lt (by omega)
  have hq : qInteger 1 = 1 := by simp [qInteger]
  interval_cases k
  · have hb' : a 0 / r + 1 / r + 1 / r + 2 ≤ b := by
      simpa [hdiv, Fin.sum_univ_succ] using hsum
    apply three_not_unimodal r (a 0) 1 1 b hr (hn 0) hunit hunit hb'
    simpa [qProduct, hq, Fin.prod_univ_succ] using hunimodal
  · have hb' : a 0 / r + a 1 / r + 1 / r + 2 ≤ b := by
      simpa [hdiv, Fin.sum_univ_succ, Fin.succ_zero_eq_one] using hsum
    apply three_not_unimodal r (a 0) (a 1) 1 b hr (hn 0) (hn 1) hunit hb'
    simpa [qProduct, hq, Fin.prod_univ_succ, Fin.succ_zero_eq_one] using hunimodal
  · have hb' : a 0 / r + a 1 / r + a 2 / r + 2 ≤ b := by
      simpa [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.addCases, add_assoc] using hsum
    apply three_not_unimodal r (a 0) (a 1) (a 2) b hr (hn 0) (hn 1) (hn 2) hb'
    simpa [qProduct, Fin.prod_univ_succ, Fin.succ_zero_eq_one, mul_assoc] using hunimodal

end D5.S3.Combinatorics.Polynomials.QProductSmallNecessity
