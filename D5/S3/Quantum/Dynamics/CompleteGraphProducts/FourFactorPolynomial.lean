/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial
   mirror-E: none(waiver:symbolic-polynomial-proof)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification.four_direct_sedentary_iff; premises=D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor.mixedPairFloor,D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFloorEvidence.tripleFloorEvidence,D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificate.fourCertificateEvidence
   digest: The shifted four-factor polynomial and its reduction inherit a reciprocal prime sieve. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.FourFactorReduction
import Mathlib.Algebra.Polynomial.Expand

/-! The monic reciprocal certificates for the split four-factor spectrum. -/

set_option autoImplicit false
open Polynomial
open scoped ComplexConjugate

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

/-- Shift the last-factor recurrence to nonnegative exponents. For sorted
orders the shift is b*c*d and the degree is (a + 1)*b*c*d. -/
noncomputable def fourNumerator (a b c d : ℕ) : ℤ[X] :=
  expand ℤ d (tripleNumerator a b c) +
    C (d : ℤ) * X ^ (b * c * (d - a)) * (tripleNumerator a b c).reverse

private theorem triple_monic_degree {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (tripleNumerator a b c).Monic ∧ (tripleNumerator a b c).natDegree = topDegree a b c := by
  obtain ⟨hd, hm⟩ := numeratorNat_natDegree_monic ha hab hbc
  exact ⟨hm.map _, (hm.natDegree_map _).trans hd⟩

theorem fourNumerator_monic_degree {a b c d : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) :
    (fourNumerator a b c d).Monic ∧
      (fourNumerator a b c d).natDegree = topDegree a b c * d := by
  let P := tripleNumerator a b c
  let A := expand ℤ d P
  let B := C (d : ℤ) * X ^ (b * c * (d - a)) * P.reverse
  have hd : 0 < d := by omega
  obtain ⟨hm, hdeg⟩ := triple_monic_degree ha hab hbc
  have hA : A.Monic := hm.expand hd
  have hAd : A.natDegree = topDegree a b c * d := by
    dsimp only [A]
    rw [natDegree_expand, hdeg]
  have hB : B.natDegree ≤ b * c * (d - a) + topDegree a b c := by
    calc
      _ ≤ (C (d : ℤ) * X ^ (b * c * (d - a)) : ℤ[X]).natDegree + P.reverse.natDegree :=
        natDegree_mul_le
      _ ≤ (C (d : ℤ)).natDegree + (X ^ (b * c * (d - a)) : ℤ[X]).natDegree +
          P.natDegree := Nat.add_le_add natDegree_mul_le (reverse_natDegree_le _)
      _ = _ := by simp [P, hdeg]
  have hlt : B.natDegree < A.natDegree := by
    rw [hAd]
    refine hB.trans_lt ?_
    have he : b * c * (d - a) + topDegree a b c = b * c * (d + 1) := by
      rw [topDegree, Nat.mul_sub_left_distrib]
      have habc : a * b * c ≤ b * c * d := by
        rw [show a * b * c = b * c * a by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      have hcomm : b * c * a = a * b * c := by ring
      rw [hcomm, Nat.mul_add]
      omega
    rw [he, topDegree]
    have hda : d + 1 < (a + 1) * d := by
      have h := Nat.mul_le_mul_right d ha
      rw [Nat.add_mul, one_mul]
      omega
    calc
      _ < b * c * ((a + 1) * d) := Nat.mul_lt_mul_of_pos_left hda (Nat.mul_pos (by omega) (by omega))
      _ = _ := by ring
  have hdeglt : B.degree < A.degree :=
    degree_lt_degree hlt
  exact ⟨hA.add_of_left hdeglt, (natDegree_add_eq_left_of_natDegree_lt hlt).trans hAd⟩

private theorem phase_one_mul (t : ℝ) (d : ℕ) :
    phase ((d : ℝ) * t) 1 = phase t 1 ^ d := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem phase_one_neg (t : ℝ) : phase (-t) 1 = (phase t 1)⁻¹ := by
  unfold phase
  rw [← Complex.exp_neg]
  push_cast
  congr 1
  ring

/-- Evaluation of the shifted monic polynomial agrees with the normalized
spectrum after multiplying by its denominator and a unit phase. -/
theorem fourNumerator_eval_eq_shift (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (t : ℝ) :
    aeval (phase t 1) (fourNumerator a b c d) =
      (phase t 1) ^ (b * c * d) *
        (((a : ℂ) + 1) * (b + 1) * (c + 1) * (d + 1)) * fourSpectrum a b c d t := by
  let z := phase t 1
  let P := tripleNumerator a b c
  let W : ℂ := ((a : ℂ) + 1) * (b + 1) * (c + 1)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzd : z ^ d ≠ 0 := pow_ne_zero _ hz
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have hW : W ≠ 0 := by
    dsimp [W]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero a)
      (by exact_mod_cast Nat.succ_ne_zero b)) (by exact_mod_cast Nat.succ_ne_zero c)
  have hd : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hp₁ : aeval (z ^ d) P = z ^ (b * c * d) * tripleLaurentNumerator a b c (z ^ d) := by
    dsimp only [P]
    rw [tripleNumerator_eval_eq_shift a b c ha hab hbc _ hzd, ← pow_mul, mul_comm d (b*c)]
  let : Invertible (z⁻¹) := invertibleOfNonzero hzi
  have hr := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z⁻¹ P
  rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def] at hr
  rw [show P.natDegree = topDegree a b c from (triple_monic_degree ha hab hbc).2] at hr
  change aeval z P.reverse * (z⁻¹) ^ topDegree a b c = aeval z⁻¹ (tripleNumerator a b c) at hr
  rw [tripleNumerator_eval_eq_shift a b c ha hab hbc _ hzi] at hr
  have hrev : aeval z P.reverse =
      z ^ (a * b * c) * tripleLaurentNumerator a b c z⁻¹ := by
    apply (mul_left_inj' (pow_ne_zero (topDegree a b c) hzi)).mp
    rw [hr, topDegree, pow_add]
    have hpow : z ^ (a * b * c) * (z⁻¹) ^ (a * b * c) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
    linear_combination -(z⁻¹ ^ (b*c) * tripleLaurentNumerator a b c z⁻¹) * hpow
  have he : b * c * (d - a) + a * b * c = b * c * d := by
    rw [Nat.mul_sub_left_distrib, show b * c * a = a * b * c by ring]
    exact Nat.sub_add_cancel (by rw [show a*b*c = b*c*a by ring]; gcongr; omega)
  change aeval z (expand ℤ d P + C (d : ℤ) * X ^ (b*c*(d-a)) * P.reverse) =
    z ^ (b*c*d) * (W * ((d : ℂ) + 1)) * fourSpectrum a b c d t
  unfold fourSpectrum spectralStep tripleSpectrum
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, expand_aeval, algebraMap_int_eq,
    phase_one_mul, phase_one_neg]
  change aeval (z ^ d) P + (d : ℂ) * z ^ (b*c*(d-a)) * aeval z P.reverse =
    z ^ (b*c*d) * (W * ((d : ℂ) + 1)) *
      ((tripleLaurentNumerator a b c (z^d) / W +
        (d : ℂ) * (tripleLaurentNumerator a b c z⁻¹ / W)) / ((d : ℂ) + 1))
  rw [hp₁, hrev]
  have hpow : z ^ (b*c*(d-a)) * z ^ (a*b*c) = z ^ (b*c*d) := by rw [← pow_add, he]
  rw [show (d : ℂ) * z ^ (b*c*(d-a)) * (z ^ (a*b*c) * tripleLaurentNumerator a b c z⁻¹) =
    (d : ℂ) * (z ^ (b*c*(d-a)) * z ^ (a*b*c)) * tripleLaurentNumerator a b c z⁻¹ by ring,
    hpow]
  field_simp

/-- Any coprime integral reduction of the shifted quartic excludes all real times. -/
theorem four_nonzero_of_coprime {K : Type} [Field K] (f : ℤ →+* K)
    (a b c d : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcop : IsCoprime ((fourNumerator a b c d).map f) ((fourNumerator a b c d).reverse.map f))
    (t : ℝ) : fourSpectrum a b c d t ≠ 0 := by
  have h := no_unit_root_of_coprime_reduction f (fourNumerator_monic_degree ha hab hbc hcd).1 hcop
    (z := phase t 1) (by simpa using phase_norm t 1)
  intro hz
  apply h
  rw [fourNumerator_eval_eq_shift a b c d ha hab hbc hcd t, hz, mul_zero]


private theorem revAt_mul (N n d : ℕ) (hd : 0 < d) :
    revAt (N*d) (n*d) = revAt N n * d := by
  by_cases h : n ≤ N
  · rw [revAt_le (Nat.mul_le_mul_right d h), revAt_le h, Nat.mul_sub_right_distrib]
  · have hn : ¬n*d ≤ N*d := by
      exact fun hx => h ((Nat.mul_le_mul_right_iff hd).1 hx)
    change (if n*d ≤ N*d then N*d - n*d else n*d) =
      (if n ≤ N then N-n else n) * d
    rw [ite_eq_right hn, ite_eq_right h]

private theorem reflect_expand {R : Type} [CommSemiring R] (P : R[X]) (N d : ℕ)
    (hd : 0 < d) : reflect (N*d) (expand R d P) = expand R d (reflect N P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, reflect_add, hp, hq]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, reflect_C_mul_X_pow]
    simp only [map_mul, map_pow, expand_C, expand_X, ← pow_mul]
    rw [reflect_C_mul_X_pow, mul_comm d n, revAt_mul N n d hd, mul_comm d (revAt N n)]

private theorem reverse_expand {R : Type} [CommSemiring R] (P : R[X]) (d : ℕ)
    (hd : 0 < d) : (expand R d P).reverse = expand R d P.reverse := by
  rw [reverse, natDegree_expand, reflect_expand P P.natDegree d hd, ← reverse]

private theorem reverse_map_monic {K : Type} [Field K] (f : ℤ →+* K) {P : ℤ[X]}
    (hP : P.Monic) : P.reverse.map f = (P.map f).reverse := by
  rw [reverse, ← reflect_map, ← hP.natDegree_map f, ← reverse]

/-- When p divides the last shifted order, both the numerator and its reciprocal
reduce to the corresponding triple polynomials with X replaced by X^d. -/
theorem fourNumerator_reduction_of_dvd {a b c d p : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) [Fact (Nat.Prime p)] (hpd : p ∣ d) :
    let f : ℤ →+* ZMod p := Int.castRingHom _
    (fourNumerator a b c d).map f = expand (ZMod p) d ((tripleNumerator a b c).map f) ∧
    (fourNumerator a b c d).reverse.map f =
      expand (ZMod p) d ((tripleNumerator a b c).reverse.map f) := by
  dsimp only
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let P := tripleNumerator a b c
  have hz : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).2 hpd
  have hmap : (fourNumerator a b c d).map f = expand (ZMod p) d (P.map f) := by
    unfold fourNumerator
    have hzd : f (d : ℤ) = 0 := by
      change ((d : ℤ) : ZMod p) = 0
      exact_mod_cast hz
    simp only [Polynomial.map_add, Polynomial.map_expand, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, hzd, C_0, zero_mul, add_zero, P]
  refine ⟨hmap, ?_⟩
  rw [reverse_map_monic f (fourNumerator_monic_degree ha hab hbc hcd).1, hmap,
    reverse_expand _ d (by omega), reverse_map_monic f (triple_monic_degree ha hab hbc).1]

set_option maxHeartbeats 1000000 in
/-- The prime-divisor sieve lifts one exact triple reciprocal Bézout identity
to a quartic identity. -/
theorem four_nonzero_of_triple_coprime {a b c d p : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) [Fact (Nat.Prime p)] (hpd : p ∣ d)
    (hcop : IsCoprime ((tripleNumerator a b c).map (Int.castRingHom (ZMod p)))
      ((tripleNumerator a b c).reverse.map (Int.castRingHom (ZMod p)))) (t : ℝ) :
    fourSpectrum a b c d t ≠ 0 := by
  obtain ⟨hmap, hrev⟩ := fourNumerator_reduction_of_dvd ha hab hbc hcd hpd
  apply four_nonzero_of_coprime (Int.castRingHom (ZMod p)) a b c d ha hab hbc hcd _ t
  rw [hmap, hrev]
  exact hcop.map (expand (ZMod p) d).toRingHom

/-- A prime dividing all four shifted orders is excluded by the same monic
reciprocal reduction used for the three-factor case. -/
theorem four_nonzero_of_common_prime {a b c d p : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) [Fact (Nat.Prime p)]
    (hpa : p ∣ a) (hpb : p ∣ b) (hpc : p ∣ c) (hpd : p ∣ d) (t : ℝ) :
    fourSpectrum a b c d t ≠ 0 := by
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let P := tripleNumerator a b c
  have hmap : P.map f = (X : (ZMod p)[X]) ^ topDegree a b c := by
    have hcast : f.comp (Nat.castRingHom ℤ) = Nat.castRingHom (ZMod p) :=
      Subsingleton.elim _ _
    have hza : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).2 hpa
    have hzb : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).2 hpb
    have hzc : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).2 hpc
    dsimp only [P, tripleNumerator]
    rw [map_map, hcast, numeratorNat_eq_terms ha hab hbc]
    simp [Polynomial.map_add, map_monomial, hza, hzb, hzc, ← X_pow_eq_monomial]
    rw [← C_eq_natCast, hza, map_zero]
  have hr : P.reverse.map f = 1 := by
    rw [reverse_map_monic f (triple_monic_degree ha hab hbc).1, hmap]
    have hOne : (1 : (ZMod p)[X]).reverse = 1 := by
      calc
        (1 : (ZMod p)[X]).reverse = (C (1 : ZMod p)).reverse := by rw [map_one]
        _ = 1 := by rw [reverse_C, map_one]
    simpa only [mul_one, hOne] using reverse_X_pow_mul (1 : (ZMod p)[X]) (topDegree a b c)
  apply four_nonzero_of_triple_coprime ha hab hbc hcd hpd _ t
  change IsCoprime (P.map f) (P.reverse.map f)
  rw [hr]
  exact isCoprime_one_right

theorem four_nonzero_of_common_gcd {a b c d : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hg : ((a.gcd b).gcd c).gcd d ≠ 1) (t : ℝ) :
    fourSpectrum a b c d t ≠ 0 := by
  obtain ⟨p, hp, h⟩ := Nat.exists_prime_and_dvd hg
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have habc := h.trans (Nat.gcd_dvd_left ((a.gcd b).gcd c) d)
  have hab' := habc.trans (Nat.gcd_dvd_left (a.gcd b) c)
  exact four_nonzero_of_common_prime ha hab hbc hcd
    (hab'.trans (Nat.gcd_dvd_left a b)) (hab'.trans (Nat.gcd_dvd_right a b))
    (habc.trans (Nat.gcd_dvd_right (a.gcd b) c))
    (h.trans (Nat.gcd_dvd_right ((a.gcd b).gcd c) d)) t


/-- The two certificate routes for an admissible quadruple with no common prime.
The first is the prime-divisor sieve, and the second is a residual quartic proof. -/
def FourCertificateEvidence : Prop :=
  ∀ a b c d : ℕ, IsAdmissibleFour a b c d → ((a.gcd b).gcd c).gcd d = 1 →
    (∃ p : ℕ, p.Prime ∧ p ∣ d ∧
      IsCoprime ((tripleNumerator a b c).map (Int.castRingHom (ZMod p)))
        ((tripleNumerator a b c).reverse.map (Int.castRingHom (ZMod p)))) ∨
    (∃ p : ℕ, p.Prime ∧
      IsCoprime ((fourNumerator a b c d).map (Int.castRingHom (ZMod p)))
        ((fourNumerator a b c d).reverse.map (Int.castRingHom (ZMod p))))

/-- The finite analytic and modular certificate premises imply nonvanishing
on all sorted shifted orders at least two. -/
theorem four_nonzero_sorted (h23 : MixedPairFloor) (hf : TripleFloorEvidence)
    (hcert : FourCertificateEvidence) (a b c d : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (t : ℝ) : fourSpectrum a b c d t ≠ 0 := by
  let u : ((Fin (a + 1) × Fin (b + 1)) × Fin (c + 1)) × Fin (d + 1) := default
  rw [← four_amplitude_eq_spectrum a b c d u]
  intro hz
  have hadm := four_zero_admissible h23 hf a b c d ha hab hbc hcd u t hz
  rw [four_amplitude_eq_spectrum] at hz
  by_cases hg : ((a.gcd b).gcd c).gcd d = 1
  · rcases hcert a b c d hadm hg with ⟨p, hp, hpd, hc⟩ | ⟨p, hp, hc⟩
    · let : Fact p.Prime := ⟨hp⟩
      exact four_nonzero_of_triple_coprime ha hab hbc hcd hpd hc t hz
    · let : Fact p.Prime := ⟨hp⟩
      exact four_nonzero_of_coprime (Int.castRingHom (ZMod p)) a b c d ha hab hbc hcd hc t hz
  · exact four_nonzero_of_common_gcd ha hab hbc hcd hg t hz

end D5.S3.Quantum.Dynamics.CompleteGraphProducts
