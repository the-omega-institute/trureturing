/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/CommonDivisor
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A common prime in the shifted orders excludes unit circle roots for sorted triples. -/

import D5.S3.Quantum.Dynamics.CompleteGraphProducts.ReciprocalPolynomial

set_option autoImplicit false
open Polynomial
open scoped ComplexConjugate

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

/-- A monic integral polynomial with coprime reduction and reciprocal reduction
over a field has no complex root of modulus one. -/
theorem no_unit_root_of_coprime_reduction {K : Type} [Field K] (f : ℤ →+* K)
    {P : ℤ[X]} (hP : P.Monic) (hcop : IsCoprime (P.map f) (P.reverse.map f))
    {z : ℂ} (hz : ‖z‖ = 1) : aeval z P ≠ 0 := by
  intro hroot
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hi : IsIntegral ℤ z := ⟨P, hP, hroot⟩
  have hconj : aeval (conj z) P = 0 := by
    rw [aeval_def] at hroot ⊢
    have hh := congrArg (starRingEnd ℂ) hroot
    rw [Polynomial.hom_eval₂, map_zero] at hh
    have hfix : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ := by
      ext x
      exact star_intCast x
    rwa [hfix] at hh
  have hrev : aeval z P.reverse = 0 := by
    let : Invertible (conj z) := invertibleOfNonzero (by simpa using hz0)
    have hh := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℤ ℂ) (conj z) P).2
      (by simpa [aeval_def] using hconj)
    have he : (conj z)⁻¹ = z := by rw [← Complex.inv_eq_conj hz, inv_inv]
    simpa [aeval_def, invOf_eq_inv, he] using hh
  have hu := hcop.isUnit_of_dvd'
    (map_dvd f (minpoly.isIntegrallyClosed_dvd hi hroot))
    (map_dvd f (minpoly.isIntegrallyClosed_dvd hi hrev))
  have hd := natDegree_eq_zero_of_isUnit hu
  rw [(minpoly.monic hi).natDegree_map] at hd
  exact (Nat.ne_of_gt (minpoly.natDegree_pos hi)) hd

/-- A single prime dividing all three shifted orders suffices. Every
coefficient except the leading one vanishes in the residue field. -/
theorem triple_laurent_nonzero_of_common_prime {a b c p : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hp : Nat.Prime p)
    (hpa : p ∣ a) (hpb : p ∣ b) (hpc : p ∣ c) {z : ℂ} (hz : ‖z‖ = 1) :
    tripleLaurentNumerator a b c z ≠ 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let f : ℤ →+* ZMod p := Int.castRingHom _
  let P := tripleNumerator a b c
  have hm : P.Monic := (numeratorNat_natDegree_monic ha hab hbc).2.map _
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
  have hrev : P.reverse.map f = 1 := by
    rw [reverse, ← reflect_map, ← hm.natDegree_map f, ← reverse, hmap]
    have hOne : (1 : (ZMod p)[X]).reverse = 1 := by
      calc
        (1 : (ZMod p)[X]).reverse = (C (1 : ZMod p)).reverse := by rw [map_one]
        _ = 1 := by rw [reverse_C, map_one]
    simpa only [mul_one, hOne] using (reverse_X_pow_mul (1 : (ZMod p)[X]) (topDegree a b c))
  have hn := no_unit_root_of_coprime_reduction f hm
    (by rw [hrev]; exact isCoprime_one_right) hz
  intro hzL
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  apply hn
  rw [tripleNumerator_eval_eq_shift a b c ha hab hbc z hz0, hzL, mul_zero]

theorem triple_laurent_nonzero_of_common_gcd {a b c : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hg : (a.gcd b).gcd c ≠ 1)
    {z : ℂ} (hz : ‖z‖ = 1) : tripleLaurentNumerator a b c z ≠ 0 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
  have hab' := hd.trans (Nat.gcd_dvd_left (a.gcd b) c)
  exact triple_laurent_nonzero_of_common_prime ha hab hbc hp
    (hab'.trans (Nat.gcd_dvd_left a b)) (hab'.trans (Nat.gcd_dvd_right a b))
    (hd.trans (Nat.gcd_dvd_right (a.gcd b) c)) hz


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
