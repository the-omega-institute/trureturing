/- GID: D5/S3/Factorization/VegaCoso/RealLift
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/RealLift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compare coefficient casts, symmetry and augmentation for integral Laurent polynomials. -/

import D5.S3.Factorization.VegaCoso.Prime
import D5.S3.Factorization.VegaCoso.Support

namespace VegaCoso

open Polynomial

noncomputable section

abbrev NatLaurent := AddMonoidAlgebra ℕ ℤ

def signed : NatLaurent →+* IntegralLaurent :=
  AddMonoidAlgebra.mapRingHom ℤ (Nat.castRingHom ℤ)

@[simp] theorem coeff_signed (p : NatLaurent) (a : ℤ) : (signed p).coeff a = p.coeff a :=
  AddMonoidAlgebra.coeff_mapRingHom _ _ _

theorem signed_injective : Function.Injective signed := by
  intro p q hp
  apply AddMonoidAlgebra.coeff_injective
  ext a
  have hc := congrArg (fun f : IntegralLaurent => f.coeff a) hp
  rw [coeff_signed, coeff_signed] at hc
  exact_mod_cast hc

def unsigned (p : IntegralLaurent) : NatLaurent :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange Int.toNat rfl p.coeff)

theorem signed_unsigned {p : IntegralLaurent} (hp : LaurentNonneg p) :
    signed (unsigned p) = p := by
  ext a
  rw [coeff_signed]
  exact Int.toNat_of_nonneg (hp a)

theorem signed_nonneg (p : NatLaurent) : LaurentNonneg (signed p) :=
  fun a => by simp only [coeff_signed]; positivity

def laurentAugmentation : IntegralLaurent →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ ℤ 1).toRingHom

@[simp] theorem laurentAugmentation_single (a c : ℤ) :
    laurentAugmentation (AddMonoidAlgebra.single a c) = c := by
  change AddMonoidAlgebra.lift ℤ ℤ ℤ 1 (AddMonoidAlgebra.single a c) = c
  rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

theorem augmentation_signed (p : NatLaurent) :
    laurentAugmentation (signed p) = (augmentation (integerToReal p) : ℤ) := by
  have he : laurentAugmentation.comp signed =
      (Nat.castRingHom ℤ).comp (augmentation.comp integerToReal) := by
    have hs (a : ℤ) (c : ℕ) :
        laurentAugmentation (signed (.single a c)) =
          (augmentation (integerToReal (.single a c)) : ℤ) := by
      rw [signed, AddMonoidAlgebra.mapRingHom_single, laurentAugmentation_single]
      change (c : ℤ) = (AddMonoidAlgebra.lift ℕ ℕ ℝ 1
        (AddMonoidAlgebra.mapDomain (Int.castAddHom ℝ) (.single a c)) : ℤ)
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, MonoidHom.one_apply,
        smul_eq_mul, mul_one]
    exact AddMonoidAlgebra.ringHom_ext (fun c => hs 0 c) (fun a => hs a 1)
  exact RingHom.congr_fun he p

theorem augmentation_symmetricEval (p : ℤ[X]) :
    laurentAugmentation (symmetricEval p) = p.eval 2 := by
  have he : laurentAugmentation.comp symmetricEval = evalRingHom 2 := by
    apply Polynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, symmetricEval_C, ← LaurentPolynomial.single_eq_C,
        laurentAugmentation_single]
      exact (eval_C).symm
    · rw [RingHom.comp_apply, symmetricEval_X, pairSum, map_add, LaurentPolynomial.T,
        LaurentPolynomial.T, laurentAugmentation_single, laurentAugmentation_single]
      exact (eval_X).symm
  exact RingHom.congr_fun he p

private def reverseLaurent : IntegralLaurent →+* IntegralLaurent :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := Neg.neg, map_zero' := neg_zero, map_add' := neg_add }

private theorem reverseLaurent_coeff (p : IntegralLaurent) (a : ℤ) :
    (reverseLaurent p).coeff a = p.coeff (-a) := by
  have h := Finsupp.mapDomain_apply_of_injective (show Function.Injective (Neg.neg : ℤ → ℤ)
    from neg_injective) p.coeff (-a)
  rw [neg_neg] at h
  exact h

theorem symmetricEval_symmetric (p : ℤ[X]) : LaurentSymmetric (symmetricEval p) := by
  have he : reverseLaurent.comp symmetricEval = symmetricEval := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [reverseLaurent]
    · rw [RingHom.comp_apply, symmetricEval_X, pairSum, map_add]
      change reverseLaurent (.single 1 1) + reverseLaurent (.single (-1) 1) = _
      change AddMonoidAlgebra.mapDomain (Neg.neg : ℤ → ℤ) (.single 1 1) +
        AddMonoidAlgebra.mapDomain (Neg.neg : ℤ → ℤ) (.single (-1) 1) =
        AddMonoidAlgebra.single 1 1 + AddMonoidAlgebra.single (-1) 1
      rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single, neg_neg, add_comm]
  intro a
  rw [← reverseLaurent_coeff]
  exact congrArg (fun f : IntegralLaurent => f.coeff a) (RingHom.congr_fun he p)

theorem integerToReal_symmetric_iff (p : NatLaurent) :
    Symmetric (integerToReal p) ↔ LaurentSymmetric (signed p) := by
  constructor
  · intro hp a
    rw [coeff_signed, coeff_signed]
    congr 1
    have h := hp (a : ℝ)
    rw [← Int.cast_neg, coeff_integerToReal, coeff_integerToReal] at h
    exact h
  · intro hp t
    by_cases ht : ∃ a : ℤ, (a : ℝ) = t
    · obtain ⟨a, rfl⟩ := ht
      rw [← Int.cast_neg, coeff_integerToReal, coeff_integerToReal]
      have h := hp a
      rw [coeff_signed, coeff_signed] at h
      exact_mod_cast h
    · have hnt : ¬ ∃ a : ℤ, (a : ℝ) = -t := by
        rintro ⟨a, ha⟩
        exact ht ⟨-a, by rw [Int.cast_neg, ha, neg_neg]⟩
      have hof (r : ℝ) (hr : r ∉ Set.range ((↑) : ℤ → ℝ)) :
          (integerToReal p).coeff r = 0 := Finsupp.mapDomain_of_notMem_range _ _ hr
      rw [hof (-t) hnt, hof t ht]

end

end VegaCoso
