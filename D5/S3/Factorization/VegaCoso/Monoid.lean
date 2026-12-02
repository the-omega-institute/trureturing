/- GID: D5/S3/Factorization/VegaCoso/Monoid
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Monoid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lift arbitrary fixed-one factorizations to integral polynomials with positive evaluation. -/

import D5.S3.Factorization.VegaCoso.RealLift

namespace VegaCoso

open Polynomial

noncomputable section

/-- The polynomial monoid in Proposition 4.21, with nonnegativity built into ℕ coefficients. -/
def fixedOne : Submonoid RealSum where
  carrier := {p | Symmetric p ∧ Odd (augmentation p)}
  one_mem' := by
    refine ⟨fun t => ?_, by simp⟩
    rw [AddMonoidAlgebra.one_def]
    simp [Finsupp.single_apply, eq_comm]
  mul_mem' := by
    rintro p q ⟨hp, hpo⟩ ⟨hq, hqo⟩
    refine ⟨fun t => ?_, by rw [map_mul]; exact hpo.mul hqo⟩
    rw [AddMonoidAlgebra.coeff_mul_apply_left, AddMonoidAlgebra.coeff_mul_apply_left,
      Finsupp.sum, Finsupp.sum]
    refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _) ?_
    · intro a ha
      simpa only [Finsupp.mem_support_iff, hp a] using ha
    · intro a ha
      simpa only [Finsupp.mem_support_iff, hp a] using ha
    · intro a _
      rw [hp a, neg_neg, ← neg_add, hq]

abbrev FixedOne := ↥fixedOne

private theorem eq_one_of_augmentation_eq_one {p : FixedOne} (h : augmentation p.1 = 1) :
    p = 1 := by
  classical
  have hz := center_pos_of_odd p.2.1 p.2.2
  have hzmem := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hz)
  have hsum := Finset.sum_erase_add (f := p.1.coeff) _ hzmem
  rw [← augmentation_eq_sum, h] at hsum
  have hz1 : p.1.coeff 0 = 1 := by omega
  have hsum0 : ∑ i ∈ p.1.coeff.support.erase 0, p.1.coeff i = 0 := by omega
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro t
  change p.1.coeff t = (1 : RealSum).coeff t
  by_cases ht : t = 0
  · subst t
    simpa using hz1
  · have hv : p.1.coeff t = 0 := by
      by_contra hn
      have hm : t ∈ p.1.coeff.support.erase 0 :=
        Finset.mem_erase.mpr ⟨ht, Finsupp.mem_support_iff.mpr hn⟩
      have hl := Finset.single_le_sum (f := p.1.coeff) (fun _ _ => Nat.zero_le _) hm
      omega
    rw [hv, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right (Ne.symm ht)]

private def fixedAugmentation : FixedOne →* ℕ :=
  (augmentation : RealSum →* ℕ).comp fixedOne.subtype

theorem isUnit_fixedOne_iff (p : FixedOne) : IsUnit p ↔ p = 1 := by
  constructor
  · intro hp
    exact eq_one_of_augmentation_eq_one (Nat.isUnit_iff.mp (hp.map fixedAugmentation))
  · rintro rfl
    exact isUnit_one

theorem irreducible_of_augmentation_three {p : FixedOne} (hp : augmentation p.1 = 3) :
    Irreducible p := by
  refine ⟨?_, fun q r h => ?_⟩
  · rw [isUnit_fixedOne_iff]
    rintro rfl
    simp at hp
  · rw [isUnit_fixedOne_iff, isUnit_fixedOne_iff]
    have hm : augmentation q.1 * augmentation r.1 = 3 := by
      rw [← map_mul, ← Submonoid.coe_mul, ← h, hp]
    have hq := q.2.2
    have hr := r.2.2
    by_contra! hn
    have hq3 : 3 ≤ augmentation q.1 := by
      have hq1 : augmentation q.1 ≠ 1 := hn.1 ∘ eq_one_of_augmentation_eq_one
      obtain ⟨k, hk⟩ := hq
      omega
    have hr3 : 3 ≤ augmentation r.1 := by
      have hr1 : augmentation r.1 ≠ 1 := hn.2 ∘ eq_one_of_augmentation_eq_one
      obtain ⟨k, hk⟩ := hr
      omega
    have h9 := Nat.mul_le_mul hq3 hr3
    omega

/-- Realize a polynomial in x + x⁻¹ whose Laurent coefficients are nonnegative. -/
def realize (p : ℤ[X]) : RealSum := integerToReal (unsigned (symmetricEval p))

theorem realize_symm (p : ℤ[X]) (hp : LaurentNonneg (symmetricEval p)) :
    Symmetric (realize p) := by
  rw [realize, integerToReal_symmetric_iff, signed_unsigned hp]
  exact symmetricEval_symmetric p

theorem realize_aug (p : ℤ[X]) (hp : LaurentNonneg (symmetricEval p)) :
    (augmentation (realize p) : ℤ) = p.eval 2 := by
  rw [realize, ← augmentation_signed, signed_unsigned hp, augmentation_symmetricEval]

theorem realize_mul {p q : ℤ[X]} (hp : LaurentNonneg (symmetricEval p))
    (hq : LaurentNonneg (symmetricEval q)) :
    realize (p * q) = realize p * realize q := by
  unfold realize
  rw [← map_mul]
  congr 1
  apply signed_injective
  rw [signed.map_mul, signed_unsigned hp, signed_unsigned hq, ← map_mul]
  apply signed_unsigned
  rw [map_mul]
  intro t
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hq (-i + t))

@[simp] theorem realize_one : realize 1 = 1 := by
  unfold realize
  rw [map_one, ← map_one integerToReal]
  congr 1
  apply signed_injective
  rw [map_one, signed_unsigned]
  intro a
  cases eq_or_ne a 0 with
  | inl h => simp [h]
  | inr h =>
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (Ne.symm h)]

theorem realize_factorization {d e : FixedOne} {p : ℤ[X]}
    (hp : LaurentNonneg (symmetricEval p)) (h : d.1 * e.1 = realize p) :
    ∃ q r : ℤ[X], d.1 = realize q ∧ e.1 = realize r ∧
      LaurentNonneg (symmetricEval q) ∧ LaurentNonneg (symmetricEval r) ∧
      0 < q.eval 2 ∧ 0 < r.eval 2 ∧ q * r = p := by
  obtain ⟨d', e', hd, he, hprod⟩ :=
    factorization_descends d.2.1 e.2.1 d.2.2 e.2.2 h
  obtain ⟨q, hq⟩ := symmetricEval_surjective_on
    ((integerToReal_symmetric_iff d').mp (hd ▸ d.2.1))
  obtain ⟨r, hr⟩ := symmetricEval_surjective_on
    ((integerToReal_symmetric_iff e').mp (he ▸ e.2.1))
  have hq' : LaurentNonneg (symmetricEval q) := hq.symm ▸ signed_nonneg d'
  have hr' : LaurentNonneg (symmetricEval r) := hr.symm ▸ signed_nonneg e'
  have recover {a : FixedOne} {a' : NatLaurent} {s : ℤ[X]}
      (ha : integerToReal a' = a.1) (hs : symmetricEval s = signed a')
      (hs' : LaurentNonneg (symmetricEval s)) : a.1 = realize s ∧ 0 < s.eval 2 := by
    have heq : a.1 = realize s := by
      rw [← ha, realize]
      congr 1
      exact signed_injective (by rw [signed_unsigned hs', hs])
    have hpos : 0 < augmentation a.1 := by obtain ⟨k, hk⟩ := a.2.2; omega
    rw [heq] at hpos
    rw [← realize_aug s hs']
    exact_mod_cast And.intro heq hpos
  obtain ⟨hd', hdpos⟩ := recover hd hq hq'
  obtain ⟨he', hepos⟩ := recover he hr hr'
  refine ⟨q, r, hd', he', hq', hr', hdpos, hepos, symmetricEval_injective ?_⟩
  rw [map_mul, hq, hr, ← map_mul, hprod, signed_unsigned hp]

end

end VegaCoso
