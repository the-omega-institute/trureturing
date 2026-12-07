/- GID: D5/S3/Factorization/VegaCoso/Support
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Support
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive central coefficients force integer support to descend through real-exponent products. -/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace VegaCoso

noncomputable section

abbrev RealSum := AddMonoidAlgebra ℕ ℝ

def Symmetric (p : RealSum) : Prop := ∀ t, p.coeff (-t) = p.coeff t

def augmentation : RealSum →+* ℕ := (AddMonoidAlgebra.lift ℕ ℕ ℝ 1).toRingHom

theorem augmentation_eq_sum (p : RealSum) :
    augmentation p = ∑ t ∈ p.coeff.support, p.coeff t := by
  change AddMonoidAlgebra.lift ℕ ℕ ℝ 1 p = _
  simp [AddMonoidAlgebra.lift_apply, Finsupp.sum]

/-- Every orbit of negation away from zero contributes twice one coefficient. -/
theorem augmentation_eq_center_add_twice (p : RealSum) (hp : Symmetric p) :
    augmentation p = p.coeff 0 + 2 * (∑ t ∈ p.coeff.support.filter (0 < ·), p.coeff t) := by
  classical
  let s := p.coeff.support
  let pos := s.filter (0 < ·)
  let neg := s.filter (· < 0)
  have hmem (x : ℝ) : -x ∈ s ↔ x ∈ s := by
    simp only [s, Finsupp.mem_support_iff, hp x]
  have hpair : (∑ t ∈ pos, p.coeff t) = ∑ t ∈ neg, p.coeff t := by
    refine Finset.sum_nbij' Neg.neg Neg.neg ?_ ?_ (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _) (fun _ _ => (hp _).symm)
    · intro x hx
      simp only [pos, Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨(hmem x).mpr hx.1, neg_lt_zero.mpr hx.2⟩
    · intro x hx
      simp only [neg, Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨(hmem x).mpr hx.1, neg_pos.mpr hx.2⟩
  have hsplit : s.erase 0 = pos ∪ neg := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, pos, neg, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hs⟩
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr ⟨hs, h⟩
      · exact Or.inl ⟨hs, h⟩
    · rintro (⟨hs, h⟩ | ⟨hs, h⟩)
      · exact ⟨ne_of_gt h, hs⟩
      · exact ⟨ne_of_lt h, hs⟩
  have hdisj : Disjoint pos neg := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have herase : (∑ t ∈ s.erase 0, p.coeff t) + p.coeff 0 = ∑ t ∈ s, p.coeff t := by
    by_cases hz : 0 ∈ s
    · exact Finset.sum_erase_add _ _ hz
    · have hz' : p.coeff 0 = 0 := by simpa [s, Finsupp.mem_support_iff] using hz
      rw [Finset.erase_eq_of_notMem hz, hz', add_zero]
  change augmentation p = p.coeff 0 + 2 * (∑ t ∈ pos, p.coeff t)
  rw [augmentation_eq_sum]
  change (∑ t ∈ s, p.coeff t) = _
  rw [← herase, hsplit, Finset.sum_union hdisj, ← hpair]
  omega

theorem center_pos_of_odd {p : RealSum} (hs : Symmetric p) (ho : Odd (augmentation p)) :
    0 < p.coeff 0 := by
  have h := augmentation_eq_center_add_twice p hs
  rcases ho with ⟨k, hk⟩
  omega

def IntegerSupport (p : RealSum) : Prop :=
  ∀ t ∈ p.coeff.support, ∃ a : ℤ, (a : ℝ) = t

theorem support_subset_mul_of_center_pos {p q : RealSum} (hq : 0 < q.coeff 0) :
    p.coeff.support ⊆ (p * q).coeff.support := by
  classical
  intro t ht
  apply Finsupp.mem_support_iff.mpr
  apply Nat.ne_of_gt
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  have ht' : 0 < p.coeff t := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht)
  have hterm : p.coeff t * q.coeff (-t + t) ≤
      ∑ u ∈ p.coeff.support, p.coeff u * q.coeff (-u + t) :=
    Finset.single_le_sum (f := fun u => p.coeff u * q.coeff (-u + t))
      (fun _ _ => Nat.zero_le _) ht
  rw [neg_add_cancel] at hterm
  exact (Nat.mul_pos ht' hq).trans_le hterm

/-- Integer support descends through a factorization with arbitrary symmetric real exponents. -/
theorem integerSupport_factors {p q : RealSum} (hp : Symmetric p) (hq : Symmetric q)
    (hop : Odd (augmentation p)) (hoq : Odd (augmentation q))
    (hm : IntegerSupport (p * q)) : IntegerSupport p ∧ IntegerSupport q := by
  constructor
  · exact fun t ht => hm t (support_subset_mul_of_center_pos (center_pos_of_odd hq hoq) ht)
  · rw [mul_comm] at hm
    exact fun t ht => hm t (support_subset_mul_of_center_pos (center_pos_of_odd hp hop) ht)

/-- Embed the integer-exponent subalgebra into the full real-exponent algebra. -/
def integerToReal : AddMonoidAlgebra ℕ ℤ →+* RealSum :=
  AddMonoidAlgebra.mapDomainRingHom ℕ (Int.castAddHom ℝ)

theorem integerToReal_injective : Function.Injective integerToReal :=
  AddMonoidAlgebra.mapDomain_injective Int.cast_injective

@[simp] theorem coeff_integerToReal (p : AddMonoidAlgebra ℕ ℤ) (a : ℤ) :
    (integerToReal p).coeff (a : ℝ) = p.coeff a :=
  Finsupp.mapDomain_apply_of_injective Int.cast_injective p.coeff a

theorem integerSupport_iff_range (p : RealSum) :
    IntegerSupport p ↔ p ∈ Set.range integerToReal := by
  constructor
  · intro hp
    have hm : p.coeff ∈ Set.range (Finsupp.mapDomain ((↑) : ℤ → ℝ)) :=
      (Finsupp.mem_range_mapDomain_iff ((↑) : ℤ → ℝ) Int.cast_injective p.coeff).mpr fun t ht => by
        by_contra h
        exact ht (hp t (Finsupp.mem_support_iff.mpr h))
    rcases hm with ⟨q, hq⟩
    exact ⟨AddMonoidAlgebra.ofCoeff q, AddMonoidAlgebra.coeff_injective hq⟩
  · rintro ⟨q, rfl⟩ t ht
    by_contra h
    have hz : (integerToReal q).coeff t = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ h
    exact Finsupp.mem_support_iff.mp ht hz

/-- Descend both factors and their product equation to the integer-exponent algebra. -/
theorem factorization_descends {p q : RealSum} {b : AddMonoidAlgebra ℕ ℤ}
    (hp : Symmetric p) (hq : Symmetric q)
    (hop : Odd (augmentation p)) (hoq : Odd (augmentation q))
    (hm : p * q = integerToReal b) :
    ∃ p' q' : AddMonoidAlgebra ℕ ℤ,
      integerToReal p' = p ∧ integerToReal q' = q ∧ p' * q' = b := by
  have hs : IntegerSupport (p * q) := by
    rw [hm, integerSupport_iff_range]
    exact ⟨b, rfl⟩
  obtain ⟨hsp, hsq⟩ := integerSupport_factors hp hq hop hoq hs
  obtain ⟨p', rfl⟩ := (integerSupport_iff_range p).mp hsp
  obtain ⟨q', rfl⟩ := (integerSupport_iff_range q).mp hsq
  exact ⟨p', q', rfl, rfl, integerToReal_injective ((map_mul _ _ _).trans hm)⟩

end

end VegaCoso
