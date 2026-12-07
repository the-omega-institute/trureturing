/- GID: D5/S3/Combinatorics/CyclicDifferenceSets/OrderCriterion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/CyclicDifferenceSets/OrderCriterion
   mirror-E: none(waiver:symbolic-cyclic-difference-proof)
   anchors: []
   utility: none
   digest: The four doubling marks occur up to affine equivalence exactly at even orders at least eight. -/

import D5.S3.Combinatorics.CyclicDifferenceSets.DoublingChain
import D5.S3.Combinatorics.CyclicDifferenceSets.UnitExistence
import D5.S3.Combinatorics.CyclicDifferenceSets.UnitArithmetic

namespace D5.S3.Combinatorics.CyclicDifferenceSets

/-- Every doubling-closed cyclic perfect difference set of even order at least
eight contains an invertible residue. -/
theorem has_unit_of_even_order {q : ℕ} (hq : 8 ≤ q) (he : Even q)
    {D : Finset (Residue q)} (hD : Perfect D)
    (hclosed : ∀ x ∈ D, 2 * x ∈ D) :
    ∃ x ∈ D, IsUnit x := by
  let v := modulus q
  let P := v.primeFactors
  have hv : v = q * q + q + 1 := rfl
  have hv₁ : 1 < v := by
    rw [hv]
    omega
  have hcard : D.card = q + 1 := card_of_order hD (by omega) (ZMod.card v)
  have hP₁ : 1 ≤ P.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hv₁)
  by_cases hPone : P.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hPone
    have hpP : p ∈ P := by simp [hp]
    have hpprime := Nat.prime_of_mem_primeFactors hpP
    have hpow : v = p ^ v.primeFactorsList.length := by
      refine Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun {a} ha hadvd => ?_)
      have haP : a ∈ P := ha.mem_primeFactors hadvd (by omega)
      simpa [hp] using haP
    have hlen : 0 < v.primeFactorsList.length := by
      by_contra! hz
      have hz' : v.primeFactorsList.length = 0 := by omega
      rw [hz', pow_zero] at hpow
      omega
    exact has_unit_of_modulus_prime_power hpprime hlen hpow hD
  by_cases hPsmall : P.card ≤ 9
  · obtain h16 | hbound := prime_sum_bound_of_middle_support hq he
        (show 2 ≤ P.card by omega) hPsmall
    · subst q
      exact has_unit_order_16 hD hclosed
    · exact exists_unit_of_prime_sum hv hcard hD hbound
  · have hbound := prime_product_bound_of_large_support
        (show 10 ≤ P.card by omega)
    have hc := unit_count_lower hv hcard hD
    have hpos : (0 : ℝ) < ((D.filter IsUnit).card : ℝ) := lt_of_lt_of_le (sub_pos.mpr hbound) hc
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (D.filter IsUnit).card by exact_mod_cast hpos)
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-- The four doubling marks occur in an affine image at every even order at least eight. -/
private theorem affineContains_of_even_order {q : ℕ} (hq : 8 ≤ q) (he : Even q)
    {D : Finset (Residue q)} (hD : Perfect D) : AffineContains D := by
  obtain ⟨s, hs, _⟩ := existsUnique_double_shift_cyclic (by omega) he hD
  have hD' : Perfect (D.image (fun y => y - s)) := by
    simpa [sub_eq_add_neg] using perfect_affine_image hD 1 (-s)
  obtain ⟨d, hd, hu⟩ := has_unit_of_even_order hq he hD' (double_closed_translate hs)
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hd
  apply affineContains_of_unit_in_double_shift hq hs _ hu
  rwa [← heq, sub_add_cancel]

/-- For each cyclic perfect difference set, an affine image contains the four distinct
residues one, two, four and eight exactly at even orders at least eight. -/
theorem affineContains_iff_even_and_eight_le {q : ℕ} (hq : 2 ≤ q) {D : Finset (Residue q)} (hD : Perfect D) :
    AffineContains D ↔ Even q ∧ 8 ≤ q :=
  ⟨fun h => necessary_of_affineContains hq hD h,
    fun ⟨he, hq₈⟩ => affineContains_of_even_order hq₈ he hD⟩

end D5.S3.Combinatorics.CyclicDifferenceSets
