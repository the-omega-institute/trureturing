/- GID: D5/S3/Factorization/ArithmeticalCongruence/GrowthRates
   generality: G
   mirror-B: D5/B/S3/Factorization/ArithmeticalCongruence/GrowthRates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   digest: Three asymptotic factorization length rates for every singular arithmetical congruence monoid. -/

import D5.S3.Factorization.ArithmeticalCongruence.Grid
import D5.S3.Factorization.ArithmeticalCongruence.Minima

/-! Growth rates for Question 3.8 of Chapman et al., arXiv:2411.17010v1. -/

set_option autoImplicit false

namespace D5.S3.Factorization.ArithmeticalCongruence.GrowthRates

open Coordinates Lengths Minima Grid
open scoped BigOperators

private theorem support_power_bounds {a b x : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hx : Nonunit a b x) :
    let r := x.primeFactors.card
    ∃ C₁ C₂ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
      n ^ (r - 1) ≤ C₁ * (maxSupport a b (x ^ n)) ^ r ∧
      (maxSupport a b (x ^ n)) ^ r ≤ C₂ * n ^ (r - 1) := by
  classical
  let d := a.gcd b
  let c := b / d
  let r := x.primeFactors.card
  let L := Nat.totient c
  let C := ∑ p ∈ d.primeFactors, (L + 1) * d.factorization p
  let W := x.primeFactorsList.length
  have hr : 0 < r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx.1)
  obtain ⟨hxpos, hdx, hxc⟩ := (nonunit_iff ha hb hidem hd).mp hx
  obtain ⟨hL, _, hperiod⟩ := supported_prime_period ha hb hidem hd hx
  obtain ⟨D, hD, grid⟩ := simultaneous_atom_grid d c x L hd hx.1 hdx hxc hL hperiod
  apply support_power_bounds_of_grid (fun n => maxSupport a b (x ^ n)) r D C W hr hD
  · intro n T hT hfit
    obtain ⟨S, z, hS, hAtoms, hz, hmul⟩ := grid n T hT hfit
    have hza : Nonunit a b z :=
      (nonunit_iff ha hb hidem hd).mpr ⟨by have := hz.1; omega, hz.2⟩
    obtain ⟨f, hf⟩ := exists_factorization (Or.inr hza)
    have hg : IsFactorization a b (x ^ n) (S.val + f) := by
      refine ⟨by simpa only [Multiset.prod_add, hf.1, Finset.prod_val]
        using hmul, ?_⟩
      intro u hu
      rcases Multiset.mem_add.mp hu with hu | hu
      · obtain ⟨hNu, hAu⟩ := hAtoms u hu
        have hbridge {v : ℕ} (hv : Nonunit a b v) : 1 < v ∧ d ∣ v ∧ v ≡ 1 [MOD c] :=
          ⟨hv.1, ((nonunit_iff ha hb hidem hd).mp hv).2⟩
        exact ⟨(nonunit_iff ha hb hidem hd).mpr ⟨by have := hNu.1; omega, hNu.2⟩,
          fun ⟨v, w, hv, hw, heq⟩ => hAu ⟨v, w, hbridge hv, hbridge hw, heq.symm⟩⟩
      · exact hf.2 u hu
    have hsub : S ⊆ (S.val + f).toFinset := by
      intro u hu
      exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hu))
    rw [← hS]
    exact (Finset.card_le_card hsub).trans (support_le_max hg)
  · intro n T
    have hym : x ^ n = 1 ∨ Nonunit a b (x ^ n) := by
      by_cases hn : n = 0
      · left
        simp [hn]
      · exact Or.inr (nonunit_pow hidem hx (Nat.pos_of_ne_zero hn))
    obtain ⟨f, hf, hmax⟩ := max_support_attained hym
    let light := f.toFinset.filter (fun u => u.primeFactorsList.length ≤ T)
    let heavy := f.toFinset.filter (fun u => T < u.primeFactorsList.length)
    have hcard : light.card ≤ C * (T + 1) ^ (r - 1) := by
      apply card_supported_atoms_le ha hb hidem hd hx light T
      intro u hu
      obtain ⟨huf, hul⟩ := Finset.mem_filter.mp hu
      refine ⟨hf.2 u (Multiset.mem_toFinset.mp huf), ?_, hul⟩
      have hsub := Nat.primeFactors_mono (atom_dvd hf huf) (pow_ne_zero n hxpos.ne')
      apply hsub.trans
      cases n <;> simp [Nat.primeFactors_pow_succ]
    have hsplit : light.card + heavy.card = f.toFinset.card := by
      simpa only [light, heavy, not_le] using
        (Finset.card_filter_add_card_filter_not
          (s := f.toFinset) (fun u => u.primeFactorsList.length ≤ T))
    refine ⟨heavy.card, ?_, ?_⟩
    · rw [← hmax]
      simpa only [supportLength, ← hsplit] using Nat.add_le_add_right hcard heavy.card
    · calc
        T * heavy.card = ∑ _ ∈ heavy, T := by simp [mul_comm]
        _ ≤ ∑ u ∈ heavy, f.count u * u.primeFactorsList.length := by
          apply Finset.sum_le_sum
          intro u hu
          obtain ⟨huf, hut⟩ := Finset.mem_filter.mp hu
          have hcount : 1 ≤ f.count u :=
            Multiset.count_pos.mpr (Multiset.mem_toFinset.mp huf)
          exact hut.le.trans (by
            simpa using Nat.mul_le_mul_right u.primeFactorsList.length hcount)
        _ ≤ ∑ u ∈ f.toFinset, f.count u * u.primeFactorsList.length :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = n * W := (weight_sum hf).trans (weight_pow hxpos.ne' n)

/-- Chapman et al., Question 3.8. For a fixed nonunit the maximum support
has order n^((r-1)/r), where r is its number of distinct rational primes.
Both minimum lengths are linear in the local case and uniformly bounded
in the global case. Natural power inequalities encode the first order. -/
theorem three_growth_rates {a b x : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hidem : a * a ≡ a [MOD b])
    (hd : 1 < a.gcd b) (hx : Nonunit a b x) :
    let r := x.primeFactors.card
    let q := (a.gcd b).primeFactors.card
    (∃ C₁ C₂ N : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < N ∧ ∀ n : ℕ, N ≤ n →
      n ^ (r - 1) ≤ C₁ * (maxSupport a b (x ^ n)) ^ r ∧
      (maxSupport a b (x ^ n)) ^ r ≤ C₂ * n ^ (r - 1)) ∧
    (q = 1 → ∃ C E : ℕ, 0 < C ∧ 0 < E ∧ ∀ n : ℕ, 0 < n →
      n ≤ C * minMaxMultiplicity a b (x ^ n) ∧
      minMaxMultiplicity a b (x ^ n) ≤ minLength a b (x ^ n) ∧
      minLength a b (x ^ n) ≤ E * n) ∧
    (2 ≤ q → ∃ C : ℕ, 0 < C ∧ ∀ y : ℕ, Nonunit a b y →
      1 ≤ minMaxMultiplicity a b y ∧
      minMaxMultiplicity a b y ≤ minLength a b y ∧ minLength a b y ≤ C) :=
  ⟨support_power_bounds ha hb hidem hd hx, local_minima ha hb hidem hd hx,
    global_minima ha hb hidem hd⟩

end D5.S3.Factorization.ArithmeticalCongruence.GrowthRates
