/- GID: D5/S3/Analytic/PetojevicTamura/Sieve/DyadicPrimeSieve
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dyadic Prime Sieve. -/

module

public import D5.S3.Analytic.PetojevicTamura.Sieve.OddSquarefreeHarmonic
public import D5.S3.Analytic.PetojevicTamura.Sieve.ProgressionRemainder
public import D5.S3.Analytic.PetojevicTamura.Sieve.SelbergRemainder
public import D5.S3.Analytic.PetojevicTamura.Sieve.SelbergWeights
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace PetojevicTamura

/-- Every dyadic residue has the same prime-count bound at a fixed cutoff. -/
public theorem dyadic_prime_count_le (X n r z : ℕ) (hz : 1 ≤ z) :
    (#{p ∈ (Ioc 0 X).filter (fun p ↦ p ≡ r [MOD 2 ^ n]) | p.Prime} : ℝ) ≤
      z + ((X : ℝ) / ((2 ^ n : ℕ) : ℝ)) * (18 / Real.log ((z : ℝ) + 1)) +
        (z : ℝ) ^ 4 := by
  classical
  let T := (Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ Odd p)
  let P := ∏ p ∈ T, p
  have hP : Squarefree P := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq ↦ ?_)
      (fun p hp ↦ (mem_filter.mp hp).2.1.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).2 hpq
  have hPodd : Odd P := Nat.coprime_two_left.mp
    (Nat.Coprime.prod_right fun p hp ↦ (mem_filter.mp hp).2.2.coprime_two_left)
  let D := P.divisors.filter (· ≤ z)
  have hD : D = (Icc 1 z).filter (fun d ↦ Odd d ∧ Squarefree d) := by
    ext d
    simp only [D, mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hdz⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hP.ne_zero), hdz⟩,
        (Nat.coprime_two_left.mp (hPodd.coprime_two_left.coprime_dvd_right hd)),
        Squarefree.squarefree_of_dvd hd hP⟩
    · rintro ⟨⟨hdpos, hdz⟩, hodd, hsq⟩
      refine ⟨⟨?_, hP.ne_zero⟩, hdz⟩
      have hsub : d.primeFactors ⊆ T := by
        intro p hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        have hp' := Nat.prime_of_mem_primeFactors hp
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le, (Nat.le_of_dvd hdpos hpd).trans hdz⟩,
          hp', Nat.coprime_two_left.mp (hodd.coprime_two_left.coprime_dvd_right hpd)⟩
      dsimp only [P]
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact prod_dvd_prod_of_subset _ _ _ hsub
  obtain ⟨w, hw1, hw, hmain⟩ := exists_selberg_weights hP hz
  change (∀ d ∈ D, |w d| ≤ d) at hw
  let G := ∑ d ∈ D, (d.totient : ℝ)⁻¹
  change (∑ d ∈ D, ∑ e ∈ D, w d * w e / (d.lcm e : ℝ)) = G⁻¹ at hmain
  let A := (Ioc 0 X).filter (fun p ↦ p ≡ r [MOD 2 ^ n])
  let Y := (X : ℝ) / ((2 ^ n : ℕ) : ℝ)
  have htotal := divisor_square_sum_le A D w Y (hD ▸ filter_subset _ _) hw (by
    intro d hd e he
    have hde : d.lcm e ∣ P := Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
    exact dyadic_divisor_count_error X r n
      (Nat.coprime_two_left.mp (hPodd.coprime_two_left.coprime_dvd_right hde)))
  rw [hmain] at htotal
  have hG : Real.log ((z : ℝ) + 1) ≤ 18 * G := by
    rw [show G = ∑ d ∈ D, (d.totient : ℝ)⁻¹ from rfl, hD]
    exact log_le_odd_selberg_denominator z
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hlog : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by linarith)
  have hGpos : 0 < G := by linarith
  have hi : G⁻¹ ≤ 18 / Real.log ((z : ℝ) + 1) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hGpos hlog, one_mul]
    exact hG
  have hsmall : (#{p ∈ A | p.Prime ∧ p ≤ z} : ℝ) ≤ z := by
    have hsub : A.filter (fun p ↦ p.Prime ∧ p ≤ z) ⊆ Icc 1 z := by
      intro p hp
      obtain ⟨hp, _, hpz⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1, hpz⟩
    exact_mod_cast (card_le_card hsub).trans_eq (show (Icc 1 z).card = z by simp)
  have hlarge : (#{p ∈ A | p.Prime ∧ z < p} : ℝ) ≤
      ∑ p ∈ A, (∑ d ∈ D, if d ∣ p then w d else 0) ^ 2 := by
    rw [show (#{p ∈ A | p.Prime ∧ z < p} : ℝ) =
        ∑ p ∈ A.filter (fun p ↦ p.Prime ∧ z < p), (1 : ℝ) by simp, sum_filter]
    apply sum_le_sum
    intro p _
    by_cases hp : p.Prime ∧ z < p
    · rw [ite_eq_left hp]
      have h1 : 1 ∈ D := by simp [D, hP.ne_zero, hz]
      have hterm : (∑ d ∈ D, if d ∣ p then w d else 0) = w 1 := by
        calc
          _ = ∑ d ∈ D, if d = 1 then w d else 0 := by
            refine sum_congr rfl fun d hd ↦ ?_
            have hdz : d ≤ z := (mem_filter.mp hd).2
            have heq : d ∣ p ↔ d = 1 := by
              rw [Nat.dvd_prime hp.1]
              exact or_iff_left_of_imp (fun h ↦ (hp.2.not_ge (h ▸ hdz)).elim)
            simp only [heq]
          _ = _ := by rw [sum_ite_eq' D 1 w, ite_eq_left h1]
      rw [hterm, hw1, one_pow]
    · rw [ite_eq_right hp]
      exact sq_nonneg _
  have hsplit : (#{p ∈ A | p.Prime} : ℝ) =
      (#{p ∈ A | p.Prime ∧ p ≤ z} : ℝ) + (#{p ∈ A | p.Prime ∧ z < p} : ℝ) := by
    exact_mod_cast (show _ = _ from by
      simpa only [filter_filter, and_comm, not_le] using
        (card_filter_add_card_filter_not (s := A.filter Nat.Prime) (p := (· ≤ z))).symm)
  change (#{p ∈ A | p.Prime} : ℝ) ≤ _
  rw [hsplit]
  linarith only [hsmall, hlarge, htotal, mul_le_mul_of_nonneg_left hi
    (show 0 ≤ Y from by dsimp [Y]; positivity)]

end PetojevicTamura
