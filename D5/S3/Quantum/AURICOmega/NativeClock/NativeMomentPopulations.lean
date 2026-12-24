/- GID: D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The small-prime moment thresholds and the eventual radix criterion for native circle populations. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeLocalCircle
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.OfFn
import D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation

/-!
Feasible address counts form an additive submonoid.

The first and second moments force two and three at their respective sharp thresholds.

[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
[Author's proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section

open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open PrimeLocalCircle

namespace NativeMomentPopulations

/-- Speeds lie in the open support of the uniform target. -/
def InteriorNative (x : ℚ) : Prop := Native x ∧ (8*x-4)^2 < 7

/-- A population fits precisely the stated uniform raw moments through degree d. -/
def HasMoments (d : ℕ) (xs : List ℚ) : Prop :=
  (∀ x ∈ xs, InteriorNative x) ∧
  ∀ k ≤ d, (xs.map (· ^ k)).sum = (xs.length : ℚ) * nativeTargetMoment k

/-- Feasible address counts, with the empty list as the additive identity. -/
def addressCounts (d : ℕ) : AddSubmonoid ℕ where
  carrier := {n | ∃ xs, xs.length = n ∧ HasMoments d xs}
  zero_mem' := ⟨[],rfl,by simp [HasMoments]⟩
  add_mem' := by
    rintro m n ⟨xs, rfl, hx, hxs⟩ ⟨ys, rfl, hy, hys⟩
    refine ⟨xs ++ ys, List.length_append, ?_, ?_⟩
    · intro x hm
      exact (List.mem_append.mp hm).elim (hx x) (hy x)
    · intro k hk
      simp only [List.map_append, List.sum_append, hxs k hk, hys k hk, List.length_append,
        Nat.cast_add, add_mul]

theorem addressCounts_anti : Antitone addressCounts := by
  rintro a b hab k ⟨xs, rfl, hx, hxs⟩
  exact ⟨xs, rfl, hx, fun j hj => hxs j (hj.trans hab)⟩

/-- Eventual attainability of every sufficiently large multiple of the
population gcd follows from Mathlib's additive-closure theorem. -/
private theorem eventually_multiple_of_population_gcd (d : ℕ) :
    ∃ N, ∀ n ≥ N, Nat.setGcd (addressCounts d : Set ℕ) ∣ n → n ∈ addressCounts d := by
  obtain ⟨N,hN⟩ := Nat.exists_mem_closure_of_ge (addressCounts d : Set ℕ)
  rw [AddSubmonoid.closure_eq] at hN
  exact ⟨N,hN⟩

/-- At a degree with a positive population, existence of a positive base
power and membership of every sufficiently large power are each equivalent
to base divisibility by all the prime divisors of the population gcd. -/
theorem radix_iff (d B : ℕ) (hB : 2 ≤ B)
    (hpositive : ∃ n ∈ addressCounts d, 0 < n) :
    ((∃ h : ℕ, 0 < h ∧ B^h ∈ addressCounts d) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.setGcd (addressCounts d : Set ℕ) → p ∣ B) ∧
    ((∃ h₀ : ℕ, ∀ h ≥ h₀, B^h ∈ addressCounts d) ↔
      ∀ p : ℕ, p.Prime → p ∣ Nat.setGcd (addressCounts d : Set ℕ) → p ∣ B) := by
  let g := Nat.setGcd (addressCounts d : Set ℕ)
  have prime_for_base {h : ℕ} (hh : B^h ∈ addressCounts d) {p : ℕ}
      (hp : p.Prime) (hd : p ∣ g) : p ∣ B :=
    hp.dvd_of_dvd_pow (hd.trans (Nat.setGcd_dvd_of_mem hh))
  have eventually_of_primes (hprimes : ∀ p : ℕ, p.Prime → p ∣ g → p ∣ B) :
      ∃ h₀ : ℕ, 0 < h₀ ∧ ∀ h ≥ h₀, B^h ∈ addressCounts d := by
    have hg : g ≠ 0 := by
      intro he
      obtain ⟨n,hn,hnpos⟩ := hpositive
      have hgn : g ∣ n := Nat.setGcd_dvd_of_mem hn
      exact hnpos.ne' (zero_dvd_iff.mp (he ▸ hgn))
    have hdiv : g ∣ B^g := by
      apply (Nat.dvd_pow_self_iff hg (by omega)).mpr
      intro p hp
      obtain ⟨hprime,hpg,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hprime, hprimes p hprime hpg, by omega⟩
    obtain ⟨C,hC⟩ := eventually_multiple_of_population_gcd d
    refine ⟨g+C+1,by omega,fun h hh => ?_⟩
    have hgrowth : h < B^h :=
      (Nat.lt_two_pow_self (n := h)).trans_le (Nat.pow_le_pow_left hB h)
    exact hC (B^h) (by omega) (hdiv.trans (pow_dvd_pow B (by omega)))
  constructor
  · constructor
    · rintro ⟨h,_,hh⟩ p hp hd
      exact prime_for_base hh hp hd
    · intro h
      obtain ⟨h₀, hp, hh⟩ := eventually_of_primes h
      exact ⟨h₀,hp,hh h₀ le_rfl⟩
  · constructor
    · rintro ⟨h,hh⟩ p hp hd
      exact prime_for_base (hh h le_rfl) hp hd
    · intro h
      obtain ⟨h₀,_,hh⟩ := eventually_of_primes h
      exact ⟨h₀,hh⟩


end NativeMomentPopulations

open Finset
open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
open PrimeLocalCircle NativeMomentPopulations

namespace NativeMomentPopulations

private theorem native_local (p : ℕ) (hp : p.Prime) (hp384 : p ∣ 384) {x : ℚ}
    (hx : Native x) : x ∈ localRationals p hp := by
  obtain ⟨den, a, _, hcoprime, hmul, _⟩ := native_circle_denominator hx
  have hden : ¬p ∣ den := by
    intro h
    exact hp.ne_one (Nat.dvd_one.mp (hcoprime.gcd_eq_one ▸ Nat.dvd_gcd h hp384))
  have hden_ne : (den : ℚ) ≠ 0 := by
    exact_mod_cast fun h : den = 0 => hden (h ▸ dvd_zero p)
  have hratio : x = (a : ℚ)/den := (eq_div_iff hden_ne).mpr hmul
  have hd := Rat.den_dvd a (den : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← hratio] at hd
  intro hxden
  exact hden (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr hxden).trans hd))

private theorem scaled_moment_dvd {p : ℕ} [Fact p.Prime] (hp384 : p ∣ 384)
    {d N k num den : ℕ} (hk : k ≤ d) (hden : p ∣ den) (hnum : ¬p ∣ num)
    (hm : (den : ℚ) * nativeTargetMoment k = num) (hN : N ∈ addressCounts d) : p ∣ N := by
  classical
  obtain ⟨xs,rfl,hx,hxs⟩ := hN
  let R := localRationals p (Fact.out : p.Prime)
  let y (i : Fin xs.length) : R :=
    ⟨xs[i.val],native_local p Fact.out hp384 (hx _ (List.getElem_mem i.isLt)).1⟩
  have hsum : ∑ i : Fin xs.length, xs[i.val]^k = (xs.length : ℚ)*nativeTargetMoment k := by
    rw [← List.sum_ofFn]
    rw [List.ofFn_getElem_eq_map xs (fun x : ℚ => x^k)]
    exact hxs k hk
  have heq : (den : R) * (∑ i, y i^k) = (xs.length : R)*(num : R) := by
    apply Subtype.ext
    change R.subtype ((den : R) * _) = R.subtype ((xs.length : R) * _)
    simp only [map_mul, map_sum, map_pow, map_natCast]
    change (den : ℚ)*(∑ i : Fin xs.length, xs[i.val]^k) = (xs.length : ℚ)*num
    rw [hsum,mul_left_comm,hm]
  have hz := congrArg (reduce : R →+* ZMod p) heq
  simp only [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff den p).mpr hden,
    zero_mul] at hz
  have hn : (num : ZMod p) ≠ 0 := fun h => hnum ((ZMod.natCast_eq_zero_iff num p).mp h)
  exact (ZMod.natCast_eq_zero_iff xs.length p).mp ((mul_eq_zero.mp hz.symm).resolve_right hn)

private theorem moment_zero : nativeTargetMoment 0 = 1 := by
  norm_num [nativeTargetMoment,Finset.sum_range_succ]

private theorem moment_one : nativeTargetMoment 1 = 1/2 := by
  norm_num [nativeTargetMoment,Finset.sum_range_succ]

private theorem moment_two : nativeTargetMoment 2 = 55/192 := by
  norm_num [nativeTargetMoment,Finset.sum_range_succ]

private theorem interior_4_7 : InteriorNative (clock 4 7) := by
  refine ⟨⟨4,7,by decide,by decide,by decide,rfl⟩,?_⟩
  norm_num [clock]

private theorem interior_2_3 : InteriorNative (clock 2 3) := by
  refine ⟨⟨2,3,by decide,by decide,by decide,rfl⟩,?_⟩
  norm_num [clock]

/-- The first moment forces two. A single interior native speed witnesses degree zero. -/
theorem two_onset :
    (∀ N ∈ addressCounts 1, 2 ∣ N) ∧ 1 ∈ addressCounts 0 := by
  constructor
  · intro N hN
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact scaled_moment_dvd (p := 2) (d := 1) (k := 1) (num := 1) (den := 2)
      (by decide) le_rfl dvd_rfl (by decide) (by rw [moment_one]; norm_num) hN
  · refine ⟨[clock 4 7],rfl,?_,?_⟩
    · intro x hx
      simpa only [List.mem_singleton.mp hx] using interior_4_7
    · intro k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      norm_num [moment_zero]

/-- The second moment forces three. The fixed 64-address rule already matches degree one. -/
theorem three_onset :
    (∀ N ∈ addressCounts 2, 3 ∣ N) ∧ 64 ∈ addressCounts 1 ∧ ¬3 ∣ (64:ℕ) := by
  constructor
  · intro N hN
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact scaled_moment_dvd (p := 3) (d := 2) (k := 2) (num := 55) (den := 192)
      (by decide) le_rfl (by decide) (by decide) (by rw [moment_two]; norm_num) hN
  · refine ⟨?_,by decide⟩
    refine ⟨List.replicate 60 (clock 4 7) ++ List.replicate 4 (clock 2 3),
      by simp,?_,?_⟩
    · intro x hx
      simp only [List.mem_append,List.mem_replicate] at hx
      rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact interior_4_7
      · exact interior_2_3
    · intro k hk
      interval_cases k <;>
        norm_num [List.length_replicate,List.length_append,List.map_append,List.map_replicate,
          List.sum_append,List.sum_replicate,nsmul_eq_mul,clock,moment_zero,moment_one]


end NativeMomentPopulations

end

end D5.S3.Quantum.AURICOmega.NativeClock
