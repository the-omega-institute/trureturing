/- GID: D5/S3/Combinatorics/IntegerTilings/TilingChineseRemainder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/TilingChineseRemainder
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Identify residues with their prime-power coordinates. -/
import D5.S3.Combinatorics.IntegerTilings.IntegerTilingPeriodicity
import Mathlib.Data.ZMod.QuotientRing

/-!
# Chinese remainder coordinates for cyclic tilings

The addition bijection is transported to the product of prime-power groups,
with each coordinate equal to reduction modulo that prime power.
-/

namespace BKTCyclic

open Function

/-- Each prime-power CRT coordinate is reduction from the full modulus. -/
theorem prime_power_coordinate {N : ℕ} (hN : N ≠ 0) (z : ZMod N) (q : N.primeFactors) :
    ZMod.equivPi N hN z q =
      ZMod.castHom (Nat.ordProj_dvd N (q : ℕ)) (ZMod ((q : ℕ) ^ N.factorization q)) z := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, map_intCast]
  rfl

end BKTCyclic
