/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSampleBits
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSampleBits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each rational interpolation multiplier is the reciprocal of a nonzero signed integer with at most k squared plus one magnitude bits. The bound also covers the empty product at k equal to zero. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueInterpolation

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSampleBits
open Finset KleinOctantSATFirstTrueInterpolation
set_option autoImplicit false
variable {k : ℕ}

def denominator (j : Fin (k+1)) : ℤ := ∏ h ∈ univ.erase j, ((j.val : ℤ) - h.val)

theorem denominator_ne (j : Fin (k+1)) : denominator j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro h hh
  apply sub_ne_zero.mpr
  intro eq
  exact (mem_erase.mp hh).1 (Fin.ext (Int.natCast_inj.mp eq).symm)

theorem reciprocal (j : Fin (k+1)) : multiplier j = ((denominator j : ℤ) : ℚ)⁻¹ := by
  simp [multiplier,denominator]

theorem magnitude (j : Fin (k+1)) : (denominator j).natAbs ≤ k^k := by
  unfold denominator
  change Int.natAbsHom _ ≤ _
  rw [map_prod]
  have bound (h : Fin (k+1)) : Int.natAbsHom ((j.val : ℤ) - h.val) ≤ k :=
    Int.natAbs_coe_sub_coe_le_of_le (by omega) (by omega)
  have le := Finset.prod_le_prod (s:=univ.erase j) (fun h _ => bound h)
  simpa only [prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,Nat.add_sub_cancel] using le

theorem bits (j : Fin (k+1)) : (denominator j).natAbs.size ≤ k*k+1 := by
  rw [Nat.size_le]
  have le := (magnitude j).trans (Nat.pow_le_pow_left k.lt_two_pow_self.le k)
  rw [←pow_mul] at le
  rw [pow_succ]
  have pos : 0 < 2^(k*k) := by positivity
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSampleBits
