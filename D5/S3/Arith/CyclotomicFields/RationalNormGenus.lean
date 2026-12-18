/- GID: D5/S3/Arith/CyclotomicFields/RationalNormGenus
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/RationalNormGenus
   mirror-E: none(waiver:exact-rational-norm-genus-coordinates)
   anchors: []
   utility: none
   digest: Diagonal local character quotient and exact Cayley obstructions with a tame cubic comparison. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace D5.S3.Arith.CyclotomicFields.RationalNormGenus

/-- The two identical local Artin coordinates can be split intrinsically
into anti and plus coordinates. The common S-unit relation belongs to plus. -/
theorem diagonal_relation_iff {R : Type*} [CommRing R]
    (r c x y x' y' : R) (hr : r+r=1) :
    (∃ t, x-x'=t*c ∧ y-y'=t*c) ↔
    x-y=x'-y' ∧ (∃ t, x+y-(x'+y')=t*c) := by
  constructor
  · rintro ⟨t,hx,hy⟩
    refine ⟨?_, t+t, ?_⟩
    · linear_combination hx - hy
    · linear_combination hx + hy
  · rintro ⟨ha,t,hs⟩
    refine ⟨r*t,?_,?_⟩
    · linear_combination r*ha + r*hs - (x-x')*hr
    · linear_combination -r*ha + r*hs - (y-y')*hr

section Rotation
variable {M : Type*} [AddCommGroup M]

/-- Exact third difference. This is the nilpotence supplier for the
genuinely localized tame cubic class group, not a modulo-only identity. -/
theorem cubic_difference (rot : M →+ M) (hr : ∀ x, rot (rot (rot x))=x)
    (x : M) :
    let d := rot - AddMonoidHom.id M
    d (d (d x)) = (3:ℤ) • (rot x - rot (rot x)) := by
  dsimp
  simp only [map_sub, hr, zsmul_sub]
  abel

/-- If cubic differences are surjective and the group has bounded
3-primary exponent, its zero genus quotient forces the full group trivial. -/
theorem cubic_coinvariant_zero (rot : M →+ M) (hr : ∀ x, rot (rot (rot x))=x)
    (k : ℕ) (hexp : ∀ x : M, ((3:ℤ)^k) • x=0)
    (hs : Function.Surjective fun x => rot x-x) : ∀ x : M, x=0 := by
  let d := rot - AddMonoidHom.id M
  let f := d.comp (d.comp d)
  have hd : Function.Surjective d := hs
  have hf : Function.Surjective f := hd.comp (hd.comp hd)
  have hdiv : ∀ j (x : M), ∃ y : M, (f^[j]) x=((3:ℤ)^j) • y := by
    intro j
    induction j with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ j ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      refine ⟨rot y-rot (rot y),?_⟩
      rw [Function.iterate_succ_apply',hy,map_zsmul]
      change ((3:ℤ)^j) • d (d (d y)) = ((3:ℤ)^(j+1)) • _
      rw [cubic_difference rot hr,smul_smul,pow_succ]
  intro x
  obtain ⟨w, hw⟩ := hf.iterate k x
  obtain ⟨y, hy⟩ := hdiv k w
  rw [←hw,hy,hexp]
end Rotation

/-- The scalar part of the rank-two Cayley coinvariants is exactly
Z/gcd(m,a): reduction is onto and its kernel is precisely the actual
even component of the Cayley image. -/
theorem rank_two_coinvariant_kernel (m : ℕ) (a : ℤ)
    (hm : Int.gcd a m ∣ m) :
    Function.Surjective (ZMod.castHom hm (ZMod (Int.gcd a m))) ∧
    (∀ z : ZMod m,
      ZMod.castHom hm (ZMod (Int.gcd a m)) z = 0 ↔
        ∃ q : ZMod m, z = (a : ZMod m)*q) := by
  refine ⟨ZMod.castHom_surjective hm, ?_⟩
  intro z
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective z
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨(Int.gcdA a m*k : ℤ), ?_⟩
    have h : d = (a*Int.gcdA a m*k) + ((m:ℤ)*(Int.gcdB a m*k)) := by
      rw [hk, Int.gcd_eq_gcd_ab]
      ring
    conv_lhs => rw [h]
    push_cast
    simp [mul_assoc]
  · rintro ⟨q,hq⟩
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective q
    have he : ((d-a*t : ℤ) : ZMod m)=0 := by
      push_cast
      rw [hq,sub_self]
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    have h₁ : (Int.gcd a m : ℤ) ∣ d-a*t := (Int.gcd_dvd_right a m).trans hd
    have h₂ : (Int.gcd a m : ℤ) ∣ a*t := dvd_mul_of_dvd_left (Int.gcd_dvd_left a m) _
    have h := dvd_add h₁ h₂
    rwa [sub_add_cancel] at h

end D5.S3.Arith.CyclotomicFields.RationalNormGenus
