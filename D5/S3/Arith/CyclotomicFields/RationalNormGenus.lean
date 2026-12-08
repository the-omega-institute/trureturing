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

/-- The literal two local coordinate identity: equal anti characters force
both coordinates of a rational uniformizer decomposition to be its half. -/
theorem paired_uniformizer_half {R : Type*} [CommRing R]
    (r a b d : R) (hr : r+r=1) (ha : a-b=0) (hs : a+b=d) :
    a=r*d ∧ b=r*d := by
  constructor
  · linear_combination r*ha + r*hs - a*hr
  · linear_combination -r*ha + r*hs - b*hr

section Rotation
variable {M : Type*} [AddCommGroup M]

/-- Any rotation-invariant additive character kills a normalized Cayley
rotation, stated on its actual product with the invertible denominator. -/
theorem invariant_character_kills_cayley {C : Type*} [AddCommGroup C]
    (rot u : M →+ M) (χ : M →+ C)
    (hχ : ∀ x, χ (rot x) = χ x)
    (hden : Function.Surjective fun x => rot x + x)
    (hu : ∀ x, u (rot x + x)=rot x-x) :
    ∀ y, χ (u y)=0 := by
  intro y
  obtain ⟨x,rfl⟩ := hden y
  rw [hu, map_sub, hχ, sub_self]

/-- If the primitive even generator is normalized to character value one,
a full actual even multiplication relation forces the coefficient to vanish
modulo the full character order. -/
theorem full_coefficient_divisible (m : ℕ) (a : ℤ) (z : M)
    (rot u : M →+ M) (χ : M →+ ZMod m)
    (hχ : ∀ x, χ (rot x) = χ x)
    (hden : Function.Surjective fun x => rot x + x)
    (hu : ∀ x, u (rot x + x)=rot x-x)
    (hz : χ z=1) (hrel : u (u z)=a • z) :
    (m : ℤ) ∣ a := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp
  have h := invariant_character_kills_cayley rot u χ hχ hden hu (u z)
  simpa [hrel, map_zsmul, hz, zsmul_eq_mul] using h

/-- If only the p-multiplied relation is available, exactly one character
digit can be lost. -/
theorem lower_coefficient_divisible (p v : ℕ) (hp : p ≠ 0) (a : ℤ) (z : M)
    (rot u : M →+ M) (χ : M →+ ZMod (p^(v+1)))
    (hχ : ∀ x, χ (rot x) = χ x)
    (hden : Function.Surjective fun x => rot x + x)
    (hu : ∀ x, u (rot x + x)=rot x-x)
    (hz : χ z=1) (hrel : (p:ℤ) • u (u z)=a • ((p:ℤ) • z)) :
    (p:ℤ)^v ∣ a := by
  have h0 := invariant_character_kills_cayley rot u χ hχ hden hu (u z)
  have h1 := congrArg χ hrel
  have h2 : (((p:ℤ)*a : ℤ) : ZMod (p^(v+1))) = 0 := by
    simpa [map_zsmul, h0, hz, zsmul_eq_mul, mul_comm] using h1.symm
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((p:ℤ)*a) (p^(v+1))).mp h2
  push_cast at h3
  rw [pow_succ'] at h3
  exact (mul_dvd_mul_iff_left (by exact_mod_cast hp)).mp h3

/-- Equal rational ideal norms imply that the degree-weighted discrepancy
is in the kernel of the honest additive class character. -/
theorem equal_norm_mate_gap (m : ℕ) (χ : M →+ ZMod m)
    (anchor mate : M) (v : ZMod m)
    (ha : χ anchor=v) (hb : χ mate=2*v) :
    χ (mate - (2:ℕ) • anchor)=0 := by
  rw [map_sub, map_nsmul, ha, hb, two_nsmul, two_mul, sub_self]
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

private def cubic (l b : ℤ) (x : ℤ) := x^3 - 2*l*x - l*b

/-- At the common rational prime 3 the actual cubic models have identical
separable (one, two) residue factors. -/
theorem same_anchor_reduction (x : ZMod 3) :
    x^3 - (2*4051)*x - 4051 =
      (x+1)*(x^2-x-1) ∧
    x^3 - (2*811)*x - (811*31) =
      (x+1)*(x^2-x-1) := by decide +revert

theorem mate_factor_has_no_root (x : ZMod 3) : x^2-x-1 ≠ 0 := by decide +revert

/-- Exact raw conditions for the two off-ℓ discriminant squares at 4051
to be absorbed by the index, not silently treated as ramification. -/
theorem tame_index_checks :
    cubic 4051 1 1 % (7^2)=0 ∧
    cubic 4051 1 5 % (23^2)=0 ∧
    (32*4051-27 : ℤ) = 5*161^2 ∧
    (32*811-27*31^2 : ℤ) = 5 := by decide

/-- These are raw modular powers determining local unit norm obstruction
at the two explicit tame fields. -/
theorem tame_local_norm_values :
    (3 : ZMod 4051)^1350=797 ∧
    (3 : ZMod 811)^270=680 ∧
    (31 : ZMod 811)^270=680 ∧
    (797 : ZMod 4051)≠1 ∧ (680 : ZMod 811)≠1 := by decide

theorem tame_golden_unit_slots :
    (665 : ZMod 4051)^50=2079 ∧ (3387 : ZMod 4051)^50=3786 ∧
    (29 : ZMod 811)^10=7 ∧ (783 : ZMod 811)^10=116 ∧
    (2079 : ZMod 4051)^27=1 ∧ (2079 : ZMod 4051)^9≠1 ∧
    (7 : ZMod 811)^27=1 ∧ (7 : ZMod 811)^9≠1 ∧
    (2079 : ZMod 4051)*3786=1 ∧ (7 : ZMod 811)*116=1 := by decide

end D5.S3.Arith.CyclotomicFields.RationalNormGenus
