/- GID: D5/S3/Algebra/KernelMultiplicationLocalization
   generality: G
   mirror-B: D5/B/S3/Algebra/KernelMultiplicationLocalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A mixed-prime integer submodule of the rational plane is KM but its localization at thirty is free of rank two and fails KM. -/

import D5.S3.Algebra.KernelMultiplicationRank
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace D5.S3.Algebra.KernelMultiplicationLocalization

open KernelMultiplicationRank

set_option autoImplicit false

/-- The subring of rationals whose reduced denominator divides some power of a. -/
def denomRing (a : ℕ) : Subring ℚ where
  carrier := {x | ∃ n : ℕ, x.den ∣ a ^ n}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, (Rat.add_den_dvd x y).trans (by rw [pow_add]; exact Nat.mul_dvd_mul hm hn)⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, (Rat.mul_den_dvd x y).trans (by rw [pow_add]; exact Nat.mul_dvd_mul hm hn)⟩
  neg_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by simpa using hm⟩

private theorem denom_mono {a b : ℕ} (h : a ∣ b) : denomRing a ≤ denomRing b := by
  rintro x ⟨n, hn⟩
  exact ⟨n, hn.trans (pow_dvd_pow_of_dvd h n)⟩

private theorem inv_pow_mem {a p : ℕ} (h : p ∣ a) (n : ℕ) :
    ((p : ℚ)^n)⁻¹ ∈ denomRing a := by
  use n
  have hd := Rat.den_dvd 1 ((p : ℤ)^n)
  simp only [Rat.divInt_eq_div, Int.cast_one] at hd
  have he : (1 : ℚ) / ↑((p : ℤ)^n) = ((p : ℚ)^n)⁻¹ := by simp [one_div]
  rw [he] at hd
  exact (by exact_mod_cast hd : (((p : ℚ)^n)⁻¹).den ∣ p^n).trans
    (pow_dvd_pow_of_dvd h n)

private theorem rat_clear (x : ℚ) {d : ℕ} (hd : x.den ∣ d) :
    ∃ z : ℤ, (d : ℚ) * x = z := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨(k : ℤ) * x.num, ?_⟩
  have hx := Rat.num_div_den x
  have hd0 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hmul := (div_eq_iff hd0).mp hx
  calc
    (d : ℚ) * x = (k : ℚ) * (x * x.den) := by rw [hk, Nat.cast_mul]; ring
    _ = ((k : ℤ) * x.num : ℤ) := by rw [← hmul]; push_cast; ring

private theorem common_power {a : ℕ} {x y : ℚ}
    (hx : x ∈ denomRing a) (hy : y ∈ denomRing a) :
    ∃ (n : ℕ) (z w : ℤ), (a : ℚ)^n * x = z ∧ (a : ℚ)^n * y = w := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  obtain ⟨z, hz⟩ := rat_clear x (hm.trans (Nat.pow_dvd_pow a (Nat.le_add_right m n)))
  obtain ⟨w, hw⟩ := rat_clear y (hn.trans (Nat.pow_dvd_pow a (Nat.le_add_left n m)))
  exact ⟨m+n, z, w, by exact_mod_cast hz, by exact_mod_cast hw⟩

/-- Infinite p-divisibility in a rational denominator ring excluding p forces zero. -/
private theorem arbitrary_divisibility_zero {p a : ℕ} (hp : Nat.Prime p) (hpa : p.Coprime a)
    {x : ℚ} (h : ∀ n : ℕ, ∃ y ∈ denomRing a, (p : ℚ)^n * y = x) : x = 0 := by
  by_contra hx
  let n := x.num.natAbs
  obtain ⟨y, ⟨m, hm⟩, he⟩ := h n
  have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have hxnum := (div_eq_iff hxd).mp (Rat.num_div_den x)
  have hynum := (div_eq_iff hyd).mp (Rat.num_div_den y)
  have heq : (x.num : ℚ) * y.den = (p : ℚ)^n * y.num * x.den := by
    calc
      (x.num : ℚ) * y.den = (x * x.den) * y.den := by rw [hxnum]
      _ = ((p : ℚ)^n * y) * x.den * y.den := congrArg (fun t : ℚ => t * x.den * y.den) he.symm
      _ = (p : ℚ)^n * y.num * x.den := by rw [hynum]; ring
  have hz : x.num * (y.den : ℤ) = (p : ℤ)^n * y.num * (x.den : ℤ) := by exact_mod_cast heq
  have habs := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at habs
  have hpdiv : p^n ∣ y.den * x.num.natAbs := by
    rw [mul_comm, habs]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hc : (p^n).Coprime y.den := ((hpa.pow n m).coprime_dvd_right hm)
  have hdiv := hc.dvd_of_dvd_mul_left hpdiv
  have hn : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)
  exact (not_lt_of_ge (Nat.le_of_dvd hn hdiv)) (Nat.lt_pow_self hp.one_lt)

/-- The mixed-prime subgroup uses denominators supported on 2,5 in the first
coordinate, 3,5 in the second, and 2,3 in their difference. -/
def mixedModule : Submodule ℤ (ℚ × ℚ) :=
  AddSubgroup.toIntSubmodule
    { carrier := {v | v.1 ∈ denomRing 10 ∧ v.2 ∈ denomRing 15 ∧ v.1 - v.2 ∈ denomRing 6}
      zero_mem' := by simp
      add_mem' := by
        rintro x y ⟨hx, hx', hxd⟩ ⟨hy, hy', hyd⟩
        refine ⟨(denomRing 10).add_mem hx hy, (denomRing 15).add_mem hx' hy', ?_⟩
        change x.1 + y.1 - (x.2 + y.2) ∈ denomRing 6
        rw [show x.1 + y.1 - (x.2 + y.2) = (x.1 - x.2) + (y.1 - y.2) by ring]
        exact (denomRing 6).add_mem hxd hyd
      neg_mem' := by
        rintro x ⟨hx, hx', hxd⟩
        refine ⟨(denomRing 10).neg_mem hx, (denomRing 15).neg_mem hx', ?_⟩
        change -x.1 - -x.2 ∈ denomRing 6
        rw [show -x.1 - -x.2 = -(x.1-x.2) by ring]
        exact (denomRing 6).neg_mem hxd }

private def integerPair (z w : ℤ) : mixedModule :=
  ⟨(z,w), intCast_mem (denomRing 10) z, intCast_mem (denomRing 15) w,
    by exact (denomRing 6).sub_mem (intCast_mem (denomRing 6) z) (intCast_mem (denomRing 6) w)⟩

private def e₁ : mixedModule := integerPair 1 0
private def e₂ : mixedModule := integerPair 0 1

private def halfPower (n : ℕ) : mixedModule :=
  ⟨(((2 : ℚ)^n)⁻¹, 0), inv_pow_mem (by decide) n, (denomRing 15).zero_mem,
    by simpa using inv_pow_mem (a := 6) (p := 2) (by decide) n⟩

private def thirdPower (n : ℕ) : mixedModule :=
  ⟨(0, ((3 : ℚ)^n)⁻¹), (denomRing 10).zero_mem, inv_pow_mem (by decide) n,
    by simpa using (denomRing 6).neg_mem (inv_pow_mem (p := 3) (by decide) n)⟩

private def fifthPower (n : ℕ) : mixedModule :=
  ⟨(((5 : ℚ)^n)⁻¹, ((5 : ℚ)^n)⁻¹), inv_pow_mem (by decide) n,
    inv_pow_mem (by decide) n, by simp⟩

private theorem halfPower_smul (n : ℕ) : (2 : ℤ)^n • halfPower n = e₁ := by
  apply Subtype.ext
  simp [halfPower, e₁, integerPair, Prod.smul_mk]

private theorem thirdPower_smul (n : ℕ) : (3 : ℤ)^n • thirdPower n = e₂ := by
  apply Subtype.ext
  simp [thirdPower, e₂, integerPair, Prod.smul_mk]

private theorem fifthPower_smul (n : ℕ) : (5 : ℤ)^n • fifthPower n = e₁ + e₂ := by
  apply Subtype.ext
  simp [fifthPower, e₁, e₂, integerPair, Prod.smul_mk]

private theorem both_mem_thirty (v : mixedModule) :
    v.val.1 ∈ denomRing 30 ∧ v.val.2 ∈ denomRing 30 :=
  ⟨denom_mono (by decide : 10 ∣ 30) v.property.1,
    denom_mono (by decide : 15 ∣ 30) v.property.2.1⟩

private theorem integerPair_eq (z w : ℤ) : integerPair z w = z • e₁ + w • e₂ := by
  apply Subtype.ext
  change ((z : ℚ), (w : ℚ)) =
    ((z : ℚ)*1 + (w : ℚ)*0, (z : ℚ)*0 + (w : ℚ)*1)
  simp

/-- Every integer-linear endomorphism is multiplication by one rational
scalar on both coordinates. -/
theorem mixedModule_scalar (f : mixedModule →ₗ[ℤ] mixedModule) :
    ∃ c : ℚ, ∀ v : mixedModule, (f v).val = c • v.val := by
  have h1 : (f e₁).val.2 = 0 := by
    apply arbitrary_divisibility_zero (p := 2) (a := 15) (by decide) (by decide)
    intro n
    refine ⟨(f (halfPower n)).val.2, (f (halfPower n)).property.2.1, ?_⟩
    have he := congrArg (fun u : mixedModule => u.val.2) (congrArg f (halfPower_smul n))
    simpa [map_smul, Int.cast_ofNat] using he
  have h2 : (f e₂).val.1 = 0 := by
    apply arbitrary_divisibility_zero (p := 3) (a := 10) (by decide) (by decide)
    intro n
    refine ⟨(f (thirdPower n)).val.1, (f (thirdPower n)).property.1, ?_⟩
    have he := congrArg (fun u : mixedModule => u.val.1) (congrArg f (thirdPower_smul n))
    simpa [map_smul, Int.cast_ofNat] using he
  have h3 : (f (e₁+e₂)).val.1 - (f (e₁+e₂)).val.2 = 0 := by
    apply arbitrary_divisibility_zero (p := 5) (a := 6) (by decide) (by decide)
    intro n
    refine ⟨(f (fifthPower n)).val.1 - (f (fifthPower n)).val.2,
      (f (fifthPower n)).property.2.2, ?_⟩
    have he := congrArg (fun u : mixedModule => u.val.1 - u.val.2)
      (congrArg f (fifthPower_smul n))
    simpa [map_smul, mul_sub, Int.cast_ofNat] using he
  have hc : (f e₁).val.1 = (f e₂).val.2 := by
    rw [map_add] at h3
    change (f e₁).val.1 + (f e₂).val.1 - ((f e₁).val.2 + (f e₂).val.2) = 0 at h3
    simpa [h1, h2, sub_eq_zero] using h3
  refine ⟨(f e₁).val.1, fun v => ?_⟩
  obtain ⟨n, z, w, hz, hw⟩ :=
    common_power (both_mem_thirty v).1 (both_mem_thirty v).2
  have hv : (30 : ℤ)^n • v = integerPair z w := by
    apply Subtype.ext
    apply Prod.ext
    · simpa [integerPair] using hz
    · simpa [integerPair] using hw
  have he := congrArg f hv
  rw [map_smul, integerPair_eq, map_add, map_smul, map_smul] at he
  have hed := congrArg Subtype.val he
  have hed1 := congrArg Prod.fst hed
  have hed2 := congrArg Prod.snd hed
  simp [h1, h2, ← hc, ← hz, ← hw] at hed1 hed2
  have hn : (30 : ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply Prod.ext
  · apply mul_left_cancel₀ hn
    simpa [mul_assoc, mul_left_comm, mul_comm] using hed1
  · apply mul_left_cancel₀ hn
    simpa [mul_assoc, mul_left_comm, mul_comm] using hed2

/-- The mixed-prime subgroup has the actual ideal-multiple kernel property. -/
theorem mixedModule_km : IsKM ℤ mixedModule := by
  apply isKM_of_zero_or_injective
  intro f
  obtain ⟨c, hc⟩ := mixedModule_scalar f
  by_cases hz : c = 0
  · left
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simpa [hz] using hc v
  · right
    intro v w h
    apply Subtype.ext
    exact (smul_right_injective (ℚ × ℚ) hz) ((hc v).symm.trans ((congrArg Subtype.val h).trans (hc w)))

/-- Finite generation would bound the denominators of all first coordinates,
contradicting the arbitrary two-power divisions of the first basis vector. -/
theorem mixedModule_not_finite : ¬ Module.Finite ℤ mixedModule := by
  classical
  intro h
  obtain ⟨s, hs⟩ := h.fg_top
  let exponent (v : mixedModule) : ℕ := Classical.choose (both_mem_thirty v).1
  let N := s.sup exponent
  let integers : Submodule ℤ ℚ := AddSubgroup.toIntSubmodule (denomRing 1).toAddSubgroup
  let first : mixedModule →ₗ[ℤ] ℚ := (LinearMap.fst ℤ ℚ ℚ).comp mixedModule.subtype
  let scaled : mixedModule →ₗ[ℤ] ℚ := (30 : ℤ)^N • first
  have hscaled (v : mixedModule) : scaled v = (30 : ℚ)^N * v.val.1 := by
    simp [scaled, first]
  have hle : Submodule.span ℤ (↑s : Set mixedModule) ≤ integers.comap scaled := by
    apply Submodule.span_le.mpr
    intro v hv
    have hd : v.val.1.den ∣ 30^N :=
      (Classical.choose_spec (both_mem_thirty v).1).trans
        (Nat.pow_dvd_pow 30 (Finset.le_sup (f := exponent) hv))
    obtain ⟨z, hz⟩ := rat_clear v.val.1 hd
    change scaled v ∈ denomRing 1
    rw [hscaled, show (30 : ℚ)^N * v.val.1 = (z : ℚ) by exact_mod_cast hz]
    exact intCast_mem _ _
  rw [hs] at hle
  have hmem (v : mixedModule) : (30 : ℚ)^N * v.val.1 ∈ denomRing 1 := by
    have hm := hle (Submodule.mem_top : v ∈ ⊤)
    change scaled v ∈ denomRing 1 at hm
    rwa [hscaled] at hm
  have hz : (30 : ℚ)^N = 0 := by
    apply arbitrary_divisibility_zero (p := 2) (a := 1) (by decide) (by decide)
    intro n
    refine ⟨(30 : ℚ)^N * (halfPower n).val.1, hmem (halfPower n), ?_⟩
    change (2 : ℚ)^n * ((30 : ℚ)^N * ((2 : ℚ)^n)⁻¹) = (30 : ℚ)^N
    have hn : (2 : ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]
  exact pow_ne_zero N (by norm_num) hz

/-- The rational denominator ring at thirty realizes the ring localization
at the powers of thirty. -/
theorem denomRing_thirty_localization :
    IsLocalization (Submonoid.powers (30 : ℤ)) (denomRing 30) := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨n, hn⟩ := s.property
    refine ⟨⟨algebraMap ℤ (denomRing 30) s.val,
      ⟨((30 : ℚ)^n)⁻¹, inv_pow_mem dvd_rfl n⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (s.val : ℚ) * ((30 : ℚ)^n)⁻¹ = 1
      rw [← hn]
      push_cast
      simp
    · apply Subtype.ext
      change ((30 : ℚ)^n)⁻¹ * (s.val : ℚ) = 1
      rw [← hn]
      push_cast
      simp
  · intro x
    obtain ⟨n, hn⟩ := x.property
    obtain ⟨z, hz⟩ := rat_clear x.val hn
    refine ⟨(z, ⟨(30 : ℤ)^n, ⟨n, rfl⟩⟩), ?_⟩
    apply Subtype.ext
    change x.val * (((30 : ℤ)^n : ℤ) : ℚ) = (z : ℚ)
    push_cast
    simpa [mul_comm] using hz
  · intro x y h
    refine ⟨1, ?_⟩
    have he : (x : ℚ) = y := congrArg Subtype.val h
    simpa using (Int.cast_injective he : x = y)

/-- The coordinate inclusion into the square of the rational localization ring. -/
def localizationMap : mixedModule →ₗ[ℤ] (denomRing 30 × denomRing 30) where
  toFun v := (⟨v.val.1, (both_mem_thirty v).1⟩, ⟨v.val.2, (both_mem_thirty v).2⟩)
  map_add' v w := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' z v := by apply Prod.ext <;> apply Subtype.ext <;> rfl

/-- The coordinate inclusion satisfies Mathlib's universal localization
predicate, with denominators exactly powers of thirty. -/
theorem mixedModule_isLocalized :
    IsLocalizedModule (Submonoid.powers (30 : ℤ)) localizationMap := by
  let := denomRing_thirty_localization
  constructor
  · intro s
    rw [Module.End.isUnit_iff]
    have hu := IsLocalization.map_units (denomRing 30) s
    convert (hu.smul_bijective : Function.Bijective (fun v : denomRing 30 × denomRing 30 =>
      (algebraMap ℤ (denomRing 30) s.val) • v)) using 1
  · intro v
    obtain ⟨n, z, w, hz, hw⟩ := common_power v.1.property v.2.property
    refine ⟨(integerPair z w, ⟨(30 : ℤ)^n, ⟨n,rfl⟩⟩), ?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · norm_num [localizationMap, integerPair, Submonoid.smul_def] at hz ⊢
      exact hz
    · norm_num [localizationMap, integerPair, Submonoid.smul_def] at hw ⊢
      exact hw
  · intro x y h
    have hxy : x = y := by
      apply Subtype.ext
      exact Prod.ext (congrArg (fun v : denomRing 30 × denomRing 30 => v.1.val) h)
        (congrArg (fun v : denomRing 30 × denomRing 30 => v.2.val) h)
    exact ⟨1, by rw [hxy]⟩

/-- A projection of the free plane over the localization ring has a nonzero
proper kernel, which cannot be an ideal multiple of that plane. -/
theorem localized_not_km : ¬ IsKM (denomRing 30) (denomRing 30 × denomRing 30) := by
  intro h
  let A := denomRing 30
  let f : A × A →ₗ[A] A × A := (LinearMap.fst A A A).prod 0
  obtain ⟨I, hI⟩ := h f
  have hi : I = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    have hm : a • ((1,0) : A × A) ∈ LinearMap.ker f := by
      rw [hI]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    have he := congrArg Prod.fst (LinearMap.mem_ker.mp hm)
    simpa [f] using he
  have hz : ((0,1) : A × A) ∈ LinearMap.ker f := by simp [f]
  rw [hI, hi] at hz
  simp at hz

/-- The mixed-prime module is KM, and its localization at powers of thirty
is the free rank-two plane over the localized ring, which fails KM. -/
theorem km_localization_counterexample :
    IsKM ℤ mixedModule ∧
    ¬ Module.Finite ℤ mixedModule ∧
    IsLocalization (Submonoid.powers (30 : ℤ)) (denomRing 30) ∧
    IsLocalizedModule (Submonoid.powers (30 : ℤ)) localizationMap ∧
    Module.Free (denomRing 30) (denomRing 30 × denomRing 30) ∧
    Module.rank (denomRing 30) (denomRing 30 × denomRing 30) = 2 ∧
    ¬ IsKM (denomRing 30) (denomRing 30 × denomRing 30) := by
  refine ⟨mixedModule_km, mixedModule_not_finite, denomRing_thirty_localization, mixedModule_isLocalized,
    inferInstance, ?_, localized_not_km⟩
  rw [rank_prod', Module.rank_self]
  norm_num

end D5.S3.Algebra.KernelMultiplicationLocalization
