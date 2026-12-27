/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/VertexCosets
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/VertexCosets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cosets of the axis group are families of lattice classes at the primes 3 mod 4. -/

/-
admission_basis: escape-witness
BadPrime, VertexProduct, vertexMap: definitions, with the primality instance.  They occur in the
  statement of the theorem.
vertexMap_bijective_equivariant: content.  escape_witness: right factors whose norm is a prime `l`
  other than `p` can be removed without moving the class at `p`, so the classes at different
  primes are prescribed one at a time.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import D5.S3.Geometry.Rotations.RationalAxisProducts.PrimeNormFactors
import D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
import D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Tactic

/-!
# The cosets of the axis group as families of lattice classes

A rational quaternion moves the class of `ℍ(ℤ_p)` for only finitely many primes `p`.  Right factors
whose norm is a prime `ℓ ≠ p` can be removed without changing the class of `z ℍ(ℤ_p)`, so the
classes at the different primes `p ≡ 3 (mod 4)` can be prescribed independently.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets

open Quaternion
open scoped Pointwise RestrictedProduct
open ProjectiveQuaternions LatticeVertices PrimeNormFactors
open private cls_mul primitive_ne_zero exists_rep from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
open private actV_mul actV_one actV_cls_stdVertex_of_not_dvd from
  D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeVertices
open private primitive_of_mul_right exists_primitive_vertex from
  D5.S3.Geometry.Rotations.RationalAxisProducts.LatticeGraph

noncomputable section

section Approx

variable {p : ℕ} [Fact p.Prime]

/-- Every lattice class over `ℚ_p` is `[z] v_p` for a primitive `z` whose norm has no prime factor
`ℓ ≡ 3 (mod 4)` other than `p`. -/
private lemma exists_clean_vertex (x : Vertex p) : ∃ z : ℍ[ℤ], Primitive z ∧
    actV p (cls z) (stdVertex p) = x ∧
    ∀ ℓ : ℕ, ℓ.Prime → ℓ % 4 = 3 → ℓ ≠ p → ¬ (ℓ : ℤ) ∣ normSq z := by
  obtain ⟨z, hz, rfl⟩ := exists_primitive_vertex x
  suffices H : ∀ n : ℕ, ∀ z : ℍ[ℤ], (normSq z).natAbs = n → Primitive z → ∃ z' : ℍ[ℤ],
      Primitive z' ∧ actV p (cls z') (stdVertex p) = actV p (cls z) (stdVertex p) ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ % 4 = 3 → ℓ ≠ p → ¬ (ℓ : ℤ) ∣ normSq z' from H _ z rfl hz
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih z hn hz
  by_cases hc : ∀ ℓ : ℕ, ℓ.Prime → ℓ % 4 = 3 → ℓ ≠ p → ¬ (ℓ : ℤ) ∣ normSq z
  · exact ⟨z, hz, rfl, hc⟩
  push Not at hc
  obtain ⟨ℓ, hℓ, hℓ3, hℓp, hd⟩ := hc
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨y, π, hπ, rfl⟩ := (prime_dvd_normSq_iff hℓ _).mp hd
  have hy := primitive_of_mul_right hz
  have hπ0 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact hℓ.ne_zero (by exact_mod_cast hπ.symm)
  have hNy : 0 < normSq y := lt_of_le_of_ne normSq_nonneg
    (Ne.symm (normSq_ne_zero.mpr (primitive_ne_zero hy)))
  have hlt : (normSq y).natAbs < n := by
    rw [← hn, map_mul, hπ]
    have h3 : (3 : ℤ) ≤ ℓ := by omega
    exact Int.natAbs_lt_natAbs_of_nonneg_of_lt hNy.le (by nlinarith)
  obtain ⟨z', hz', he, hcl⟩ := ih _ hlt y rfl hy
  refine ⟨z', hz', ?_, hcl⟩
  rw [he, cls_mul (primitive_ne_zero hy) hπ0, actV_mul, actV_cls_stdVertex_of_not_dvd hπ0 ?_]
  rw [hπ]
  intro hdvd
  exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp (Int.natCast_dvd_natCast.mp hdvd)).symm

/-- The approximation step: any lattice class over `ℚ_p` is `y v_p` for some `y ∈ ProjQuat` fixing
`v_ℓ` for every other prime `ℓ ≡ 3 (mod 4)`. -/
private lemma exists_local (x : Vertex p) : ∃ y : ProjQuat, actV p y (stdVertex p) = x ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ % 4 = 3 → ℓ ≠ p → actV ℓ y (stdVertex ℓ) = stdVertex ℓ := by
  obtain ⟨z, hz, hx, hcl⟩ := exists_clean_vertex x
  exact ⟨cls z, hx, fun ℓ _ h3 hne => (actV_cls_stdVertex_iff hz).mpr (hcl ℓ Fact.out h3 hne)⟩

end Approx

/-- The primes `p ≡ 3 (mod 4)`. -/
abbrev BadPrime : Type := {p : ℕ // p.Prime ∧ p % 4 = 3}

/-- The primality of `p`, for the `p`-adic numbers. -/
instance (p : BadPrime) : Fact p.1.Prime := ⟨p.2.1⟩

/-- The restricted product of the sets of lattice classes for `p ≡ 3 (mod 4)` with respect to the
standard classes `v_p`: families `(x_p)` with `x_p = v_p` for all but finitely many `p`. -/
abbrev VertexProduct : Type := Πʳ p : BadPrime, [Vertex p.1, {stdVertex p.1}]

private lemma finite_moved (x : ProjQuat) : {p : BadPrime | actV p.1 x (stdVertex p.1) ≠
    stdVertex p.1}.Finite := by
  obtain ⟨q, hq, rfl⟩ := exists_rep x
  have hN : (normSq q).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
    (normSq_ne_zero.mpr (primitive_ne_zero hq))
  refine ((Nat.divisors (normSq q).natAbs).finite_toSet.preimage
    Subtype.val_injective.injOn).subset ?_
  intro p (hp : actV p.1 (cls q) (stdVertex p.1) ≠ stdVertex p.1)
  simp only [Set.mem_preimage, Finset.mem_coe, Nat.mem_divisors]
  refine ⟨?_, hN⟩
  have : (p.1 : ℤ) ∣ normSq q := by
    by_contra h; exact hp ((actV_cls_stdVertex_iff hq).mpr h)
  exact Int.natCast_dvd.mp this

/-- The left coset of `x` goes to the family of lattice classes `x v_p`. -/
def vertexMap (x : ProjQuat ⧸ axisGroup) : VertexProduct :=
  Quotient.liftOn' x (fun x : ProjQuat => RestrictedProduct.mk (fun p : BadPrime =>
    actV p.1 x (stdVertex p.1))
    (Filter.eventually_cofinite.mpr (finite_moved x))) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ axisGroup := QuotientGroup.leftRel_apply.mp hab
    rw [mem_axisGroup_iff_forall_fix] at hab'
    ext p
    change actV p.1 a (stdVertex p.1) = actV p.1 b (stdVertex p.1)
    rw [← mul_inv_cancel_left a b, actV_mul, hab' p.1 p.2.2])

private lemma exists_global (S : Finset BadPrime) : ∀ t : (p : BadPrime) → Vertex p.1,
    (∀ p : BadPrime, p ∉ S → t p = stdVertex p.1) →
      ∃ x : ProjQuat, ∀ p : BadPrime, actV p.1 x (stdVertex p.1) = t p := by
  induction S using Finset.induction_on with
  | empty =>
    intro t ht
    exact ⟨1, fun p => by rw [actV_one, ht p (by simp)]⟩
  | insert p0 S hp0 ih =>
    intro t ht
    obtain ⟨x', hx'⟩ := ih (Function.update t p0 (stdVertex p0.1)) (by
      intro p hp
      by_cases h : p = p0
      · subst h; rw [Function.update_self]
      · rw [Function.update_of_ne h]; exact ht p (by simp [h, hp]))
    obtain ⟨y, hy1, hy2⟩ := exists_local (p := p0.1) (actV p0.1 x'⁻¹ (t p0))
    refine ⟨x' * y, fun p => ?_⟩
    rw [actV_mul]
    by_cases h : p = p0
    · subst h; rw [hy1, ← actV_mul, mul_inv_cancel, actV_one]
    · rw [hy2 p.1 p.2.2 (fun e => h (Subtype.ext e)), hx' p, Function.update_of_ne h]

private theorem vertexMap_bijective : Function.Bijective vertexMap := by
  constructor
  · intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [QuotientGroup.eq, mem_axisGroup_iff_forall_fix]
    intro p _ hp3
    have h' : actV p b (stdVertex p) = actV p a (stdVertex p) :=
      (congrArg (fun t : VertexProduct => t ⟨p, Fact.out, hp3⟩) hab).symm
    rw [actV_mul, h', ← actV_mul, inv_mul_cancel, actV_one]
  · intro t
    have hfin : {p : BadPrime | ¬ (t p ∈ ({stdVertex p.1} : Set (Vertex p.1)))}.Finite :=
      Filter.eventually_cofinite.mp t.eventually
    obtain ⟨x, hx⟩ := exists_global hfin.toFinset t (fun p hp => by
      by_contra h; exact hp (hfin.mem_toFinset.mpr h))
    exact ⟨x, by ext p; exact hx p⟩

/-- **Cosets of the axis group and families of lattice classes.**  Sending the coset of `x` to the
family of classes `x ℍ(ℤ_p)`, one for each prime `p ≡ 3 (mod 4)`, is a bijection from the left
cosets of `axisGroup` onto the families that are equal to the class of `ℍ(ℤ_p)` for all but finitely
many `p`.  It commutes with left multiplication by classes of rational quaternions. -/
theorem vertexMap_bijective_equivariant :
    Function.Bijective vertexMap ∧
      ∀ (g : ProjQuat) (x : ProjQuat ⧸ axisGroup) (p : BadPrime),
        vertexMap (g • x) p = actV p.1 g (vertexMap x p) := by
  refine ⟨vertexMap_bijective, fun g x p => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_coe, smul_eq_mul]
  exact actV_mul g x (stdVertex p.1)

end

end D5.S3.Geometry.Rotations.RationalAxisProducts.VertexCosets
