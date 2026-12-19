/- GID: D5/S3/Arith/CyclotomicFields/ReflectionSupplierCompression
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionSupplierCompression
   mirror-E: none(waiver:specified-first-layer-unit-norm)
   anchors: []
   utility: none
   digest: The reduced integral reflection operator annihilates centered transfers and supports a two-unit certificate under the readout kernel condition. -/
import D5.S3.Arith.CyclotomicFields.OrdinaryWidthCapitulation
import D5.S3.Arith.CyclotomicFields.ReflectionUnitSupplier
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Module.LinearMap.Basic
import Lean.Elab.Tactic.Omega

open Finset
open scoped BigOperators

namespace D5.S3.Arith.CyclotomicFields.ReflectionSupplierCompression

/-- Same nested positive rotation sum as the integral reflection supplier,
before the shift and the sign convention. -/
def weighted {R : Type*} [CommRing R] (x : R) (p : ℕ) : R :=
  ∑ i ∈ range p, ∑ j ∈ range i, x ^ j

theorem weighted_mul {R : Type*} [CommRing R] (x : R) (p : ℕ) :
    weighted x p * (x - 1) = (∑ i ∈ range p, x ^ i) - (p : R) := by
  unfold weighted
  rw [Finset.sum_mul]
  simp only [geom_sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]

theorem weighted_poly {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    weighted (Polynomial.X : Polynomial F) p = (Polynomial.X - 1) ^ (p - 2) := by
  have hp : p.Prime := Fact.out
  have hp₂ := hp.two_le
  let x : Polynomial F := Polynomial.X
  have hx : x - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by simpa [x] using (Polynomial.X_ne_C (a := (1:F))))
  have hpzero : (p : Polynomial F) = 0 := CharP.cast_eq_zero _ p
  have hgeom : (∑ i ∈ range p, x ^ i) = (x - 1) ^ (p - 1) := by
    obtain ⟨z, hz⟩ := OrdinaryWidthCapitulation.prime_trace_split p hp (x - 1)
    simpa [hpzero] using hz
  apply mul_right_cancel₀ hx
  change weighted x p * (x - 1) = (x - 1) ^ (p-2) * (x - 1)
  rw [weighted_mul, hgeom, hpzero, sub_zero, ← pow_succ, show p - 2 + 1 = p - 1 by omega]

theorem weighted_in_char (F R : Type*) [Field F] [CommRing R] (f : F →+* R)
    (x : R) (p : ℕ) [Fact p.Prime] [CharP F p] :
    weighted x p = (x - 1) ^ (p - 2) := by
  have h := congrArg (Polynomial.eval₂ f x) (weighted_poly (F := F) p)
  simpa [weighted, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_X] using h

/-- The centered transfer x + x⁻¹ − 2 factors as x⁻¹(x−1)². It kills
the actual weighted supplier in any characteristic-p rotation carrier. -/
theorem centered_transfer_kills_weighted (F R : Type*) [Field F] [CommRing R]
    (f : F →+* R) (x y : R) (p h : ℕ) [Fact p.Prime] [CharP F p] [CharP R p]
    (hxy : x * y = 1) (horder : x ^ p = 1) :
    (x ^ h * weighted x p) * (x + y - 2) = 0 := by
  have hp : p.Prime := Fact.out
  have hp₂ := hp.two_le
  have hs : x + y - 2 = y * (x - 1)^2 := by
    calc
      x + y - 2 = x*(x*y) + y - 2*(x*y) := by rw [hxy]; ring
      _ = _ := by ring
  rw [weighted_in_char F R f, hs]
  calc
    x ^ h * (x - 1) ^ (p - 2) * (y * (x - 1) ^ 2) =
        (x ^ h * y) * ((x - 1) ^ (p - 2) * (x - 1) ^ 2) := by ring
    _ = 0 := by
      rw [← pow_add, show p - 2 + 2 = p by omega, sub_pow_char (p := p) x 1, one_pow,
          horder, sub_self, mul_zero]

/-- The integral nested operator reduces to the same weighted rotation sum
when the reduced rotation is multiplication by x. -/
theorem reduced_integral_comb {U R : Type*} [AddCommGroup U] [CommRing R]
    (S : U →+ U) (red : U →+ R) (x : R)
    (hrot : ∀ u, red (S u) = x*red u) (p h : ℕ) (b : U) :
    red (ReflectionUnitSupplier.comb S p h b) = x^h * weighted x p * red b := by
  have hiter (j : ℕ) (u : U) : red (S^[j] u) = x^j * red u := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', hrot, ih, pow_succ']; ring
  unfold ReflectionUnitSupplier.comb weighted
  simp only [map_sum, hiter, pow_add]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Centered transfers belong to the kernel of the reduced integral operator. -/
theorem reduced_comb_kills_centered {U F R : Type*} [AddCommGroup U] [Field F]
    [CommRing R] (f : F →+* R) (p h : ℕ) [Fact p.Prime] [CharP F p] [CharP R p]
    (S : U →+ U) (red : U →+ R) (x y : R)
    (hrot : ∀ u, red (S u) = x*red u) (hxy : x*y=1) (hx : x^p=1)
    (b : U) (hb : ∃ q : R, red b=(x+y-2)*q) :
    red (ReflectionUnitSupplier.comb S p h b) = 0 := by
  obtain ⟨q,hq⟩ := hb
  rw [reduced_integral_comb S red x hrot, hq, ← mul_assoc,
    centered_transfer_kills_weighted F R f x y p h hxy hx, zero_mul]

section Jet
variable {F : Type*} [Field F]

/-- Exact local determinant certificate: every pair of jet coordinates has
a unique expansion in the two tested actual units. -/
theorem jet_basis_certificate (a b c d u v : F) (h : a*d-b*c ≠ 0) :
    ∃! k : F × F, a*k.1+c*k.2=u ∧ b*k.1+d*k.2=v := by
  let D := a*d-b*c
  let x := (u*d-c*v)/D
  let y := (a*v-b*u)/D
  have hx : a*x+c*y=u := by
    calc
      a*x+c*y = (u*D)/D := by dsimp [x,y,D]; simp only [div_eq_mul_inv]; ring
      _ = u := mul_div_cancel_right₀ _ h
  have hy : b*x+d*y=v := by
    calc
      b*x+d*y = (v*D)/D := by dsimp [x,y,D]; simp only [div_eq_mul_inv]; ring
      _ = v := mul_div_cancel_right₀ _ h
  refine ⟨(x,y), ⟨hx,hy⟩, ?_⟩
  intro k hk
  have hDet : D ≠ 0 := h
  apply Prod.ext
  · change k.1 = x
    apply mul_right_cancel₀ hDet
    change k.1*D=x*D
    dsimp [D,x]
    rw [div_mul_cancel₀ _ h]
    calc
      k.1*(a*d-b*c) = (a*k.1+c*k.2)*d-c*(b*k.1+d*k.2) := by ring
      _ = _ := by rw [hk.1,hk.2]
  · change k.2 = y
    apply mul_right_cancel₀ hDet
    change k.2*D=y*D
    dsimp [D,y]
    rw [div_mul_cancel₀ _ h]
    calc
      k.2*(a*d-b*c) = a*(b*k.1+d*k.2)-b*(a*k.1+c*k.2) := by ring
      _ = _ := by rw [hk.1,hk.2]
end Jet

section TwoSuppliers
variable {F U V : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

/-- The authenticated two-coordinate readout suffices for the complete
supplier search: it cannot miss a unit solely because the original list
of global units was not saturated. The zero-jet kernel hypothesis is
obtained in the field attachment from the rank-two transfer quotient. -/
private theorem two_certified_suppliers (jet₁ jet₂ : U →ₗ[F] F) (supplier : U →ₗ[F] V)
    (z w : U)
    (hd : jet₁ z * jet₂ w - jet₂ z * jet₁ w ≠ 0)
    (hkill : ∀ e, jet₁ e = 0 → jet₂ e = 0 → supplier e = 0)
    (target : V) :
    (∃ e, supplier e = target) ↔
    (∃ x y : F, x • supplier z + y • supplier w = target) := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨k, ⟨h₁,h₂⟩, _⟩ :=
      jet_basis_certificate (jet₁ z) (jet₂ z) (jet₁ w) (jet₂ w) (jet₁ e) (jet₂ e) hd
    have h₁' : jet₁ (e - (k.1 • z + k.2 • w)) = 0 := by
      rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      apply sub_eq_zero.mpr
      simpa only [mul_comm k.1, mul_comm k.2] using h₁.symm
    have h₂' : jet₂ (e - (k.1 • z + k.2 • w)) = 0 := by
      rw [map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      apply sub_eq_zero.mpr
      simpa only [mul_comm k.1, mul_comm k.2] using h₂.symm
    have hs := hkill _ h₁' h₂'
    rw [map_sub,map_add,map_smul,map_smul,he] at hs
    exact ⟨k.1,k.2,(sub_eq_zero.mp hs).symm⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x • z + y • w, by simpa using h⟩
/-- In the actual reduced rotation carrier, the two-jet kernel may be
certified by a centered-transfer representation. It then lies in the
supplier kernel by the integral operator identity, rather than requiring
that kernel inclusion as a separate hypothesis. -/
theorem two_certified_reflection_suppliers {R : Type*} [CommRing R] [Module F R]
    (f : F →+* R) (p h : ℕ) [Fact p.Prime] [CharP F p] [CharP R p]
    (S : U →+ U) (red : U →+ R) (x y : R)
    (hrot : ∀ u, red (S u) = x*red u) (hxy : x*y=1) (hx : x^p=1)
    (jet₁ jet₂ : U →ₗ[F] F) (supplier : U →ₗ[F] R)
    (hsup : ∀ u, supplier u = red (ReflectionUnitSupplier.comb S p h u))
    (hcenter : ∀ u, jet₁ u = 0 → jet₂ u = 0 →
      ∃ q : R, red u = (x+y-2)*q)
    (z w : U) (hd : jet₁ z * jet₂ w - jet₂ z * jet₁ w ≠ 0)
    (target : R) :
    (∃ u, supplier u = target) ↔
    (∃ a b : F, a • supplier z + b • supplier w = target) := by
  apply two_certified_suppliers jet₁ jet₂ supplier z w hd _ target
  intro u hu₁ hu₂
  rw [hsup]
  exact reduced_comb_kills_centered f p h S red x y hrot hxy hx u (hcenter u hu₁ hu₂)

end TwoSuppliers

#print axioms weighted_poly
#print axioms centered_transfer_kills_weighted
#print axioms jet_basis_certificate
end D5.S3.Arith.CyclotomicFields.ReflectionSupplierCompression
