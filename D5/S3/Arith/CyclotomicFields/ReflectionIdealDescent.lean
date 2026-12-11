/- GID: D5/S3/Arith/CyclotomicFields/ReflectionIdealDescent
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/ReflectionIdealDescent
   mirror-E: none(waiver:specified-first-layer-unit-norm)
   anchors: []
   utility: none
   digest: One first-jet-zero reflection candidate computes the golden norm exponent. -/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent

section Jets
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The zero-first-jet element obtained by eliminating the actual first digits
has second digit the determinant. -/
theorem normalized_generator (J₁ J₂ : V →ₗ[F] F) (x y : V)
    (h : J₁ x * J₂ y - J₁ y * J₂ x ≠ 0) :
    J₁ (J₁ x • y - J₁ y • x) = 0 ∧ J₂ (J₁ x • y - J₁ y • x) ≠ 0 := by
  constructor
  · simp only [map_sub, map_smul, smul_eq_mul]
    ring
  · simpa only [map_sub, map_smul, smul_eq_mul] using h

/-- On the zero-first-jet line, the nonzero second digit of the certified
candidate supplies the unique coefficient; anything left has both jets zero. -/
theorem zero_first_line (J₁ J₂ : V →ₗ[F] F) (g b : V)
    (hg₁ : J₁ g = 0) (hg₂ : J₂ g ≠ 0) (hb : J₁ b = 0) :
    ∃! k : F, J₁ (b - k • g) = 0 ∧ J₂ (b - k • g) = 0 := by
  refine ⟨J₂ b / J₂ g, ⟨?_,?_⟩, ?_⟩
  · simp [hb,hg₁]
  · simp only [map_sub,map_smul,smul_eq_mul]
    rw [div_mul_cancel₀ _ hg₂, sub_self]
  · intro k hk
    apply (eq_div_iff hg₂).mpr
    have h2 := hk.2
    exact (sub_eq_zero.mp (by simpa only [map_sub,map_smul,smul_eq_mul] using h2)).symm
end Jets

section RamifiedValuation

/-- A vanishing first jet forces the Hilbert–90 lift valuation to be a
multiple of p, since the uniformizer first digit is nonzero at break one.
Reflection couples the two valuations through a base element. -/
theorem ramified_pair_valuation (p : ℕ) [NoZeroDivisors (ZMod p)] (k₁ k₂ : ℤ)
    (κ : ZMod p) (hκ : κ ≠ 0)
    (hjet : (k₁ : ZMod p)*κ = 0)
    (hpair : (p : ℤ) ∣ k₁+k₂) :
    (p : ℤ) ∣ k₁ ∧ (p : ℤ) ∣ k₂ := by
  have h : (p : ℤ) ∣ k₁ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hjet).resolve_right hκ)
  exact ⟨h,(dvd_add_left h).mp (by simpa only [add_comm k₂ k₁] using hpair)⟩

end RamifiedValuation

section Descent
variable {U : Type*} [AddCommGroup U]

/-- Lifts of two reflection inputs that differ by an explicitly norm-zero
rotation difference give the same norm exponent modulo the base norm p. -/
theorem norm_exponent_unique_mod (p : ℤ) (δ : U →+ U) (N : U →+ ℤ)
    (hbase : ∀ x, δ x = 0 → p ∣ N x)
    (u v w : U) (k : ℤ) (hw : N w = 0)
    (h : δ u - k • δ v = δ w) :
    p ∣ N u - k * N v := by
  have hh : δ (u-k • v-w) = 0 := by simp only [map_sub,map_zsmul,h,sub_self]
  have hd := hbase _ hh
  simpa [hw] using hd

/-- If norms on all actual units are, modulo p, multiples of the one
certified lift, that lift detects whether the full norm exponent 1 occurs.
The backwards implication constructs a unit via integral Bézout. -/
theorem one_lift_detects_norm (p : ℤ) (hp : Nat.Prime p.natAbs)
    (N : U →+ ℤ) (gold v : U) (hgold : N gold = p)
    (hall : ∀ u, ∃ k : ℤ, p ∣ N u - k * N v) :
    (∃ u, N u = 1) ↔ ¬ p ∣ N v := by
  constructor
  · rintro ⟨u,hu⟩ hv
    obtain ⟨k,hk⟩ := hall u
    rw [hu] at hk
    have h1 : p ∣ 1 := by
      have hd := dvd_mul_of_dvd_right hv k
      have hx := dvd_add hk hd
      ring_nf at hx
      exact hx
    exact hp.not_dvd_one (by simpa using (Int.natAbs_dvd_natAbs.mpr h1))
  · intro h
    have hn : Nat.Coprime p.natAbs (N v).natAbs := by
      exact hp.coprime_iff_not_dvd.mpr (fun hn => h (Int.natAbs_dvd_natAbs.mp hn))
    let x := Int.gcdA p (N v)
    let y := Int.gcdB p (N v)
    have hxy : p*x + N v*y = 1 := by
      have h := Int.gcd_eq_gcd_ab p (N v)
      change (((p.natAbs.gcd (N v).natAbs):ℕ):ℤ) = _ at h
      rw [show p.natAbs.gcd (N v).natAbs = 1 from hn] at h
      simpa [x,y] using h.symm
    refine ⟨x • gold + y • v,?_⟩
    simpa [hgold, mul_comm] using hxy
end Descent

#print axioms ramified_pair_valuation
#print axioms normalized_generator
#print axioms zero_first_line
#print axioms norm_exponent_unique_mod
#print axioms one_lift_detects_norm

end D5.S3.Arith.CyclotomicFields.ReflectionIdealDescent
