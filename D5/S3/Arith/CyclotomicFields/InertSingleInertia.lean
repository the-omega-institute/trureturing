/- GID: D5/S3/Arith/CyclotomicFields/InertSingleInertia
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/InertSingleInertia
   mirror-E: none(waiver:actual-inert-dihedral-one-prime-obstruction)
   anchors: []
   utility: none
   digest: The prime-index test forces a single inertia subgroup to exhaust a finite p-group; an exact inert golden cubic certifies the principal-norm control. -/
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Defs
namespace D5.S3.Arith.CyclotomicFields.InertSingleInertia

/-- If no proper normal quotient kills the actual inertia subgroup, a finite
p-group with a single inertia representative is precisely that subgroup. -/
theorem inertia_eq_top_of_no_normal_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (I : Subgroup G)
    (hub : ∀ N : Subgroup G, N.Normal → I ≤ N → N = ⊤) : I = ⊤ := by
  let _ : Group.IsNilpotent G := hG.isNilpotent
  rcases eq_top_or_exists_le_coatom I with h | ⟨M,hM,hIM⟩
  · exact h
  · exact (hM.1 (hub M (Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM) hIM)).elim

/-- In a finite p-group the normal generation condition can be checked only
against normal subgroups of index p, rather than arbitrary nonabelian quotients. -/
theorem inertia_eq_top_of_no_prime_index {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (I : Subgroup G)
    (hub : ∀ N : Subgroup G, N.Normal → N.index = p → ¬ I ≤ N) : I = ⊤ := by
  let _ : Group.IsNilpotent G := hG.isNilpotent
  rcases eq_top_or_exists_le_coatom I with h | ⟨M,hM,hIM⟩
  · exact h
  · have hi : M.index = p := (hG.isCoatom_iff_index_eq_prime).mp hM
    exact (hub M (Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM) hi hIM).elim

/-- Extension of an ideal class to a field of degree coprime to p cannot kill
a p-power torsion class if norm after extension is that degree's power. -/
theorem descent_of_torsion {A B : Type*} [Group A] [Group B]
    (ext : A →* B) (norm : B →* A) {p d n : ℕ} (hd : Nat.Coprime d (p^n))
    (hn : ∀ x, norm (ext x) = x^d) (x : A) (hx : x^(p^n) = 1) (he : ext x = 1) :
    x = 1 := by
  have hxd : x^d=1 := by rw [← hn, he, map_one]
  have h1 : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hxd
  have h2 : orderOf x ∣ p^n := orderOf_dvd_of_pow_eq_one hx
  have h3 : orderOf x ∣ 1 := by
    rw [← hd.gcd_eq_one]
    exact Nat.dvd_gcd h1 h2
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h3)

theorem disc47 : (1:ℤ)^2*(-31)^2 - 4*(-31)^3 - 4*1^3*54 -
    27*54^2 + 18*1*(-31)*54 = 5*47^2 := by norm_num

theorem shifted47 (x : ℤ) :
    (x-16)^3+(x-16)^2-31*(x-16)+54 = x^3-47*x^2+705*x-3290 := by ring

theorem eisenstein47 : Nat.Prime 47 ∧ (47:ℤ) ∣ -47 ∧ (47:ℤ) ∣ 705 ∧
    (47:ℤ) ∣ -3290 ∧ ¬ (47:ℤ)^2 ∣ -3290 := by decide

theorem inert47 : ∀ z : Fin 47, (z.val^2 + 2*47 - z.val - 1) % 47 ≠ 0 := by decide

theorem actual_generator_products {A : Type*} [CommRing A] (x : A)
    (h : x^3+x^2-31*x+54=0) :
    (19-6*x-x^2)*x = 54-12*x-5*x^2 ∧
    (19-6*x-x^2)*x^2 = 270-101*x-7*x^2 := by
  constructor
  · linear_combination -h
  · linear_combination (-x-5)*h

theorem det_norm47 :
    Matrix.det (!![19,54,270; -6,-12,-101; -1,-5,-7] : Matrix (Fin 3) (Fin 3) ℤ) = 47 := by
  norm_num [Matrix.det_fin_three]

end D5.S3.Arith.CyclotomicFields.InertSingleInertia
