/- GID: D5/S3/Arith/CyclotomicFields/Tame4051
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/Tame4051
   mirror-E: none(waiver:exact-tame-number-field-anchor-certificate)
   anchors: []
   utility: none
   digest: Literal norm and residue certificates yield exact order three in the actual marked ideal class. -/
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Tame4051

def f (x : ℤ) : ℤ := x^3 - 8102*x - 4051

def numerator (x : ℤ) : ℤ := 68752983 + 142255646*x + 1576310*x^2

def cubNorm (A B C : ℤ) : ℤ :=
  8102^2*A*C^2 - 8102*4051*B*C^2 + 2*8102*A^2*C - 8102*A*B^2 +
    4051^2*C^3 - 3*4051*A*B*C + 4051*B^3 + A^3

theorem betaIntegralIdentity (x : ℤ) :
    let v := x^2 + 120*x + 19
    v^3 - 101*161*v^2 - 2001*161^2*v - 500*161^3 =
      f x * (x^3 + 360*x^2 + 35098*x + 759811) := by
  dsimp
  unfold f
  ring

theorem normIsDeterminant (A B C : ℤ) :
    A * ((A+8102*C)^2 - (8102*B+4051*C)*B)
    - (4051*C)*(B*(A+8102*C) - (8102*B+4051*C)*C)
    + (4051*B)*(B^2 - (A+8102*C)*C) = cubNorm A B C := by
  unfold cubNorm
  ring

theorem numeratorNorm : cubNorm 68752983 142255646 1576310 = 27 * 161^3 := by
  norm_num [cubNorm]

theorem integralCoordinates (x : ℤ) :
    numerator x = 161*(241013 - 291314*x) + 1576310*(x^2+120*x+19) := by
  unfold numerator
  ring

theorem anchorResidue : numerator (-1) % 3 = 0 := by
  norm_num [numerator]

/-- The numerator reduces to x + 2 modulo the quadratic mate and three. -/
theorem mateResidue (x : ℤ) :
    (numerator x - 1576310*(x^2-x-1) - (x+2)) =
      3*(23443097 + 47943985*x) := by
  unfold numerator
  ring

theorem mateInverse (x : ℤ) :
    x*(x+2) - (x^2-x-1) = 1 + 3*x := by ring

theorem discriminantIdentity :
    4 * (8102 : ℤ)^3 - 27 * 4051^2 = 5 * 161^2 * 4051^2 := by norm_num

theorem splitResidue (x : ℤ) :
    f x - (x+1)*(x^2-x-1) = 3*(-2700*x-1350) := by
  unfold f
  ring

theorem ramifiedNorm : f 0 = -4051 := by
  norm_num [f]

set_option exponentiation.threshold 1350 in
theorem tameNormObstruction : (3 ^ (1350 : ℕ) : ℤ) % 4051 = 797 := by
  norm_num

/-- All integer identities needed for the explicit nonprincipal ternary anchor whose
third power has the displayed generator, pending the ideal-theoretic transport. -/
theorem exactAnchorCertificate :
    cubNorm 68752983 142255646 1576310 = 27 * 161^3 ∧
    numerator (-1) % 3 = 0 ∧
    (∀ x : ℤ, numerator x - 1576310*(x^2-x-1) - (x+2) =
      3*(23443097 + 47943985*x)) ∧
    (∀ x : ℤ, x*(x+2) - (x^2-x-1) = 1 + 3*x) ∧
    (3 ^ (1350 : ℕ) : ℤ) % 4051 = 797 := by
  exact ⟨numeratorNorm, anchorResidue, mateResidue, mateInverse, tameNormObstruction⟩

#print axioms Tame4051.exactAnchorCertificate
#print axioms Tame4051.betaIntegralIdentity
#print axioms Tame4051.normIsDeterminant
#print axioms Tame4051.numeratorNorm
#print axioms Tame4051.integralCoordinates
#print axioms Tame4051.anchorResidue
#print axioms Tame4051.mateResidue
#print axioms Tame4051.mateInverse
#print axioms Tame4051.tameNormObstruction
end Tame4051

namespace Tame4051

open UniqueFactorizationMonoid nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R]

/-- Norm 27, the actual split of (3), and exclusion from the other prime
determine the entire principal ideal, with its exact multiplicity. -/
theorem anchor_principal_cube (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q)
    (a : R) (hsplit : Ideal.span {(3 : R)} = P * Q) (haQ : a ∉ Q)
    (hPNorm : Ideal.absNorm P = 3) (haNorm : (Algebra.norm ℤ a).natAbs = 27) :
    Ideal.span {a} = P ^ 3 := by
  classical
  let I := Ideal.span {a}
  have hI : Ideal.absNorm I = 27 := by simpa [I] using haNorm
  have hI0 : I ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hI
    omega
  have hd : I ∣ (Ideal.span {(3 : R)}) ^ 3 := by
    apply Ideal.dvd_iff_le.mpr
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    have hmem := Ideal.absNorm_mem I
    rw [hI] at hmem
    norm_num at hmem ⊢
    exact hmem
  have hall : ∀ J ∈ normalizedFactors I, J = P := by
    intro J hJ
    have hjp := prime_of_normalized_factor J hJ
    have hjd := dvd_of_mem_normalizedFactors hJ
    have hf := hjp.dvd_mul.mp (hsplit ▸ (hjp.dvd_of_dvd_pow (dvd_trans hjd hd)))
    rcases hf with hp | hq
    · apply associated_iff_eq.mp
      exact hjp.irreducible.associated_of_dvd hP.irreducible hp
    · have hJEQ : J = Q := by
        apply associated_iff_eq.mp
        exact hjp.irreducible.associated_of_dvd hQ.irreducible hq
      exact (haQ (Ideal.dvd_iff_le.mp (hJEQ ▸ hjd) (Ideal.subset_span (by simp)))).elim
  let n := (normalizedFactors I).card
  have hr : normalizedFactors I = Multiset.replicate n P :=
    Multiset.eq_replicate_of_mem hall
  have hpow : I = P ^ n := by
    calc I = (normalizedFactors I).prod := (Ideal.prod_normalizedFactors_eq_self hI0).symm
      _ = P ^ n := by rw [hr, Multiset.prod_replicate]
  have hk : n = 3 := by
    have h := congrArg Ideal.absNorm hpow
    rw [hI, map_pow, hPNorm] at h
    apply Nat.pow_right_injective (show 2 ≤ 3 by decide)
    exact h.symm
  simpa [hk] using hpow

/-- Transport the computation to the class group of the actual Dedekind domain. -/
theorem anchor_class_order (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q)
    (a : R) (hsplit : Ideal.span {(3 : R)} = P * Q) (haQ : a ∉ Q)
    (hPNorm : Ideal.absNorm P = 3) (haNorm : (Algebra.norm ℤ a).natAbs = 27)
    (hnoNorm : ∀ x : R, (Algebra.norm ℤ x).natAbs ≠ 3) :
    orderOf (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩) = 3 := by
  let p : (Ideal R)⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩
  have hnot : ¬P.IsPrincipal := by
    intro hp
    let hprincipal : P.IsPrincipal := hp
    have h := congrArg Ideal.absNorm (Ideal.span_singleton_generator P)
    rw [Ideal.absNorm_span_singleton, hPNorm] at h
    exact hnoNorm _ h
  have hpow : (P ^ 3).IsPrincipal := by
    rw [← anchor_principal_cube P Q hP hQ a hsplit haQ hPNorm haNorm]
    exact ⟨a, rfl⟩
  have ht : ClassGroup.mk0 p ^ 3 = 1 := by
    rw [← map_pow]
    exact (ClassGroup.mk0_eq_one_iff (pow_mem p.prop 3)).mpr hpow
  rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr ht) with h | h
  · have hp : ClassGroup.mk0 p = 1 := orderOf_eq_one_iff.mp h
    exact (hnot ((ClassGroup.mk0_eq_one_iff p.prop).mp hp)).elim
  · exact h

set_option exponentiation.threshold 1350 in
private theorem three_pow_test : (3 : ZMod 4051)^1350 = 797 := by
  have h : (3^1350 : ℕ) % 4051 = 797 := by norm_num
  have h' := ZMod.natCast_mod (3^1350) 4051
  rw [h, Nat.cast_pow] at h'
  exact h'.symm

theorem three_not_cube (t : ZMod 4051) : t^3 ≠ 3 := by
  let hprime : Fact (Nat.Prime 4051) := ⟨by norm_num⟩
  intro h
  have ht : t ≠ 0 := by
    intro ht
    rw [ht] at h
    exact (show (0 : ZMod 4051)^3 ≠ 3 by decide) h
  have hF := ZMod.pow_card_sub_one_eq_one ht
  have hPow := congrArg (fun z : ZMod 4051 => z^1350) h
  rw [← pow_mul, show (3:ℕ)*1350 = 4051-1 by decide, hF, three_pow_test] at hPow
  have hne : (1 : ZMod 4051) ≠ 797 := by decide
  exact hne hPow

omit [IsDedekindDomain R] [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R] in
theorem no_absolute_norm_three
    (hcube : ∀ x : R, ∃ t : ZMod 4051, (Algebra.norm ℤ x : ZMod 4051) = t^3)
    (x : R) : (Algebra.norm ℤ x).natAbs ≠ 3 := by
  intro h
  obtain ⟨t, ht⟩ := hcube x
  change (Algebra.norm ℤ x).natAbs = (3 : ℤ).natAbs at h
  rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
  · apply three_not_cube t
    rw [← ht, h]
    norm_num
  · apply three_not_cube (-t)
    rw [neg_pow, ← ht, h]
    norm_num

theorem anchor_class_order_from_cubic_norms (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q)
    (a : R) (hsplit : Ideal.span {(3 : R)} = P * Q) (haQ : a ∉ Q)
    (hPNorm : Ideal.absNorm P = 3) (haNorm : (Algebra.norm ℤ a).natAbs = 27)
    (hcube : ∀ x : R, ∃ t : ZMod 4051, (Algebra.norm ℤ x : ZMod 4051) = t^3) :
    orderOf (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩) = 3 :=
  anchor_class_order P Q hP hQ a hsplit haQ hPNorm haNorm (no_absolute_norm_three hcube)

#print axioms Tame4051.anchor_class_order_from_cubic_norms
#print axioms Tame4051.anchor_principal_cube
#print axioms Tame4051.anchor_class_order

end Tame4051

namespace Tame4051

open nonZeroDivisors

/-- The cubic mate residue sends the numerator to an invertible element; the
displayed inverse works over every nontrivial ring with the given quadratic relation. -/
theorem mate_numerator_unit {S : Type*} [CommRing S] [Nontrivial S]
    (t a : S) (h3 : (3 : S) = 0) (ht : t^2-t-1 = 0)
    (ha : 161*a = 68752983 + 142255646*t + 1576310*t^2) :
    a ≠ 0 := by
  have hp : (68752983 : S) + 142255646*t + 1576310*t^2 = t+2 := by
    calc
      _ = 1576310*(t^2-t-1) + (t+2) + 3*(23443097+47943985*t) := by ring
      _ = _ := by rw [ht, h3]; simp
  have hti : t*(t+2)=1 := by
    calc
      _ = (t^2-t-1) + (1 + 3*t) := by ring
      _ = _ := by rw [ht, h3]; simp
  intro haz
  rw [haz, mul_zero, hp] at ha
  rw [← ha, mul_zero] at hti
  exact zero_ne_one hti

theorem norm_character_from_coordinate (n A B C : ℤ)
    (h : 161^3*n = cubNorm A B C) :
    ∃ t : ZMod 4051, (n : ZMod 4051) = t^3 := by
  let hprime : Fact (Nat.Prime 4051) := ⟨by norm_num⟩
  have hcast := congrArg (fun z : ℤ => (z : ZMod 4051)) h
  unfold cubNorm at hcast
  push_cast at hcast
  rw [show (65642404 : ZMod 4051) = 0 by decide,
      show (32821202 : ZMod 4051) = 0 by decide,
      show (16204 : ZMod 4051) = 0 by decide,
      show (16410601 : ZMod 4051) = 0 by decide,
      show (12153 : ZMod 4051) = 0 by decide,
      show (8102 : ZMod 4051) = 0 by decide,
      show (4051 : ZMod 4051) = 0 by decide] at hcast
  simp only [zero_add, zero_mul, sub_zero] at hcast
  refine ⟨(A : ZMod 4051) / 161, ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 3 (show (161 : ZMod 4051) ≠ 0 by decide))).mpr
  rw [mul_comm]
  have hv := congrArg (fun n : ℕ => (n : ZMod 4051))
    (show (161 : ℕ)^3 = 4173281 by norm_num)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hv
  rw [hv]
  exact hcast

set_option maxHeartbeats 600000 in
/-- A literal marked prime in a finite free Dedekind domain has class order
three once its two concrete residue quotients and determinant coordinates are supplied. -/
theorem exact_marked_prime_order {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q) (θ a : R)
    (hsplit : Ideal.span {(3 : R)} = P * Q)
    (hPq : R ⧸ P ≃+* ZMod 3)
    (hQ3 : (3 : R ⧸ Q) = 0)
    (hQθ : (Ideal.Quotient.mk Q θ)^2 - Ideal.Quotient.mk Q θ - 1 = 0)
    (ha : 161*a = 68752983 + 142255646*θ + 1576310*θ^2)
    (ha_coord : 161^3 * Algebra.norm ℤ a = cubNorm 68752983 142255646 1576310)
    (hc : ∀ x : R, ∃ A B C : ℤ, 161^3 * Algebra.norm ℤ x = cubNorm A B C) :
    orderOf (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩) = 3 := by
  have hPNorm : Ideal.absNorm P = 3 := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr hPq.toEquiv]
    exact Nat.card_zmod 3
  let hqn : Q.IsPrime := Ideal.isPrime_of_prime hQ
  let f := Ideal.Quotient.mk Q
  have haQ : a ∉ Q := by
    have hf : 161*f a = 68752983 + 142255646*f θ + 1576310*(f θ)^2 := by
      simpa only [map_mul,map_add,map_pow,map_ofNat] using congrArg f ha
    exact fun haq => mate_numerator_unit (f θ) (f a) hQ3 hQθ hf
      ((Ideal.Quotient.eq_zero_iff_mem).2 haq)
  have haNorm : (Algebra.norm ℤ a).natAbs = 27 := by
    rw [numeratorNorm] at ha_coord
    have he : Algebra.norm ℤ a = 27 := by omega
    rw [he]
    decide
  exact anchor_class_order_from_cubic_norms P Q hP hQ a hsplit haQ hPNorm haNorm
    (fun x => by
      obtain ⟨A, B, C, hx⟩ := hc x
      exact norm_character_from_coordinate _ A B C hx)

#print axioms Tame4051.exact_marked_prime_order

end Tame4051

namespace Tame4051

open nonZeroDivisors UniqueFactorizationMonoid

theorem exact_anchor_multiplicities {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] [Module.Free ℤ R] [Module.Finite ℤ R]
    (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q)
    (a : R) (hsplit : Ideal.span {(3 : R)} = P * Q) (haQ : a ∉ Q)
    (hPNorm : Ideal.absNorm P = 3) (haNorm : (Algebra.norm ℤ a).natAbs = 27) :
    normalizedFactors (Ideal.span {a}) = Multiset.replicate 3 P := by
  rw [anchor_principal_cube P Q hP hQ a hsplit haQ hPNorm haNorm,
    normalizedFactors_of_irreducible_pow hP.irreducible, normalize_eq]

/-- The degree-weighted mate discrepancy vanishes in the actual class group. -/
theorem cubic_mate_agrees {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P Q : Ideal R) (hP : Prime P) (hQ : Prime Q)
    (hsplit : Ideal.span {(3 : R)} = P * Q)
    (hord : orderOf (ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩) = 3) :
    ClassGroup.mk0 ⟨Q, mem_nonZeroDivisors_of_ne_zero hQ.ne_zero⟩ =
      ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩ ^ 2 := by
  let p : (Ideal R)⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩
  let q : (Ideal R)⁰ := ⟨Q, mem_nonZeroDivisors_of_ne_zero hQ.ne_zero⟩
  change ClassGroup.mk0 q = ClassGroup.mk0 p ^ 2
  have hmul : ClassGroup.mk0 p * ClassGroup.mk0 q = 1 := by
    rw [← map_mul]
    apply (ClassGroup.mk0_eq_one_iff (mul_mem p.prop q.prop)).mpr
    change (P * Q).IsPrincipal
    rw [← hsplit]
    exact ⟨3, rfl⟩
  have hp := pow_orderOf_eq_one (ClassGroup.mk0 p)
  change orderOf (ClassGroup.mk0 p) = 3 at hord
  rw [hord] at hp
  apply mul_left_cancel (a := ClassGroup.mk0 p)
  rw [hmul, ← pow_succ', hp]

#print axioms Tame4051.exact_anchor_multiplicities
#print axioms Tame4051.cubic_mate_agrees

end Tame4051
