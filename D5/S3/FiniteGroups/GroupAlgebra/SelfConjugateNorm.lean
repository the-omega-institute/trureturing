/- GID: D5/S3/FiniteGroups/GroupAlgebra/SelfConjugateNorm
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GroupAlgebra/SelfConjugateNorm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.MonoidAlgebra.MapDomain]
   utility: none
   digest: Exact signed prime-power divisibility of a self-conjugate integral group-ring norm. -/

module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.GroupWithZero.Divisibility


/-!
The involution is `mapDomainRingHom _ invMonoidHom`: it inverts group
elements and fixes coefficients. A common positive Frobenius power acting
as inversion yields an exact integral norm-divisibility law. The group
need not be finite and coefficients may have either sign.
-/

public section

set_option maxRecDepth 128

namespace D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm

open MonoidAlgebra

universe u v
variable {Q : Type u} [CommGroup Q]

set_option maxHeartbeats 20000 in
-- Bound elaboration of the Frobenius homomorphism identity.
private theorem modular_norm_eq_zero {K : Type v} [CommRing K]
    (p j : ℕ) (hp : p.Prime) (hj : 0 < j) [CharP K p]
    (hcoeff : ∀ c : K, c ^ (p ^ j) = c)
    (hpower : ∀ g : Q, g ^ (p ^ j) = g⁻¹)
    (b : MonoidAlgebra K Q)
    (hb : b * mapDomainRingHom K invMonoidHom b = 0) : b = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP (MonoidAlgebra K Q) p :=
    charP_of_injective_ringHom (f := singleOneRingHom)
      (by
        intro a c h
        simpa using congrArg (fun x : MonoidAlgebra K Q => x.coeff 1) h) p
  let iota := mapDomainRingHom K (invMonoidHom : Q →* Q)
  have hF : iterateFrobenius (MonoidAlgebra K Q) p j = iota := by
    apply MonoidAlgebra.ringHom_ext
    · intro c
      change (single 1 c) ^ (p ^ j) = iota (single 1 c)
      simp [iota, single_pow, mapDomainRingHom, hcoeff]
    · intro g
      change (single g 1) ^ (p ^ j) = iota (single g 1)
      simp [iota, single_pow, mapDomainRingHom, hpower]
  have hf (x : MonoidAlgebra K Q) : x ^ (p ^ j) = iota x :=
    DFunLike.congr_fun hF x
  have hi (x : MonoidAlgebra K Q) : iota (iota x) = x := by
    have hcomp :
        (mapDomainRingHom K (invMonoidHom : Q →* Q)).comp
          (mapDomainRingHom K (invMonoidHom : Q →* Q)) =
        RingHom.id (MonoidAlgebra K Q) := by
      rw [← mapDomainRingHom_comp]
      simp only [invMonoidHom_comp_invMonoidHom, mapDomainRingHom_id]
    exact congrArg
      (fun f : MonoidAlgebra K Q →+* MonoidAlgebra K Q => f x) hcomp
  have hr : 2 ≤ p ^ j := by
    calc
      2 ≤ p := hp.two_le
      _ ≤ p ^ j := Nat.le_pow hj
  have hzero : b ^ (p ^ j + 1) = 0 := by
    rw [pow_succ, hf, mul_comm]
    exact hb
  have hexp : (p ^ j + 1) * (p ^ j - 1) + 1 = p ^ j * p ^ j := by
    have hsub : p ^ j - 1 + 1 = p ^ j := by omega
    nlinarith
  calc
    b = b ^ (p ^ j * p ^ j) := by rw [pow_mul, hf, hf, hi]
    _ = (b ^ (p ^ j + 1)) ^ (p ^ j - 1) * b := by
      rw [← pow_mul, ← pow_succ, hexp]
    _ = 0 := by rw [hzero, zero_pow (by omega), zero_mul]

set_option maxHeartbeats 2000 in
-- Coefficient reduction needs only a small elaboration budget.
private theorem prime_dvd_coeff_of_norm (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (hpower : ∀ g : Q, g ^ (p ^ j) = g⁻¹) (T : MonoidAlgebra ℤ Q)
    (h : ∀ g, (p : ℤ) ∣ (T * mapDomainRingHom ℤ invMonoidHom T).coeff g) :
    ∀ g, (p : ℤ) ∣ T.coeff g := by
  let : Fact p.Prime := ⟨hp⟩
  let rho := mapRingHom Q (Int.castRingHom (ZMod p))
  have hcomm (x : MonoidAlgebra ℤ Q) :
      rho (mapDomainRingHom ℤ invMonoidHom x) =
        mapDomainRingHom (ZMod p) invMonoidHom (rho x) :=
    DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom
      (Int.castRingHom (ZMod p)) (invMonoidHom : Q →* Q)) x
  have hn : rho T * mapDomainRingHom (ZMod p) invMonoidHom (rho T) = 0 := by
    rw [← hcomm, ← map_mul]
    ext g
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h g)
  have hz := modular_norm_eq_zero p j hp hj (fun c => ZMod.pow_card_pow c) hpower (rho T) hn
  intro g
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have hc := congrArg (fun x : MonoidAlgebra (ZMod p) Q => x.coeff g) hz
  simpa [rho] using hc

set_option maxHeartbeats 2000 in
-- The finite-support quotient construction is coefficientwise.
private theorem scalar_factor (t : ℤ) (T : MonoidAlgebra ℤ Q)
    (h : ∀ g, t ∣ T.coeff g) :
    ∃ U : MonoidAlgebra ℤ Q, T = single 1 t * U := by
  let U : MonoidAlgebra ℤ Q := .ofCoeff (T.coeff.mapRange (fun z => z / t) (by simp))
  refine ⟨U, ?_⟩
  ext g
  rw [coeff_single_one_mul]
  change T.coeff g = t * (T.coeff g / t)
  exact (Int.mul_ediv_cancel' (h g)).symm

set_option maxHeartbeats 6000 in
-- Keep scalar-map and product regrouping elaboration bounded.
private theorem norm_scalar_coeff (t : ℤ) (U : MonoidAlgebra ℤ Q) (g : Q) :
    ((single 1 t * U) * mapDomainRingHom ℤ invMonoidHom (single 1 t * U)).coeff g =
      t ^ 2 * (U * mapDomainRingHom ℤ invMonoidHom U).coeff g := by
  have heq : (single 1 t * U) * mapDomainRingHom ℤ invMonoidHom (single 1 t * U) =
      single 1 (t ^ 2) * (U * mapDomainRingHom ℤ invMonoidHom U) := by
    simp only [map_mul]
    have hs : mapDomainRingHom ℤ (invMonoidHom : Q →* Q) (single 1 t) = single 1 t := by
      simp [mapDomainRingHom]
    have hss : (single (1 : Q) t : MonoidAlgebra ℤ Q) * single 1 t =
        single 1 (t ^ 2) := by
      simpa only [one_mul, pow_two] using (single_mul_single (1 : Q) 1 t t)
    rw [hs]
    exact (mul_mul_mul_comm _ _ _ _).trans
      (congrArg (fun x : MonoidAlgebra ℤ Q =>
        x * (U * mapDomainRingHom ℤ invMonoidHom U)) hss)
  rw [heq, coeff_single_one_mul]

set_option maxHeartbeats 6000 in
-- Bound the strong-induction and integer-cancellation proof.
/-- Under a common positive Frobenius inversion power, divisibility of every
norm coefficient by `p^n` is equivalent to divisibility of every signed
coefficient by `p^((n+1)/2)`. No finite-group or nonzero premise is used. -/
theorem norm_coeff_dvd_prime_pow_iff (p j : ℕ) (hp : p.Prime) (hj : 0 < j)
    (hpower : ∀ g : Q, g ^ (p ^ j) = g⁻¹) (T : MonoidAlgebra ℤ Q) (n : ℕ) :
    (∀ g, (p : ℤ) ^ n ∣ (T * mapDomainRingHom ℤ invMonoidHom T).coeff g) ↔
      ∀ g, (p : ℤ) ^ ((n + 1) / 2) ∣ T.coeff g := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · induction n using Nat.strong_induction_on generalizing T with
    | h n ih =>
      intro hn
      by_cases hn0 : n = 0
      · subst n
        simp
      have hprime : ∀ g, (p : ℤ) ∣ (T * mapDomainRingHom ℤ invMonoidHom T).coeff g := by
        intro g
        exact (dvd_pow_self _ hn0).trans (hn g)
      obtain ⟨U, hU⟩ := scalar_factor (p : ℤ) T
        (prime_dvd_coeff_of_norm p j hp hj hpower T hprime)
      by_cases hn1 : n = 1
      · subst n
        intro g
        rw [hU, coeff_single_one_mul]
        simp
      have htwo : 2 ≤ n := by omega
      have hnU : ∀ g, (p : ℤ) ^ (n - 2) ∣
          (U * mapDomainRingHom ℤ invMonoidHom U).coeff g := by
        intro g
        have hg := hn g
        rw [hU, norm_scalar_coeff] at hg
        have he : n = 2 + (n - 2) := by omega
        rw [he, pow_add] at hg
        exact (mul_dvd_mul_iff_left (pow_ne_zero 2 hpz)).mp hg
      have hrec := ih (n - 2) (by omega) U hnU
      intro g
      rw [hU, coeff_single_one_mul]
      have he : (n + 1) / 2 = 1 + ((n - 2 + 1) / 2) := by omega
      rw [he, pow_add, pow_one]
      exact mul_dvd_mul_left _ (hrec g)
  · intro h
    obtain ⟨U, hU⟩ := scalar_factor ((p : ℤ) ^ ((n + 1) / 2)) T h
    intro g
    rw [hU, norm_scalar_coeff, ← pow_mul]
    exact (pow_dvd_pow _ (by omega : n ≤ (n + 1) / 2 * 2)).trans (dvd_mul_right _ _)

end D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNorm
