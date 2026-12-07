module
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.GroupWithZero.Divisibility

set_option maxHeartbeats 20000
set_option maxRecDepth 128
set_option profiler true
set_option profiler.threshold 0

namespace D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNormDiagnostic

open MonoidAlgebra

universe u v
variable {Q : Type u} [CommGroup Q]

private theorem modular_norm_eq_zero {K : Type v} [CommRing K]
    (p j : ℕ) (hp : p.Prime) (hj : 0 < j) [CharP K p]
    (hcoeff : ∀ c : K, c ^ (p ^ j) = c)
    (hpower : ∀ g : Q, g ^ (p ^ j) = g⁻¹)
    (b : MonoidAlgebra K Q)
    (hb : b * mapDomainRingHom K invMonoidHom b = 0) : b = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (MonoidAlgebra K Q) p :=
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


end D5.S3.FiniteGroups.GroupAlgebra.SelfConjugateNormDiagnostic
