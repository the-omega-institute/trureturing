/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometerCount
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometerCount
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Count the successful ordered lists by translating the torsion set to each origin. -/

import D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
import Mathlib.Algebra.Group.Basic
import Mathlib.SetTheory.Cardinal.Finite
import OmegaBuild.Commands

compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer

universe u
variable {A : Type u}

/-- The actual successful ordered lists. Origins and bases are recovered from the first row. -/
def Samples (G : Omega.AddGroup A) (r j : Nat) :=
  {qs : List (Row A) // ∃ o b, qs = measurement G r j o b ∧ passes G r j o b}

/-- Interpret the Omega group operations as the ordinary multiplicative group operations. -/
def ofGroup (A : Type u) [Group A] : Omega.AddGroup A :=
  Omega.AddGroup.ofOperations 1 (· * ·) (·⁻¹)

private theorem ofGroup_laws (A : Type u) [Group A] : (ofGroup A).Laws :=
  ⟨mul_assoc, one_mul, inv_mul_cancel⟩

private theorem multiple_eq_pow [Group A] (x : A) (j : Nat) :
    multiple (ofGroup A) x j = x ^ j := by
  induction j with
  | zero => exact (pow_zero x).symm
  | succ j ih =>
    change multiple (ofGroup A) x j * x = x ^ (j + 1)
    rw [ih, pow_succ]

private theorem passes_iff_pow [Group A] (r j : Nat) (lo : 1 ≤ j) (hi : j ≤ 2 ^ r) (o b : A) :
    passes (ofGroup A) r j o b ↔ (b * o⁻¹) ^ j = 1 := by
  have h := (measurement_spec (ofGroup A) (ofGroup_laws A) r j lo hi o b).2
  rw [multiple_eq_pow] at h
  exact h

private noncomputable def samplesEquiv [Group A] (r j : Nat) (lo : 1 ≤ j)
    (hi : j ≤ 2 ^ (r + 1)) :
    (A × {x : A // x ^ j = 1}) ≃ Samples (ofGroup A) (r + 1) j := by
  let encode (p : A × {x : A // x ^ j = 1}) : Samples (ofGroup A) (r + 1) j :=
    ⟨measurement (ofGroup A) (r + 1) j p.1 (p.2.val * p.1),
      p.1, p.2.val * p.1, rfl,
      (passes_iff_pow (r + 1) j lo hi _ _).mpr (by simpa using p.2.property)⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro p q e
    have hPair : (p.1, p.2.val * p.1) = (q.1, q.2.val * q.1) :=
      measurement_injective (ofGroup A) r j hi (congrArg Subtype.val e)
    have ho := congrArg Prod.fst hPair
    have hb := congrArg Prod.snd hPair
    simp only at ho hb
    exact Prod.ext ho (Subtype.ext ((mul_left_inj (a := p.1)).mp (ho.symm ▸ hb)))
  · rintro ⟨qs, o, b, hq, hp⟩
    refine ⟨(o, ⟨b * o⁻¹, (passes_iff_pow (r + 1) j lo hi o b).mp hp⟩), ?_⟩
    apply Subtype.ext
    simpa [encode] using hq.symm

/-- Each origin contributes exactly one list per element whose (j)-th power is one. -/
theorem measurement_count [Group A] [Finite A] (r j : Nat) (lo : 1 ≤ j)
    (hi : j ≤ 2 ^ (r + 1)) :
    Nat.card (Samples (ofGroup A) (r + 1) j) =
      Nat.card A * Nat.card {x : A // x ^ j = 1} := by
  rw [← Nat.card_congr (samplesEquiv r j lo hi), Nat.card_prod]

end D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
