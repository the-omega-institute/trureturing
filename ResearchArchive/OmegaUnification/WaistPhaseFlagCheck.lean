import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int

import OmegaBuild.Commands
import OmegaMath.Computability.QuaternionFractran

/-! Exact selection and output of prime-power flagged quaternion gates. -/

compile_only_with_mathlib

namespace WaistPhaseFlagCheck

open Quaternion

noncomputable section

theorem enabled_iff_flag_covers
    {p : ℕ} (hp : p.Prime) {r j : ℕ} (work rotor : ℍ[ℤ])
    (hwork : ¬ (p : ℤ) ∣ normSq work) (hrotor : ¬ (p : ℤ) ∣ normSq rotor) :
    (∃ next : ℍ[ℤ], ((p : ℤ) ^ r • work) * rotor = (p : ℤ) ^ j • next) ↔ j ≤ r := by
  constructor
  · rintro ⟨next, hexact⟩
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnorm := congrArg (fun q : ℍ[ℤ] => normSq q) hexact
    rw [map_mul, normSq_smul, normSq_smul, ← pow_mul, ← pow_mul] at hnorm
    have hdiv : (p : ℤ) ^ (j * 2) ∣ (normSq work * normSq rotor) * (p : ℤ) ^ (r * 2) := by
      refine ⟨normSq next, ?_⟩
      calc
        (normSq work * normSq rotor) * (p : ℤ) ^ (r * 2) =
            (p : ℤ) ^ (r * 2) * normSq work * normSq rotor := by ac_rfl
        _ = (p : ℤ) ^ (j * 2) * normSq next := hnorm
    have hunit : ¬ (p : ℤ) ∣ normSq work * normSq rotor := by
      intro h
      exact (hprime.dvd_or_dvd h).elim hwork hrotor
    have hpower := hprime.pow_dvd_of_dvd_mul_left (j * 2) hunit hdiv
    have hle := (pow_dvd_pow_iff hprime.ne_zero hprime.not_isUnit).mp hpower
    omega
  · intro hle
    obtain ⟨quotient, hquotient⟩ := pow_dvd_pow (p : ℤ) hle
    refine ⟨quotient • (work * rotor), ?_⟩
    rw [smul_mul_assoc, hquotient, mul_smul]

example {p : ℕ} {r : ℕ} (work rotor : ℍ[ℤ]) :
    ((p : ℤ) ^ r • work) * rotor = (p : ℤ) ^ r • (work * rotor) :=
  smul_mul_assoc _ _ _

example {p : ℕ} (hp : p.Prime) (work rotor : ℍ[ℤ])
    (hwork : ¬ (p : ℤ) ∣ normSq work) (hrotor : ¬ (p : ℤ) ∣ normSq rotor) :
    ¬ (p : ℤ) ∣ normSq (work * rotor) := by
  rw [map_mul]
  intro h
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  exact (hprime.dvd_or_dvd h).elim hwork hrotor


open Omega.Geometry.BargmannGram (Quad4)
open Omega.Computability.QuaternionFractran (Step Enabled)

def asQuaternion (x : Quad4) : ℍ[ℤ] :=
  ⟨x.w, x.x, x.y, x.z⟩

def asQuad4 (x : ℍ[ℤ]) : Quad4 :=
  ⟨x.re, x.imI, x.imJ, x.imK⟩

@[simp] theorem quad_roundtrip (x : Quad4) : asQuad4 (asQuaternion x) = x := by
  cases x
  rfl

@[simp] theorem quaternion_roundtrip (x : ℍ[ℤ]) : asQuaternion (asQuad4 x) = x := by
  cases x
  rfl

@[simp] theorem asQuaternion_mul (x y : Quad4) :
    asQuaternion (x.mul y) = asQuaternion x * asQuaternion y := by
  ext <;> simp only [asQuaternion, Quad4.mul, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> rfl

@[simp] theorem asQuaternion_scale (n : ℕ) (x : Quad4) :
    asQuaternion (Quad4.scale (Omega.Int.ofNat n) x) = (n : ℤ) • asQuaternion x := by
  rfl

theorem asQuaternion_normSq (x : Quad4) :
    normSq (asQuaternion x) = (x.normSq : ℤ) := by
  change normSq (asQuaternion x) = Int.ofNat x.normSq
  rw [x.normSq_cast]
  simp only [normSq_def', asQuaternion, Quad4.dot]
  change x.w^2 + x.x^2 + x.y^2 + x.z^2 = x.w*x.w + x.x*x.x + (x.y*x.y + x.z*x.z)
  ring

theorem actual_enabled_iff
    {p : ℕ} (hp : p.Prime) {r j : ℕ} (work rotor : Quad4)
    (hwork : ¬ p ∣ work.normSq) (hrotor : ¬ p ∣ rotor.normSq) :
    Enabled (Quad4.scale (Omega.Int.ofNat (p ^ r)) work) rotor (p ^ j) ↔
      j ≤ r := by
  have workNorm : ¬ (p : ℤ) ∣ normSq (asQuaternion work) := by
    rwa [asQuaternion_normSq, Int.natCast_dvd_natCast]
  have rotorNorm : ¬ (p : ℤ) ∣ normSq (asQuaternion rotor) := by
    rwa [asQuaternion_normSq, Int.natCast_dvd_natCast]
  constructor
  · intro h
    apply (enabled_iff_flag_covers hp (asQuaternion work) (asQuaternion rotor)
      workNorm rotorNorm).mp
    exact h.elim fun q step =>
      ⟨asQuaternion q, by
        simpa only [asQuaternion_mul, asQuaternion_scale, Nat.cast_pow] using
          congrArg asQuaternion (step.right)⟩
  · intro h
    obtain ⟨q, hq⟩ := (enabled_iff_flag_covers hp (asQuaternion work)
      (asQuaternion rotor) workNorm rotorNorm).mpr h
    refine Omega.Exists.intro (asQuad4 q) ⟨pow_ne_zero j hp.ne_zero, ?_⟩
    apply (Function.LeftInverse.injective quad_roundtrip)
    simpa only [asQuaternion_mul, asQuaternion_scale, quaternion_roundtrip, Nat.cast_pow] using hq

theorem actual_selected_step {p : ℕ} (hp : p.Prime) (r : ℕ) (work rotor : Quad4) :
    Step (Quad4.scale (Omega.Int.ofNat (p ^ r)) work) rotor
      (p ^ r) (work.mul rotor) := by
  refine ⟨pow_ne_zero r hp.ne_zero, ?_⟩
  apply (Function.LeftInverse.injective quad_roundtrip)
  rw [asQuaternion_mul, asQuaternion_scale, asQuaternion_scale, asQuaternion_mul, smul_mul_assoc]

theorem ordered_find_selected {r : ℕ} (indices : List ℕ)
    (descending : indices.Pairwise (· > ·)) (contains : r ∈ indices) :
    indices.find? (fun j => decide (j ≤ r)) = some r := by
  induction indices with
  | nil => simp at contains
  | cons j rest ih =>
    obtain ⟨before, restDescending⟩ := List.pairwise_cons.mp descending
    rcases List.mem_cons.mp contains with equal | inRest
    · subst j
      simp
    · have excluded := Nat.not_le_of_lt (before r inRest)
      simp [excluded, ih restDescending inRest]

theorem actual_list_selects {p : ℕ} (hp : p.Prime) {r : ℕ} (work : Quad4)
    (rotor : ℕ → Quad4) (indices : List ℕ)
    (descending : indices.Pairwise (· > ·)) (contains : r ∈ indices)
    (hwork : ¬ p ∣ work.normSq) (hrotor : ∀ j, ¬ p ∣ (rotor j).normSq) :
    letI := Classical.propDecidable
    (indices.find? (fun j => decide
      (Enabled (Quad4.scale (Omega.Int.ofNat (p ^ r)) work) (rotor j) (p ^ j)))) =
      some r := by
  classical
  have equalPredicates :
      (fun j => decide
        (Enabled (Quad4.scale (Omega.Int.ofNat (p ^ r)) work) (rotor j) (p ^ j))) =
      (fun j => decide (j ≤ r)) := by
    funext j
    exact decide_eq_decide.mpr
      (actual_enabled_iff (r := r) (j := j) hp work (rotor j) hwork (hrotor j))
  change List.find? _ indices = _
  rw [equalPredicates]
  exact ordered_find_selected indices descending contains

theorem output_norm_coprime {p : ℕ} (hp : p.Prime) (work rotor : Quad4)
    (hwork : ¬ p ∣ work.normSq) (hrotor : ¬ p ∣ rotor.normSq) :
    ¬ p ∣ (work.mul rotor).normSq := by
  rw [Omega.Geometry.BargmannGram.Quad4.normSq_mul]
  exact fun divisibility => (hp.dvd_mul.mp divisibility).elim hwork hrotor

end

end WaistPhaseFlagCheck

#print axioms WaistPhaseFlagCheck.enabled_iff_flag_covers
#print axioms WaistPhaseFlagCheck.actual_enabled_iff
