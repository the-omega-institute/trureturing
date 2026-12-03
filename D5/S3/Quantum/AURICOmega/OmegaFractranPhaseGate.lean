/- GID: D5/S3/Quantum/AURICOmega/OmegaFractranPhaseGate
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OmegaFractranPhaseGate
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Prime-power flags give exact ordered selection in quaternion divisibility gates. -/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.List.Find

import OmegaBuild.Commands
public import OmegaMath.Computability.QuaternionFractran
import OmegaMath.Geometry.BargmannGram.Identities

/-! Omega original.

Exact selection and output of prime-power flagged quaternion gates.
-/

compile_only_with_mathlib

namespace D5.S3.Quantum.AURICOmega.OmegaFractranPhaseGate

open Quaternion

noncomputable section

private theorem enabled_iff_flag_covers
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

open Omega.Geometry.BargmannGram (Quad4)
open Omega.Computability.QuaternionFractran (Step Enabled)

private def asQuaternion (x : Quad4) : ℍ[ℤ] :=
  ⟨x.w, x.x, x.y, x.z⟩

private def asQuad4 (x : ℍ[ℤ]) : Quad4 :=
  ⟨x.re, x.imI, x.imJ, x.imK⟩

@[simp] private theorem quad_roundtrip (x : Quad4) : asQuad4 (asQuaternion x) = x := by
  cases x
  rfl

@[simp] private theorem quaternion_roundtrip (x : ℍ[ℤ]) : asQuaternion (asQuad4 x) = x := by
  cases x
  rfl

@[simp] private theorem asQuaternion_mul (x y : Quad4) :
    asQuaternion (x.mul y) = asQuaternion x * asQuaternion y := by
  ext <;> simp only [asQuaternion, Quad4.mul, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> rfl

@[simp] private theorem asQuaternion_scale (n : ℕ) (x : Quad4) :
    asQuaternion (Quad4.scale (Omega.Int.ofNat n) x) = (n : ℤ) • asQuaternion x := by
  rfl

private theorem asQuaternion_normSq (x : Quad4) :
    normSq (asQuaternion x) = (x.normSq : ℤ) := by
  change normSq (asQuaternion x) = Int.ofNat x.normSq
  rw [x.normSq_cast]
  simp only [normSq_def', asQuaternion, Quad4.dot]
  change x.w^2 + x.x^2 + x.y^2 + x.z^2 = x.w*x.w + x.x*x.x + (x.y*x.y + x.z*x.z)
  ring

/-- A prime-power divisor gate opens precisely up to the input flag exponent. -/
public theorem enabled_iff_flag_covers_index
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

private theorem actual_selected_step {p : ℕ} (hp : p.Prime) (r : ℕ) (work rotor : Quad4) :
    Step (Quad4.scale (Omega.Int.ofNat (p ^ r)) work) rotor
      (p ^ r) (work.mul rotor) := by
  refine ⟨pow_ne_zero r hp.ne_zero, ?_⟩
  apply (Function.LeftInverse.injective quad_roundtrip)
  rw [asQuaternion_mul, asQuaternion_scale, asQuaternion_scale, asQuaternion_mul, smul_mul_assoc]

private theorem ordered_find_selected {r : ℕ} (indices : List ℕ)
    (descending : indices.Pairwise (· ≥ ·)) (contains : r ∈ indices) :
    indices.find? (fun j => decide (j ≤ r)) = some r := by
  induction indices with
  | nil => simp at contains
  | cons j rest ih =>
    obtain ⟨before, restDescending⟩ := List.pairwise_cons.mp descending
    by_cases same : j = r
    · subst j
      simp
    · have inRest := (List.mem_cons.mp contains).resolve_left (Ne.symm same)
      have excluded := Nat.not_le_of_lt (lt_of_le_of_ne (before r inRest) (Ne.symm same))
      simp [excluded, ih restDescending inRest]

private theorem actual_list_selects {p : ℕ} (hp : p.Prime) {r : ℕ} (work : Quad4)
    (rotor : ℕ → Quad4) (indices : List ℕ)
    (descending : indices.Pairwise (· ≥ ·)) (contains : r ∈ indices)
    (hwork : ¬ p ∣ work.normSq) (hrotor : ∀ j ∈ indices, ¬ p ∣ (rotor j).normSq) :
    letI := Classical.propDecidable
    (indices.find? (fun j => decide
      (Enabled (Quad4.scale (Omega.Int.ofNat (p ^ r)) work) (rotor j) (p ^ j)))) =
      some r := by
  classical
  calc
    _ = indices.find? (fun j => decide (j ≤ r)) := by
      apply List.find?_congr
      intro j member
      exact decide_eq_decide.mpr
        (enabled_iff_flag_covers_index hp work (rotor j) hwork (hrotor j member))
    _ = some r := ordered_find_selected indices descending contains

private theorem output_norm_coprime {p : ℕ} (hp : p.Prime) (work rotor : Quad4)
    (hwork : ¬ p ∣ work.normSq) (hrotor : ¬ p ∣ rotor.normSq) :
    ¬ p ∣ (work.mul rotor).normSq := by
  rw [Omega.Geometry.BargmannGram.Quad4.normSq_mul]
  exact fun divisibility => (hp.dvd_mul.mp divisibility).elim hwork hrotor


/-- A nonincreasing list selects the flagged rotor, emits the unflagged product, and
preserves the norm's coprimality with the flag prime for subsequent selections. -/
public theorem select_gate {p : ℕ} (hp : p.Prime) {r : ℕ} (work : Quad4)
    (rotor : ℕ → Quad4) (indices : List ℕ)
    (descending : indices.Pairwise (· ≥ ·)) (contains : r ∈ indices)
    (hwork : ¬ p ∣ work.normSq) (hrotor : ∀ j ∈ indices, ¬ p ∣ (rotor j).normSq) :
    letI := Classical.propDecidable
    let input := Quad4.scale (Omega.Int.ofNat (p ^ r)) work
    (indices.find? (fun j => decide (Enabled input (rotor j) (p ^ j)))) = some r ∧
      (∀ next, Step input (rotor r) (p ^ r) next ↔ next = work.mul (rotor r)) ∧
        ¬ p ∣ (work.mul (rotor r)).normSq := by
  refine ⟨actual_list_selects hp work rotor indices descending contains hwork hrotor,
    ?_, output_norm_coprime hp work (rotor r) hwork (hrotor r contains)⟩
  intro next
  have selected := actual_selected_step hp r work (rotor r)
  exact ⟨fun transition => transition.deterministic selected, fun h => h.symm ▸ selected⟩

private def asRealQuaternion (x : Quad4) : ℍ[ℝ] :=
  ⟨x.w, x.x, x.y, x.z⟩

private theorem asRealQuaternion_mul (x y : Quad4) :
    asRealQuaternion (x.mul y) = asRealQuaternion x * asRealQuaternion y := by
  have castSub (a b : ℤ) : ((Omega.Int.sub a b : ℤ) : ℝ) = (a : ℝ) - (b : ℝ) :=
    Int.cast_sub a b
  ext <;> simp [asRealQuaternion, Quad4.mul, castSub, sub_eq_add_neg]

/-- The real quaternion represented by an integer quaternion with radial denominator `d`. -/
public noncomputable def radialReadout (x : Quad4) (d : ℝ) : ℍ[ℝ] :=
  d⁻¹ • asRealQuaternion x

/-- The radial readout using the positive norm of a nonzero work quaternion. -/
public noncomputable def normalizedReadout (x : Quad4) : ℍ[ℝ] :=
  radialReadout x (Real.sqrt (x.normSq : ℝ))

/-- A table of rational unit rotors with denominators coprime to the flag prime
selects the required rotor and multiplies the work readout by that unit rotor. -/
public theorem select_normalized_phase {p : ℕ} (hp : p.Prime) {r : ℕ} (work : Quad4)
    (rotor : ℕ → Quad4) (denom : ℕ → ℕ) (indices : List ℕ)
    (descending : indices.Pairwise (· ≥ ·)) (contains : r ∈ indices)
    (hwork : ¬ p ∣ work.normSq) (hdenom : ∀ j ∈ indices, ¬ p ∣ denom j)
    (hunit : ∀ j ∈ indices, (rotor j).normSq = denom j ^ 2) :
    letI := Classical.propDecidable
    let input := Quad4.scale (Omega.Int.ofNat (p ^ r)) work
    (indices.find? (fun j => decide (Enabled input (rotor j) (p ^ j)))) = some r ∧
      (∀ next, Step input (rotor r) (p ^ r) next ↔ next = work.mul (rotor r)) ∧
        normalizedReadout (work.mul (rotor r)) =
          normalizedReadout work * radialReadout (rotor r) (denom r) := by
  have hrotor (j : ℕ) (member : j ∈ indices) : ¬ p ∣ (rotor j).normSq := by
    rw [hunit j member]
    exact fun h => hdenom j member (hp.dvd_of_dvd_pow h)
  obtain ⟨chosen, output, _⟩ := select_gate hp work rotor indices descending contains hwork hrotor
  refine ⟨chosen, output, ?_⟩
  have outputNorm : (work.mul (rotor r)).normSq = work.normSq * denom r ^ 2 := by
    rw [Omega.Geometry.BargmannGram.Quad4.normSq_mul, hunit r contains]
    rfl
  rw [normalizedReadout, outputNorm, Nat.cast_mul, Nat.cast_pow,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    normalizedReadout, radialReadout, radialReadout, radialReadout,
    asRealQuaternion_mul, smul_mul_smul_comm, mul_inv_rev, mul_comm (denom r : ℝ)⁻¹]

end

end D5.S3.Quantum.AURICOmega.OmegaFractranPhaseGate
