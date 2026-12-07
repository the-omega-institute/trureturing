/- GID: D5/S3/Quantum/Dynamics/OddPrimeRationalEcho
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/OddPrimeRationalEcho
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An odd prime divisor of B dividing neither A nor the squared seed norm forces nonzero terminal overlap for every dyadically scaled gate word. -/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-! Consider two integer paths with calibration parameters A and B and common seed v.
If an odd prime divides B and divides neither A nor v · v, every finite word
of dyadically scaled orthogonal controls has nonzero terminal overlap. -/

namespace D5.S3.Quantum.Dynamics.OddPrimeRationalEcho

open Matrix
open scoped BigOperators Matrix

variable {d : ℕ}

abbrev Vec (d : ℕ) := Fin d → ℤ
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- All matrices are unnormalized. A normalized control divides by the square
root of its power-of-two Gram scale. -/
structure Step (d : ℕ) where
  control : Mat d
  turn : Mat d
  shift : ℕ
  gram : controlᵀ * control = (2 ^ shift : ℤ) • 1

/-- Apply the common control and insert the return on the second path.
Composition uses the matrix convention, with the rightmost step first. -/
def paths (a b : ℤ) (seed : Vec d) : List (Step d) → Vec d × Vec d
  | [] => (seed, seed)
  | gate :: rest =>
    let q := paths a b seed rest
    let u := gate.control *ᵥ q.1
    let v := gate.control *ᵥ q.2
    (u, fun i => a^2 * v i + b^2 * (gate.turn *ᵥ v) i)

private theorem norm_control (g : Step d) (v : Vec d) :
    (g.control *ᵥ v) ⬝ᵥ (g.control *ᵥ v) = (2:ℤ)^g.shift * (v ⬝ᵥ v) := by
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, g.gram, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]

private theorem residue_control {p : ℕ} (m : Mat d) (u v : Vec d) (r : ZMod p)
    (agree : ∀ i, (v i : ZMod p) = r * (u i : ZMod p)) (i : Fin d) :
    ((m *ᵥ v) i : ZMod p) = r * ((m *ᵥ u) i : ZMod p) := by
  simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, agree]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem word_invariant {p : ℕ} (a b : ℤ) (hb : (b : ZMod p) = 0)
    (v : Vec d) (w : List (Step d)) :
    (∀ i, ((paths a b v w).2 i : ZMod p) =
      ((a : ZMod p)^2)^w.length * ((paths a b v w).1 i : ZMod p)) ∧
    (paths a b v w).1 ⬝ᵥ (paths a b v w).1 =
      (2:ℤ)^(w.map Step.shift).sum * (v ⬝ᵥ v) := by
  induction w with
  | nil => simp [paths]
  | cons g w ih =>
    constructor
    · intro i
      simp only [paths, List.length_cons, Int.cast_add, Int.cast_mul, Int.cast_pow,
        hb, pow_succ]
      rw [residue_control g.control _ _ _ ih.1 i]
      ring
    · simp only [paths, List.map_cons, List.sum_cons, norm_control, ih.2, pow_add]
      ring

/-- A finite word with dyadically scaled orthogonal controls cannot make the
two returns orthogonal when an odd prime divides the calibration denominator
and divides neither its numerator nor the initial squared norm. -/
theorem odd_prime_overlap_ne_zero (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2)
    (a b : ℤ) (ha : ¬(p : ℤ) ∣ a) (hb : (p : ℤ) ∣ b)
    (v : Vec d) (hv : ¬ (p : ℤ) ∣ (v ⬝ᵥ v))
    (w : List (Step d)) :
    (paths a b v w).1 ⬝ᵥ (paths a b v w).2 ≠ 0 := by
  obtain ⟨coord,norm⟩ := word_invariant a b ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).2 hb) v w
  have hn : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 h)
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 h))
  have cross : (((paths a b v w).1 ⬝ᵥ (paths a b v w).2 : ℤ) : ZMod p) =
      ((a : ZMod p)^2)^w.length * (((paths a b v w).1 ⬝ᵥ (paths a b v w).1 : ℤ) : ZMod p) := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, coord, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hseed : ((v ⬝ᵥ v : ℤ) : ZMod p) ≠ 0 :=
    fun h => hv ((ZMod.intCast_zmod_eq_zero_iff_dvd (v ⬝ᵥ v) p).1 h)
  rw [norm] at cross
  push_cast at cross
  intro h
  rw [h, Int.cast_zero] at cross
  exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn))
    (mul_ne_zero (pow_ne_zero _ htwo) hseed)) cross.symm

end D5.S3.Quantum.Dynamics.OddPrimeRationalEcho
