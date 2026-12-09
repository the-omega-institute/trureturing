/- GID: D5/S3/Geometry/Lorentz/ScalarRotationCompensation
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/ScalarRotationCompensation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scalar rotation compensation is rigid for kinetic Gram preservation. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Pointwise kinetic Gram preservation and detection of a rotation mismatch. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ScalarRotationCompensation

abbrev Doublet := ℝ × ℝ
abbrev FourJet := Fin 4 → Doublet

def pairing (v w : Doublet) : ℝ := v.1 * w.1 + v.2 * w.2

def rotatedJet (c s r : ℝ) (v d : Doublet) : Doublet :=
  (c * d.1 + s * d.2 + r * (-s * v.1 + c * v.2),
   -s * d.1 + c * d.2 - r * (c * v.1 + s * v.2))

/-- The Euclidean squared norm summed over the four jet axes. -/
def jetEnergy (d : FourJet) : ℝ := ∑ i, pairing (d i) (d i)

def mismatch (ω a : Fin 4 → ℝ) : ℝ := ∑ i, (ω i - a i) ^ 2

private theorem rotated_pairing (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1)
    (r q : ℝ) (v d e : Doublet) :
    pairing (rotatedJet c s r v d) (rotatedJet c s q v e) =
      pairing d e + q * (d.1 * v.2 - d.2 * v.1) +
        r * (e.1 * v.2 - e.2 * v.1) + r * q * pairing v v := by
  rcases v with ⟨v₁, v₂⟩
  rcases d with ⟨d₁, d₂⟩
  rcases e with ⟨e₁, e₂⟩
  dsimp [pairing, rotatedJet]
  linear_combination (d₁ * e₁ + d₂ * e₂ + q * (d₁ * v₂ - d₂ * v₁) +
    r * (e₁ * v₂ - e₂ * v₁) + r * q * (v₁ * v₁ + v₂ * v₂)) * hu

/-- The squared compensation mismatch is the even squared jet norm excess per
unit field magnitude. Full Gram preservation for arbitrary jets is rigid. -/
def jetLaw (ω a : Fin 4 → ℝ) (defect : ℝ) : Prop :=
  ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
    let rot := fun (v : Doublet) (d : FourJet) i => rotatedJet c s (ω i - a i) v (d i)
    (∀ (v : Doublet) (d : FourJet) (i j : Fin 4),
      pairing (rot v d i) (rot v d j) =
        pairing (d i) (d j) + (ω j - a j) * ((d i).1 * v.2 - (d i).2 * v.1) +
          (ω i - a i) * ((d j).1 * v.2 - (d j).2 * v.1) +
            (ω i - a i) * (ω j - a j) * pairing v v) ∧
    (∀ (v : Doublet) (d : FourJet),
      (jetEnergy (rot v d) + jetEnergy (rot v (fun i => (-(d i).1, -(d i).2)))) / 2 -
        jetEnergy d = defect * pairing v v) ∧
    ((∀ (v : Doublet) (d : FourJet) (i j : Fin 4),
      pairing (rot v d i) (rot v d j) = pairing (d i) (d j)) ↔ a = ω)

private theorem jetLaw_at_mismatch (ω a : Fin 4 → ℝ) : jetLaw ω a (mismatch ω a) := by
  change jetLaw ω a (mismatch ω a)
  intro c s hu
  dsimp only
  refine ⟨fun v d i j => rotated_pairing c s hu _ _ v (d i) (d j), ?_, ?_⟩
  · intro v d
    unfold jetEnergy mismatch
    rw [← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul,
      ← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [rotated_pairing c s hu, rotated_pairing c s hu]
    dsimp [pairing]
    ring
  · constructor
    · intro h
      funext i
      have hzero := h (1, 0) (fun _ => (0, 0)) i i
      rw [rotated_pairing c s hu] at hzero
      norm_num [pairing] at hzero
      exact (sub_eq_zero.mp hzero).symm
    · rintro rfl v d i j
      rw [rotated_pairing c s hu]
      simp

/-- Within the rotated jet ansatz, universal Gram preservation determines the angular
compensation. Averaging two squared jet norms determines the quadratic defect. -/
theorem scalar_rotation_compensation (angles : (Fin 4 → ℝ) × (Fin 4 → ℝ))
    (coefficient : ℝ) :
    let defect := mismatch angles.1 angles.2
    jetLaw angles.1 angles.2 coefficient ↔ coefficient = defect := by
  rcases angles with ⟨ω, a⟩
  change jetLaw ω a coefficient ↔ coefficient = mismatch ω a
  constructor
  · intro h
    have heven := (h 1 0 (by norm_num)).2.1 (1, 0) (fun _ => (0, 0))
    have hactual := (jetLaw_at_mismatch ω a 1 0 (by norm_num)).2.1 (1, 0) (fun _ => (0, 0))
    have hcoeff := heven.symm.trans hactual
    simpa [pairing] using hcoeff
  · rintro rfl
    exact jetLaw_at_mismatch ω a

end ScalarRotationCompensation
