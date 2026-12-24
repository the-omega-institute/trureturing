/- GID: D5/S3/Quantum/Analysis/NullConeGravity/RadiationPressureBranch
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/RadiationPressureBranch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The radiation constitutive equations have one timelike inverse and no solution off the branch. -/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The global radiation pressure branch

The signed radiation momentum and energy determine the admissible rest-energy
variable and velocity throughout the timelike region.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch

/-- The candidate rest-energy variable and signed velocity from energy and momentum. -/
@[expose] public noncomputable def positiveRestBranch (energy momentum : ℝ) : ℝ × ℝ :=
  let y := (energy + Real.sqrt (energy ^ 2 - 3 * momentum ^ 2 / 4)) / 2
  (y, 3 * momentum / (4 * y))

/-- The radiation constitutive equations with a timelike velocity. -/
@[expose] public def RadiationPair (energy momentum : ℝ) (z : ℝ × ℝ) : Prop :=
  0 < z.1 ∧ |z.2| < 1 ∧ energy = z.1 * (1 + z.2 ^ 2 / 3) ∧
    momentum = 4 * z.1 * z.2 / 3

private theorem energy_bound {energy momentum y u : ℝ}
    (h : RadiationPair energy momentum (y,u)) : |momentum| < energy := by
  rcases h with ⟨hy, hu, he, hp⟩
  obtain ⟨hl, hh⟩ := abs_lt.mp hu
  have ha : 0 < (1 - u) * (3 - u) :=
    mul_pos (by linarith) (by linarith)
  have hb : 0 < (1 + u) * (3 + u) :=
    mul_pos (by linarith) (by linarith)
  apply abs_lt.mpr
  constructor
  · have hplus : energy + momentum = y * ((1 + u) * (3 + u)) / 3 := by
      rw [he, hp]
      ring
    have : 0 < energy + momentum := hplus ▸ div_pos (mul_pos hy hb) (by norm_num)
    linarith
  · have hminus : energy - momentum = y * ((1 - u) * (3 - u)) / 3 := by
      rw [he, hp]
      ring
    have : 0 < energy - momentum := hminus ▸ div_pos (mul_pos hy ha) (by norm_num)
    linarith

private theorem branch_admissible {energy momentum : ℝ}
    (h : |momentum| < energy) : RadiationPair energy momentum (positiveRestBranch energy momentum) := by
  let d := energy ^ 2 - 3 * momentum ^ 2 / 4
  let r := Real.sqrt d
  let y := (energy + r) / 2
  let u := 3 * momentum / (4 * y)
  obtain ⟨hl, hh⟩ := abs_lt.mp h
  have he : 0 < energy := lt_of_le_of_lt (abs_nonneg _) h
  have hs : momentum ^ 2 < energy ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < energy + momentum by linarith)]
  have hd' : energy ^ 2 / 4 < d := by
    dsimp [d]
    linarith
  have hd : 0 < d := lt_of_le_of_lt (by positivity) hd'
  have hr : r ^ 2 = d := Real.sq_sqrt hd.le
  have hrpos : 0 ≤ r := Real.sqrt_nonneg _
  have hrlarge : energy / 2 < r := by
    by_contra! hle
    nlinarith [mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ energy / 2 + r by positivity)]
  have hylarge : 3 * energy / 4 < y := by
    dsimp [y]
    linarith
  have hy : 0 < y := by linarith
  have hden : 0 < 4 * y := by positivity
  have hu : |u| < 1 := by
    apply abs_lt.mpr
    constructor
    · dsimp [u]
      rw [lt_div_iff₀ hden]
      linarith
    · dsimp [u]
      rw [div_lt_iff₀ hden]
      linarith
  have hquad : y ^ 2 - energy * y + 3 * momentum ^ 2 / 16 = 0 := by
    dsimp [y, d] at *
    nlinarith [hr]
  have hie : energy = y * (1 + u ^ 2 / 3) := by
    dsimp only [u]
    field_simp
    nlinarith [hquad]
  have hip : momentum = 4 * y * u / 3 := by
    dsimp only [u]
    field_simp
  exact ⟨hy, hu, hie, hip⟩

private theorem branch_unique {energy momentum y u : ℝ}
    (h : RadiationPair energy momentum (y,u)) : (y,u) = positiveRestBranch energy momentum := by
  rcases h with ⟨hy, hu, he, hp⟩
  obtain ⟨hl, hh⟩ := abs_lt.mp hu
  have hu2 : u ^ 2 < 1 := by
    nlinarith [mul_pos (show 0 < 1 - u by linarith) (show 0 < 1 + u by linarith)]
  have hroot : 0 < 2 * y - energy := by
    rw [he]
    nlinarith [mul_pos hy (show 0 < 3 - u ^ 2 by linarith)]
  have hs : (2 * y - energy) ^ 2 = energy ^ 2 - 3 * momentum ^ 2 / 4 := by
    rw [he, hp]
    ring
  have hsqrt : Real.sqrt (energy ^ 2 - 3 * momentum ^ 2 / 4) = 2 * y - energy := by
    rw [← hs, Real.sqrt_sq_eq_abs, abs_of_pos hroot]
  have hy' : (energy + Real.sqrt (energy ^ 2 - 3 * momentum ^ 2 / 4)) / 2 = y := by
    rw [hsqrt]
    ring
  unfold positiveRestBranch
  dsimp only
  rw [hy']
  congr 1
  rw [hp]
  field_simp

/-- The full admissible radiation branch and its unique explicit inverse. -/
public theorem radiation_pressure_branch :
    let readout := positiveRestBranch
    ∀ energy momentum : ℝ, {z | RadiationPair energy momentum z} =
      if |momentum| < energy then {readout energy momentum} else ∅ := by
  classical
  intro readout energy momentum
  change {z | RadiationPair energy momentum z} =
      if |momentum| < energy then {positiveRestBranch energy momentum} else ∅
  by_cases h : |momentum| < energy
  · rw [ite_eq_left h]
    ext z
    change RadiationPair energy momentum z ↔ z = positiveRestBranch energy momentum
    constructor
    · rcases z with ⟨y,u⟩
      exact branch_unique
    · rintro rfl
      exact branch_admissible h
  · rw [ite_eq_right h]
    ext z
    change RadiationPair energy momentum z ↔ False
    constructor
    · rcases z with ⟨y,u⟩
      exact fun hz => h (energy_bound hz)
    · exact False.elim

end D5.S3.Quantum.Analysis.NullConeGravity.RadiationPressureBranch
