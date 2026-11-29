/- GID: D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CosetActions/CentralCharacterWeights
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.GroupTheory.QuotientGroup.Defs]
   utility: none
   digest: Central quotient corrections intertwine left multipliers with right edge weights. -/

module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
import OmegaBuild.Commands

/-! A section of a central quotient gives a multiplier for each left
translation and a weight for each right translation. The correction factors
are compared inside the central subgroup before applying a character. -/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

namespace D5.S3.FiniteGroups.CosetActions.CentralCharacterWeights

variable {H A : Type*} [Group H] [Monoid A] {C : Subgroup H} [C.Normal]

local notation "π[" N "]" => QuotientGroup.mk' N

/-- The subgroup factor taking the lift `a` to the lift `g` by right multiplication. -/
def liftCorrection (a g : H) (h : π[C] g = π[C] a) : C :=
  ⟨a⁻¹ * g, (QuotientGroup.eq_one_iff _).mp (by
    change π[C] (a⁻¹ * g) = 1
    rw [map_mul, map_inv, h, inv_mul_cancel])⟩

private theorem lift_mul_correction (a g : H) (h : π[C] g = π[C] a) :
    a * (liftCorrection a g h : H) = g := by
  change a * (a⁻¹ * g) = g
  exact mul_inv_cancel_left a g

variable {s : H ⧸ C → H} (hs : Function.RightInverse s π[C]) (χ : C →* A)

/-- The subgroup correction for left multiplication by `g` at `x`. -/
def leftCorrection (g : H) (x : H ⧸ C) : C :=
  liftCorrection (s (π[C] g * x)) (g * s x) (by rw [map_mul, hs, hs])

/-- The subgroup correction for right multiplication by the lift of `t` at `x`. -/
def rightCorrection (x t : H ⧸ C) : C :=
  liftCorrection (s (x * t)) (s x * s t) (by rw [map_mul, hs, hs, hs])

/-- The character of the correction to the lift of `π[C] g * x` after left multiplication by `g`. -/
def lambda (g : H) (x : H ⧸ C) : A := χ (leftCorrection hs g x)

/-- The character of the correction to the lift of `x * t` after right multiplication by `s t`. -/
def weight (t x : H ⧸ C) : A := χ (rightCorrection hs x t)

private theorem section_mul_leftCorrection (g : H) (x : H ⧸ C) :
    s (π[C] g * x) * (leftCorrection hs g x : H) = g * s x :=
  lift_mul_correction _ _ _

private theorem section_mul_rightCorrection (x t : H ⧸ C) :
    s (x * t) * (rightCorrection hs x t : H) = s x * s t :=
  lift_mul_correction _ _ _

/-- The left multipliers compose in the order of the left translations. -/
theorem lambda_mul (g h : H) (x : H ⧸ C) :
    lambda hs χ (g * h) x = lambda hs χ g (π[C] h * x) * lambda hs χ h x := by
  simp only [lambda, ← map_mul]
  apply congrArg χ
  apply Subtype.ext
  change (leftCorrection hs (g * h) x : H) =
    (leftCorrection hs g (π[C] h * x) : H) * (leftCorrection hs h x : H)
  apply mul_left_cancel (a := s (π[C] (g * h) * x))
  rw [section_mul_leftCorrection, map_mul, mul_assoc (π[C] g), ← mul_assoc,
    section_mul_leftCorrection]
  calc
    (g * h) * s x = g * (h * s x) := mul_assoc _ _ _
    _ = g * (s (π[C] h * x) * (leftCorrection hs h x : H)) :=
      congrArg (g * ·) (section_mul_leftCorrection hs h x).symm
    _ = g * s (π[C] h * x) * (leftCorrection hs h x : H) := (mul_assoc _ _ _).symm

variable (hC : C ≤ Subgroup.center H)
include hC

omit [C.Normal] in
private theorem commute_correction (a : H) (c : C) : a * (c : H) = (c : H) * a :=
  Subgroup.mem_center_iff.mp (hC c.property) a

/-- Left multiplication preserves the weighted right-translation edge equation. -/
theorem weight_mul_lambda (g : H) (x t : H ⧸ C) :
    weight hs χ t x * lambda hs χ g (x * t) =
      lambda hs χ g x * weight hs χ t (π[C] g * x) := by
  simp only [weight, lambda, ← map_mul]
  apply congrArg χ
  apply Subtype.ext
  let r := rightCorrection hs x t
  let l := leftCorrection hs g (x * t)
  let l' := leftCorrection hs g x
  let r' := rightCorrection hs (π[C] g * x) t
  let y := s (π[C] g * (x * t))
  have hy : y = s (π[C] g * x * t) := congrArg s (mul_assoc _ _ _).symm
  change (r : H) * (l : H) = (l' : H) * (r' : H)
  apply mul_left_cancel (a := y)
  calc
    y * ((r : H) * (l : H)) = y * ((l : H) * (r : H)) := by
      rw [commute_correction hC (l : H) r]
    _ = g * (s (x * t) * (r : H)) := by
      rw [← mul_assoc, show y * (l : H) = g * s (x * t) from section_mul_leftCorrection hs g _,
        mul_assoc]
    _ = (g * s x) * s t := by
      rw [show s (x * t) * (r : H) = s x * s t from section_mul_rightCorrection hs x t, mul_assoc]
    _ = (s (π[C] g * x) * (l' : H)) * s t := by
      rw [show s (π[C] g * x) * (l' : H) = g * s x from section_mul_leftCorrection hs g x]
    _ = (s (π[C] g * x) * s t) * (l' : H) := by
      rw [mul_assoc, ← commute_correction hC (s t) l', ← mul_assoc]
    _ = y * ((l' : H) * (r' : H)) := by
      rw [hy, commute_correction hC (l' : H) r', ← mul_assoc,
        show s (π[C] g * x * t) * (r' : H) = s (π[C] g * x) * s t from
          section_mul_rightCorrection hs (π[C] g * x) t]

/-- A central subgroup element acts by its character at every quotient element. -/
theorem lambda_central (c : C) (x : H ⧸ C) : lambda hs χ (c : H) x = χ c := by
  apply congrArg χ
  apply Subtype.ext
  have hc : π[C] (c : H) = 1 := (QuotientGroup.eq_one_iff _).mpr c.property
  apply mul_left_cancel (a := s (π[C] (c : H) * x))
  rw [show s (π[C] (c : H) * x) * (leftCorrection hs (c : H) x : H) =
    (c : H) * s x from section_mul_leftCorrection hs _ x, hc, one_mul, commute_correction hC]

/-- Relative to any fixed lift, the multiplier differs by one scalar independent of `x`. -/
theorem lambda_eq_lift_mul {a g : H} (h : π[C] g = π[C] a) (x : H ⧸ C) :
    lambda hs χ g x = lambda hs χ a x * χ (liftCorrection a g h) := by
  let c := liftCorrection a g h
  have hc : π[C] (c : H) = 1 := (QuotientGroup.eq_one_iff _).mpr c.property
  calc
    lambda hs χ g x = lambda hs χ (a * (c : H)) x := by rw [lift_mul_correction]
    _ = lambda hs χ a x * χ c := by rw [lambda_mul, hc, one_mul, lambda_central hs χ hC]

/-- For a normalized section, the scalar relative to its chosen lift is the multiplier at `1`. -/
theorem lambda_eq_section_weight (h1 : s 1 = 1) (g : H) (x : H ⧸ C) :
    lambda hs χ g x = weight hs χ x (π[C] g) * lambda hs χ g 1 := by
  rw [lambda_eq_lift_mul hs χ hC (hs (π[C] g)).symm x]
  congr 1
  · apply congrArg χ
    apply Subtype.ext
    change (s (π[C] (s (π[C] g)) * x))⁻¹ * (s (π[C] g) * s x) =
      (s (π[C] g * x))⁻¹ * (s (π[C] g) * s x)
    rw [hs]
  · apply congrArg χ
    apply Subtype.ext
    change (s (π[C] g))⁻¹ * g = (s (π[C] g * 1))⁻¹ * (g * s 1)
    rw [mul_one, h1, mul_one]

end D5.S3.FiniteGroups.CosetActions.CentralCharacterWeights
