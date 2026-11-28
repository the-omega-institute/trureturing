import OmegaMath.Geometry.FiniteGroupContrastBoundary
import Mathlib.Data.ZMod.Basic

/-!
Omega original.

The rational circulant kernel on the cyclic group of order six and the
identity matrix on the group of order two realize the signed boundary.
-/

namespace Omega.Geometry.FiniteGroupContrast

open Matrix

/-- The rational values of `(1 + cos (2πj/6)) / 2` on the six residues. -/
private def c6Value (j : ZMod 6) : ℚ := ![1, 3 / 4, 1 / 4, 0, 1 / 4, 3 / 4] j

private def c6Cos (j : ZMod 6) : ℚ := ![1, 1 / 2, -1 / 2, -1, -1 / 2, 1 / 2] j

private def c6SinScaled (j : ZMod 6) : ℚ := ![0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2] j

/-- The rational circulant kernel on the additive group of residues modulo six. -/
private def c6Kernel : Matrix (ZMod 6) (ZMod 6) ℝ := fun i j ↦ c6Value (j - i)

private theorem c6_gram_table : ∀ a b : ZMod 6,
    c6Value (b - a) = (1 + c6Cos a * c6Cos b + 3 * (c6SinScaled a * c6SinScaled b)) / 2 := by
  decide +kernel

private theorem c6_psd : c6Kernel.PosSemidef := by
  let J : ZMod 6 → ℝ := fun _ ↦ 1
  let C : ZMod 6 → ℝ := fun j ↦ c6Cos j
  let S : ZMod 6 → ℝ := fun j ↦ c6SinScaled j
  have h_outer (u : ZMod 6 → ℝ) : (vecMulVec u u).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star u
  have hsum := (((h_outer J).add (h_outer C)).add
    ((h_outer S).smul (show (0 : ℝ) ≤ 3 by norm_num))).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  convert hsum using 1
  ext a b
  have hg := congrArg (fun q : ℚ => (q : ℝ)) (c6_gram_table a b)
  push_cast at hg
  simp only [c6Kernel, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul, J, C, S]
  rw [hg]
  ring

private theorem c6_normalized (a : ZMod 6) : c6Kernel a a = 1 := by
  have hz : c6Value 0 = 1 := by decide +kernel
  simp [c6Kernel, hz]

private theorem c6_nonnegative (a b : ZMod 6) : 0 ≤ c6Kernel a b := by
  have h : ∀ j : ZMod 6, 0 ≤ c6Value j := by decide +kernel
  exact Rat.cast_nonneg.mpr (h (b - a))

private theorem c6_separates (a b : ZMod 6) (hab : a ≠ b) : c6Kernel a b < 1 := by
  have h : ∀ j : ZMod 6, j ≠ 0 → c6Value j < 1 := by decide +kernel
  change (c6Value (b - a) : ℝ) < (1 : ℝ)
  exact_mod_cast h (b - a) (sub_ne_zero.mpr hab.symm)

private theorem c6_readings :
    c6Kernel 0 1 = 3 / 4 ∧
    c6Kernel 0 5 - c6Kernel 1 5 = 1 / 2 ∧
    c6Kernel 0 2 - c6Kernel 1 2 = -1 / 2 ∧ c6Kernel 0 3 = 0 := by
  have h : c6Value (1 - 0) = 3 / 4 ∧
      c6Value (5 - 0) - c6Value (5 - 1) = 1 / 2 ∧
      c6Value (2 - 0) - c6Value (2 - 1) = -1 / 2 ∧ c6Value (3 - 0) = 0 := by
    decide +kernel
  unfold c6Kernel
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := congrArg (fun q : ℚ ↦ (q : ℝ)) h.1
    push_cast at hc
    exact hc
  · have hc := congrArg (fun q : ℚ ↦ (q : ℝ)) h.2.1
    push_cast at hc
    exact hc
  · have hc := congrArg (fun q : ℚ ↦ (q : ℝ)) h.2.2.1
    push_cast at hc
    exact hc
  · exact_mod_cast h.2.2.2

/-- Realizability by a finite group with a normalized, nonnegative, bi-invariant
PSD matrix whose entries are rational, which separates points and attains zero. -/
def Realizable (t d : ℚ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (K : Matrix G G ℝ),
    K.PosSemidef ∧ (∀ a, K a a = 1) ∧ (∀ a b, 0 ≤ K a b) ∧
    (∀ c a b, K (c * a) (c * b) = K a b) ∧
    (∀ c a b, K (a * c) (b * c) = K a b) ∧
    (∀ a b, ∃ q : ℚ, K a b = q) ∧
    (∀ a b, a ≠ b → K a b < 1) ∧ (∃ a b, K a b = 0) ∧
    ∃ g h, K 1 g = (t : ℝ) ∧ K 1 h - K g h = (d : ℝ)

private theorem realizable_of_c6 {d : ℚ}
    (probe : ZMod 6) (hd : c6Kernel 0 probe - c6Kernel 1 probe = (d : ℝ)) :
    Realizable (3 / 4) d := by
  refine ⟨Multiplicative (ZMod 6), inferInstance, inferInstance, c6Kernel,
    c6_psd, c6_normalized, c6_nonnegative, ?_, ?_, ?_,
    c6_separates, ⟨1, Multiplicative.ofAdd 3, c6_readings.2.2.2⟩,
    Multiplicative.ofAdd 1, Multiplicative.ofAdd probe, ?_, hd⟩
  · intro c a b
    change c6Kernel (c.toAdd + a.toAdd) (c.toAdd + b.toAdd) = c6Kernel a.toAdd b.toAdd
    simp [c6Kernel, add_comm c.toAdd, add_sub_add_right_eq_sub]
  · intro c a b
    change c6Kernel (a.toAdd + c.toAdd) (b.toAdd + c.toAdd) = c6Kernel a.toAdd b.toAdd
    simp [c6Kernel, add_sub_add_right_eq_sub]
  · exact fun a b ↦ ⟨c6Value (b.toAdd - a.toAdd), rfl⟩
  · change c6Kernel 0 1 = ((3 / 4 : ℚ) : ℝ)
    simpa using c6_readings.1

private theorem realizable_of_delta {t d : ℚ} (g h : Multiplicative (ZMod 2))
    (ht : (1 : Matrix (Multiplicative (ZMod 2)) _ ℝ) 1 g = t)
    (hd : (1 : Matrix (Multiplicative (ZMod 2)) _ ℝ) 1 h -
      (1 : Matrix (Multiplicative (ZMod 2)) _ ℝ) g h = d) :
    Realizable t d := by
  let G := Multiplicative (ZMod 2)
  let u : G := Multiplicative.ofAdd 1
  have hu : (1 : G) ≠ u := by decide +kernel
  refine ⟨G, inferInstance, inferInstance, 1, Matrix.PosSemidef.one, ?_, ?_,
    ?_, ?_, ?_, ?_, ⟨1, u, by simp [hu]⟩, g, h, ht, hd⟩
  · intro a
    simp
  · intro a b
    simp only [Matrix.one_apply]
    split <;> norm_num
  · intro c a b
    simp [Matrix.one_apply]
  · intro c a b
    simp [Matrix.one_apply]
  · intro a b
    by_cases hab : a = b
    · exact ⟨1, by simp [Matrix.one_apply, hab]⟩
    · exact ⟨0, by simp [hab]⟩
  · intro a b hab
    simp [hab]

/-- Each of the five signed boundary pairs admits a separated rational kernel
on a finite group, with an attained zero. -/
theorem realizable_of_boundary_pair {t d : ℚ}
    (h : (t = 0 ∧ (d = -1 ∨ d = 1)) ∨
      (t = 3 / 4 ∧ (d = -1 / 2 ∨ d = 1 / 2)) ∨ (t = 1 ∧ d = 0)) :
    Realizable t d := by
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hu : (1 : Multiplicative (ZMod 2)) ≠ u := by decide +kernel
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact realizable_of_delta u u (by simp [hu]) (by simp [hu])
  · exact realizable_of_delta u 1 (by simp [hu]) (by simp [Ne.symm hu])
  · exact realizable_of_c6 2 (by simpa using c6_readings.2.2.1)
  · exact realizable_of_c6 5 (by simpa using c6_readings.2.1)
  · exact realizable_of_delta 1 u (by simp) (by simp)

end Omega.Geometry.FiniteGroupContrast
