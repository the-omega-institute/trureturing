/- GID: D5/S3/Quantum/Analysis/NullConeGravity/AreaCurrentDeterminant
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/AreaCurrentDeterminant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact negative two-momentum determinant for positive-mass moving-coordinate dispersion. -/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Omega original.

The dispersion √(k²+m²)+k has positive derivative. Its two-point
matrix of derivatives and actual divided differences has a strictly
negative determinant for any distinct momenta and positive mass.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant

/-- Positive square-root energy. -/
noncomputable def energy (m k : ℝ) : ℝ := Real.sqrt (k ^ 2 + m ^ 2)

/-- Moving-coordinate dispersion. -/
noncomputable def dispersion (m k : ℝ) : ℝ := energy m k + k

/-- Diagonal divided difference. -/
noncomputable def velocity (m k : ℝ) : ℝ := 1 + k / energy m k

/-- Actual off-diagonal divided difference. -/
noncomputable def secant (m k l : ℝ) : ℝ := (dispersion m k - dispersion m l) / (k - l)

/-- Two real momenta at fixed positive mass. -/
structure MomentumPair where
  mass : ℝ
  left : ℝ
  right : ℝ

/-- Determinant of the symmetric two-momentum divided-difference matrix. -/
noncomputable def currentDeterminant (d : MomentumPair) : ℝ :=
  velocity d.mass d.left * velocity d.mass d.right - secant d.mass d.left d.right ^ 2

private theorem energy_facts (m k : ℝ) (hm : 0 < m) :
    0 < energy m k ∧ 0 < dispersion m k ∧
      energy m k ^ 2 = k ^ 2 + m ^ 2 ∧
      energy m k = (dispersion m k ^ 2 + m ^ 2) / (2 * dispersion m k) ∧
      HasDerivAt (dispersion m) (velocity m k) k ∧
      velocity m k = 2 * dispersion m k ^ 2 / (dispersion m k ^ 2 + m ^ 2) := by
  let H := energy m k
  let A := dispersion m k
  have hmass2 : 0 < m ^ 2 := by positivity
  have hHs : H ^ 2 = k ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hH : 0 < H := Real.sqrt_pos.2 (by positivity)
  have hHabs : |k| < H := by nlinarith [sq_abs k, abs_nonneg k]
  have hAdef : A = H + k := rfl
  have hA : 0 < A := by rw [hAdef]; linarith [neg_abs_le k]
  have hr : H = (A ^ 2 + m ^ 2) / (2 * A) := by
    apply (eq_div_iff (by positivity : 2 * A ≠ 0)).2
    rw [hAdef]
    nlinarith
  have hv : velocity m k = A / H := by
    unfold velocity
    change 1 + k / H = A / H
    rw [hAdef]
    field_simp
  have hvr : velocity m k = 2 * A ^ 2 / (A ^ 2 + m ^ 2) := by
    rw [hv, hr]
    field_simp
  have hf : HasDerivAt (fun x : ℝ => x ^ 2 + m ^ 2) (2 * k) k := by
    convert ((hasDerivAt_id k).pow 2).add_const (m ^ 2) using 1 <;> simp
  have hg := (hf.sqrt (by positivity : k ^ 2 + m ^ 2 ≠ 0)).add (hasDerivAt_id k)
  have hrate : 2 * k / (2 * Real.sqrt (k ^ 2 + m ^ 2)) + 1 = velocity m k := by
    unfold velocity energy
    field_simp [show Real.sqrt (k ^ 2 + m ^ 2) ≠ 0 from ne_of_gt hH]
    ring
  rw [hrate] at hg
  have hd : HasDerivAt (dispersion m) (velocity m k) k := hg
  exact ⟨hH, hA, hHs, hr, hd, hvr⟩

/-- Positive velocities, the actual secant law, the negative determinant and
an explicit negative direction of the two-momentum current form. -/
theorem area_current_determinant :
    let observe := currentDeterminant
    ∀ d : MomentumPair, 0 < d.mass → d.left ≠ d.right →
      let m := d.mass
      let k := d.left
      let l := d.right
      let A := dispersion m k
      let B := dispersion m l
      let d₁ := velocity m k
      let d₂ := velocity m l
      let c := secant m k l
      HasDerivAt (dispersion m) d₁ k ∧ HasDerivAt (dispersion m) d₂ l ∧
      (0 < d₁ ∧ 0 < d₂) ∧
      c = 1 + (k + l) / (energy m k + energy m l) ∧
      c = 2 * A * B / (A * B + m ^ 2) ∧
      observe d = -(4 * m ^ 2 * A ^ 2 * B ^ 2 * (A - B) ^ 2) /
        ((A ^ 2 + m ^ 2) * (B ^ 2 + m ^ 2) * (A * B + m ^ 2) ^ 2) ∧
      observe d < 0 ∧
      d₁ * d₂ ^ 2 + 2 * c * d₂ * (-c) + d₂ * (-c) ^ 2 < 0 := by
  dsimp only
  intro d hm hkl
  let m := d.mass
  let k := d.left
  let l := d.right
  let H := energy m k
  let K := energy m l
  let A := dispersion m k
  let B := dispersion m l
  let d₁ := velocity m k
  let d₂ := velocity m l
  let c := secant m k l
  let det := currentDeterminant d
  change HasDerivAt (dispersion m) d₁ k ∧ HasDerivAt (dispersion m) d₂ l ∧
    (0 < d₁ ∧ 0 < d₂) ∧
    c = 1 + (k + l) / (H + K) ∧
    c = 2 * A * B / (A * B + m ^ 2) ∧
    det = -(4 * m ^ 2 * A ^ 2 * B ^ 2 * (A - B) ^ 2) /
      ((A ^ 2 + m ^ 2) * (B ^ 2 + m ^ 2) * (A * B + m ^ 2) ^ 2) ∧
    det < 0 ∧ d₁ * d₂ ^ 2 + 2 * c * d₂ * (-c) + d₂ * (-c) ^ 2 < 0
  obtain ⟨hH, hA, hHs, hHr, hd₁, hd₁r⟩ := energy_facts m k hm
  obtain ⟨hK, hB, hKs, hKr, hd₂, hd₂r⟩ := energy_facts m l hm
  change 0 < H at hH
  change 0 < K at hK
  change 0 < A at hA
  change 0 < B at hB
  change H ^ 2 = k ^ 2 + m ^ 2 at hHs
  change K ^ 2 = l ^ 2 + m ^ 2 at hKs
  change H = (A ^ 2 + m ^ 2) / (2 * A) at hHr
  change K = (B ^ 2 + m ^ 2) / (2 * B) at hKr
  change d₁ = 2 * A ^ 2 / (A ^ 2 + m ^ 2) at hd₁r
  change d₂ = 2 * B ^ 2 / (B ^ 2 + m ^ 2) at hd₂r
  have hAdef : A = H + k := rfl
  have hBdef : B = K + l := rfl
  have hm' : 0 < m := hm
  have hk' : k ≠ l := hkl
  have hsum : 0 < H + K := add_pos hH hK
  have hdiff : k - l ≠ 0 := sub_ne_zero.mpr hk'
  have hAneB : A ≠ B := by
    intro he
    have hHK : H = K := by rw [hHr, hKr, he]
    rw [hAdef, hBdef, hHK] at he
    exact hk' (by linarith)
  have hd₁p : 0 < d₁ := by rw [show d₁ = _ from hd₁r]; positivity
  have hd₂p : 0 < d₂ := by rw [show d₂ = _ from hd₂r]; positivity
  have hc0 : c = (A - B) / (k - l) := rfl
  have hc1 : c = 1 + (k + l) / (H + K) := by
    rw [hc0, hAdef, hBdef]
    field_simp [ne_of_gt hsum, hdiff]
    nlinarith [hHs, hKs]
  have hc2 : c = (A + B) / (H + K) := by
    rw [hc1, hAdef, hBdef]
    field_simp [ne_of_gt hsum]
    ring
  have hnAB : A * B + m ^ 2 ≠ 0 := by positivity
  have hnA : A ^ 2 + m ^ 2 ≠ 0 := by positivity
  have hnB : B ^ 2 + m ^ 2 ≠ 0 := by positivity
  have hc3 : c = 2 * A * B / (A * B + m ^ 2) := by
    rw [hc2]
    apply (div_eq_div_iff (ne_of_gt hsum) hnAB).2
    rw [hHr, hKr]
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  have hdet : det = d₁ * d₂ - c ^ 2 := rfl
  have hfactor : det = -(4 * m ^ 2 * A ^ 2 * B ^ 2 * (A - B) ^ 2) /
      ((A ^ 2 + m ^ 2) * (B ^ 2 + m ^ 2) * (A * B + m ^ 2) ^ 2) := by
    rw [hdet, hd₁r, hd₂r, hc3]
    field_simp [hnA, hnB, hnAB]
    ring
  have hs : 0 < (A - B) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hAneB)
  have hneg : det < 0 := by
    rw [hfactor]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine ⟨hd₁, hd₂, ⟨hd₁p, hd₂p⟩, hc1, hc3, hfactor, hneg, ?_⟩
  calc
    _ = d₂ * det := by rw [hdet]; ring
    _ < 0 := mul_neg_of_pos_of_neg hd₂p hneg

end D5.S3.Quantum.Analysis.NullConeGravity.AreaCurrentDeterminant
