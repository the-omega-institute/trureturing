/- GID: D5/S3/Quantum/Analysis/NullConeGravity/MarkedAcousticCurvature
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/MarkedAcousticCurvature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The marked acoustic chart preserves the canonical form and transports the oscillator to curvature coordinates. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The marked acoustic chart to comoving curvature

The independent parameter is the sound frequency squared. The expansion
satisfies the conformal Friedmann derivative law at the test time. The chart includes
the time-dependent momentum terms needed for exact oscillator transport.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature

private def expansionCoeff (nu : ℝ) : ℝ := (2 * nu - 1) * (nu + 1)

private def normalization (nu sound expansion : ℝ) : ℝ :=
  sound + expansionCoeff nu * expansion ^ 2

private noncomputable def fraction (nu sound expansion : ℝ) : ℝ :=
  sound / normalization nu sound expansion

private noncomputable def scale (nu sound expansion : ℝ) : ℝ :=
  (Real.sqrt (normalization nu sound expansion))⁻¹

private noncomputable def inputShear (nu sound expansion : ℝ) : ℝ :=
  nu * (1 + fraction nu sound expansion) * expansion

private def outputShear (nu expansion : ℝ) : ℝ := 2 * nu * expansion

private noncomputable def momentumEntry (nu sound expansion : ℝ) : ℝ :=
  -sound + expansion ^ 2 * (1 - nu + 2 * nu ^ 2 * fraction nu sound expansion)

/-- The squared frequency in the canonical marked acoustic chart. -/
@[expose] public noncomputable def markedFrequency (nu sound expansion : ℝ) : ℝ :=
  let y := sound / (sound + (2 * nu - 1) * (nu + 1) * expansion ^ 2)
  sound - expansion ^ 2 * (1 - nu + nu ^ 2 * y + 3 * nu ^ 2 * y ^ 2)

/-- The squared frequency in the comoving-curvature chart. -/
@[expose] public def curvatureFrequency (nu sound expansion : ℝ) : ℝ :=
  sound - (1 - nu) * expansion ^ 2

/-- The explicit canonical change of the two real oscillator coordinates. -/
@[expose] public noncomputable def curvatureChart
    (nu sound expansion v p : ℝ) : ℝ × ℝ :=
  let m := sound + (2 * nu - 1) * (nu + 1) * expansion ^ 2
  let y := sound / m
  let s := (Real.sqrt m)⁻¹
  let g := nu * (1 + y) * expansion
  let k := -sound + expansion ^ 2 * (1 - nu + 2 * nu ^ 2 * y)
  (-s * (g * v + p), -s * (k * v + (2 * nu * expansion) * p))

private theorem coefficients_at
    (nu sound : ℝ) (hν : 1 / 2 < nu) (hsound : 0 < sound)
    (expansion : ℝ → ℝ) (t : ℝ)
    (hexp : HasDerivAt expansion (-nu * expansion t ^ 2) t) :
    let e := expansion t
    let y := fraction nu sound e
    let a := nu * e * (1 - y)
    let s := scale nu sound e
    normalization nu sound e * s ^ 2 = 1 ∧
    expansionCoeff nu * e ^ 2 * y = sound * (1 - y) ∧
    HasDerivAt (fun x => fraction nu sound (expansion x)) (2 * a * y) t ∧
    HasDerivAt (fun x => scale nu sound (expansion x)) (s * a) t := by
  dsimp only
  let e := expansion t
  let m := normalization nu sound e
  let y := fraction nu sound e
  let a := nu * e * (1 - y)
  let s := scale nu sound e
  have hB : 0 < expansionCoeff nu :=
    mul_pos (by linarith) (by linarith)
  have hm : 0 < m := by
    dsimp [m, normalization]
    exact add_pos_of_pos_of_nonneg hsound (mul_nonneg hB.le (sq_nonneg _))
  have hr : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hr2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have hm' : HasDerivAt (fun x => normalization nu sound (expansion x))
      (-2 * nu * e * (m - sound)) t := by
    convert HasDerivAt.const_add sound (HasDerivAt.const_mul (expansionCoeff nu)
      (HasDerivAt.pow hexp 2)) using 1 <;>
      first | rfl | (dsimp [m, normalization, e]; ring)
  have hyrel : m * (1 - y) = m - sound := by
    change m * (1 - sound / m) = m - sound
    field_simp [hm.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · change m * (Real.sqrt m)⁻¹ ^ 2 = 1
    calc
      _ = (Real.sqrt m) ^ 2 * (Real.sqrt m)⁻¹ ^ 2 := by rw [hr2]
      _ = 1 := by field_simp
  · change expansionCoeff nu * e ^ 2 * y = sound * (1 - y)
    change expansionCoeff nu * e ^ 2 * (sound / m) = sound * (1 - sound / m)
    field_simp [hm.ne']
    dsimp [m, normalization]
    ring
  · convert (hasDerivAt_const t sound).div hm' hm.ne' using 1 <;> try rfl
    change 2 * (nu * e * (1 - y)) * y =
      (0 * m - sound * (-2 * nu * e * (m - sound))) / m ^ 2
    rw [← hyrel]
    change 2 * (nu * e * (1 - y)) * (sound / m) =
      (0 * m - sound * (-2 * nu * e * (m * (1 - y)))) / m ^ 2
    field_simp [hm.ne']
    ring
  · convert (hm'.sqrt hm.ne').inv hr.ne' using 1 <;> try rfl
    change (Real.sqrt m)⁻¹ * (nu * e * (1 - y)) =
      -(-2 * nu * e * (m - sound) / (2 * Real.sqrt m)) /
        (Real.sqrt m) ^ 2
    rw [← hyrel]
    field_simp [hr.ne']
    rw [hr2]
    ring

/-- The marked oscillator is carried to the curvature oscillator by an explicit
form-preserving chart. Both derivative statements refer to the time-dependent
chart applied to the actual source pair. -/
public theorem marked_acoustic_curvature :
    let observable := curvatureChart
    ∀ nu sound : ℝ, 1 / 2 < nu → 0 < sound →
      ∀ (expansion v p : ℝ → ℝ) (t : ℝ),
        HasDerivAt expansion (-nu * expansion t ^ 2) t →
        HasDerivAt v (p t) t →
        HasDerivAt p (-(markedFrequency nu sound (expansion t)) * v t) t →
        let chart := observable nu sound (expansion t)
        let x := fun time => (observable nu sound (expansion time) (v time) (p time)).1
        let q := fun time => (observable nu sound (expansion time) (v time) (p time)).2
        (∀ v₀ p₀ v₁ p₁ : ℝ, (chart v₀ p₀).1 * (chart v₁ p₁).2 -
          (chart v₁ p₁).1 * (chart v₀ p₀).2 = v₀ * p₁ - v₁ * p₀) ∧
        HasDerivAt x (q t) t ∧
        HasDerivAt q (-(curvatureFrequency nu sound (expansion t)) * x t) t := by
  intro observable nu sound hν hsound expansion v p t hexp hv hp
  dsimp only
  obtain ⟨hunit, hrel, hy', hs'⟩ := coefficients_at nu sound hν hsound expansion t hexp
  let e := expansion t
  let y := fraction nu sound e
  let a := nu * e * (1 - y)
  let s := scale nu sound e
  let g := inputShear nu sound e
  let d := outputShear nu e
  let k := momentumEntry nu sound e
  let wa := markedFrequency nu sound e
  let wc := curvatureFrequency nu sound e
  let dg := nu ^ 2 * e ^ 2 * (-1 + y - 2 * y ^ 2)
  let dd := -2 * nu ^ 2 * e ^ 2
  let dk := -2 * nu * e ^ 3 * (1 - nu + 2 * nu ^ 2 * y) +
    e ^ 2 * (2 * nu ^ 2 * (2 * a * y))
  have hg' : HasDerivAt (fun x => inputShear nu sound (expansion x)) dg t := by
    convert HasDerivAt.mul (HasDerivAt.const_mul nu (HasDerivAt.const_add 1 hy'))
      hexp using 1 <;> try rfl
    dsimp [dg, a, e, y]
    ring
  have hd' : HasDerivAt (fun x => outputShear nu (expansion x)) dd t := by
    convert HasDerivAt.const_mul (2 * nu) hexp using 1 <;> try rfl
    dsimp [dd, e]
    ring
  have hk' : HasDerivAt (fun x => momentumEntry nu sound (expansion x)) dk t := by
    convert HasDerivAt.const_add (-sound) (HasDerivAt.mul (HasDerivAt.pow hexp 2)
      (HasDerivAt.const_add (1 - nu) (HasDerivAt.const_mul (2 * nu ^ 2) hy'))) using 1 <;> try rfl
    dsimp [dk, a, e, y]
    ring
  have hdet : g * d - k = normalization nu sound e := by
    dsimp [g, d, k, inputShear, outputShear, momentumEntry, normalization, expansionCoeff]
    ring
  have hfirst : a * g + dg - wa = k := by
    change a * g + dg - (sound - e ^ 2 * (1 - nu + nu ^ 2 * y + 3 * nu ^ 2 * y ^ 2)) = k
    dsimp [a, g, dg, k, y, inputShear, momentumEntry]
    ring
  have hsum : a + g = d := by
    dsimp [a, g, d, y, inputShear, outputShear]
    ring
  have hsecond : a * d + dd + k = -wc := by
    dsimp [a, d, dd, k, wc, y, outputShear, momentumEntry, curvatureFrequency]
    ring
  have hwa : wa = sound - e ^ 2 * (1 - nu + nu ^ 2 * y + 3 * nu ^ 2 * y ^ 2) := rfl
  have hthird : a * k + dk - d * wa = -wc * g := by
    calc
      a * k + dk - d * wa = -wc * g +
          2 * nu * e * (expansionCoeff nu * e ^ 2 * y - sound * (1 - y)) := by
        rw [hwa]
        dsimp [a, k, dk, d, wc, g, y, momentumEntry, outputShear,
          curvatureFrequency, inputShear, expansionCoeff]
        ring
      _ = -wc * g := by
        change expansionCoeff nu * e ^ 2 * y = sound * (1 - y) at hrel
        rw [hrel, sub_self, mul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro v₀ p₀ v₁ p₁
    change (-s * (g * v₀ + p₀)) * (-s * (k * v₁ + d * p₁)) -
      (-s * (g * v₁ + p₁)) * (-s * (k * v₀ + d * p₀)) = v₀ * p₁ - v₁ * p₀
    calc
      _ = (g * d - k) * s ^ 2 * (v₀ * p₁ - v₁ * p₀) := by ring
      _ = v₀ * p₁ - v₁ * p₀ := by rw [hdet, hunit, one_mul]
  · convert HasDerivAt.mul (HasDerivAt.neg hs')
      (HasDerivAt.add (HasDerivAt.mul hg' hv) hp) using 1 <;> try rfl
    change -s * (k * v t + d * p t) =
      -(s * a) * (g * v t + p t) + -s * (dg * v t + g * p t + -(wa) * v t)
    linear_combination (s * v t) * hfirst + (s * p t) * hsum
  · convert HasDerivAt.mul (HasDerivAt.neg hs')
      (HasDerivAt.add (HasDerivAt.mul hk' hv) (HasDerivAt.mul hd' hp)) using 1 <;> try rfl
    change -wc * (-s * (g * v t + p t)) =
      -(s * a) * (k * v t + d * p t) +
        -s * (dk * v t + k * p t + (dd * p t + d * (-(wa) * v t)))
    linear_combination (s * v t) * hthird + (s * p t) * hsecond

#print axioms marked_acoustic_curvature

end D5.S3.Quantum.Analysis.NullConeGravity.MarkedAcousticCurvature
