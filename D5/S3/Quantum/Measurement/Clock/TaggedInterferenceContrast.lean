import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An external binary flag and a clock involution that swaps two interference rays.
The two residual components belong to its positive and negative eigenspaces.
The real inner product includes the realification of complex purifying amplitudes. -/
noncomputable section
open scoped RealInnerProductSpace
namespace D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast

structure Branch (E F : Type*) where
  u : E
  v : E
  pos : F
  neg : F

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F]

def weight (s : Branch E F) : ℝ := ‖s.u‖^2 + ‖s.v‖^2 + ‖s.pos‖^2 + ‖s.neg‖^2

def readout (s : Branch E F) : ℝ := 2 * inner ℝ s.u s.v + ‖s.pos‖^2 - ‖s.neg‖^2

def probU (a b : Branch E F) : ℝ := ‖a.u‖^2 + ‖b.u‖^2

def probV (a b : Branch E F) : ℝ := ‖a.v‖^2 + ‖b.v‖^2

omit [InnerProductSpace ℝ E] [NormedAddCommGroup F] in
private theorem overlap_bound (a b : Branch E F) :
    ‖a.u‖ * ‖a.v‖ + ‖b.u‖ * ‖b.v‖ ≤ Real.sqrt (probU a b) * Real.sqrt (probV a b) := by
  have hu : 0 ≤ probU a b := by unfold probU; positivity
  have hv : 0 ≤ probV a b := by unfold probV; positivity
  have hsq : (‖a.u‖ * ‖a.v‖ + ‖b.u‖ * ‖b.v‖)^2 ≤
      (Real.sqrt (probU a b) * Real.sqrt (probV a b))^2 := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
    unfold probU probV
    nlinarith [sq_nonneg (‖a.u‖ * ‖b.v‖ - ‖b.u‖ * ‖a.v‖)]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem bound (a b : Branch E F) (h : weight a + weight b = 1) :
    |readout a - readout b| ≤ 1 - (Real.sqrt (probU a b) - Real.sqrt (probV a b))^2 := by
  have hu : 0 ≤ probU a b := by unfold probU; positivity
  have hv : 0 ≤ probV a b := by unfold probV; positivity
  have hm := overlap_bound a b
  have ha := abs_le.mp (abs_real_inner_le_norm a.u a.v)
  have hb := abs_le.mp (abs_real_inner_le_norm b.u b.v)
  have he : 1 - (Real.sqrt (probU a b) - Real.sqrt (probV a b))^2 =
      1 - probU a b - probV a b + 2 * (Real.sqrt (probU a b) * Real.sqrt (probV a b)) := by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]; ring
  rw [he, abs_le]
  unfold weight at h
  unfold readout probU probV
  unfold probU probV at hm
  constructor <;> nlinarith [sq_nonneg ‖a.pos‖, sq_nonneg ‖a.neg‖,
    sq_nonneg ‖b.pos‖, sq_nonneg ‖b.neg‖, ha.1, ha.2, hb.1, hb.2]

private theorem attain (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : p + q ≤ 1) :
    ∃ a b : Branch ℝ ℝ, weight a = 1/2 ∧ weight b = 1/2 ∧ readout a + readout b = 0 ∧
      probU a b = p ∧ probV a b = q ∧ readout a - readout b = 1 - (Real.sqrt p - Real.sqrt q)^2 := by
  let x := Real.sqrt p / Real.sqrt 2
  let y := Real.sqrt q / Real.sqrt 2
  let z := Real.sqrt (1-p-q) / Real.sqrt 2
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hx : x^2 = p/2 := by simp [x, div_pow, hs, Real.sq_sqrt hp]
  have hy : y^2 = q/2 := by simp [y, div_pow, hs, Real.sq_sqrt hq]
  have hz : z^2 = (1-p-q)/2 := by simp [z, div_pow, hs, Real.sq_sqrt (show 0 ≤ 1-p-q by linarith)]
  have hxy : x*y = Real.sqrt p * Real.sqrt q/2 := by
    dsimp [x,y]
    rw [div_mul_div_comm, ← sq, hs]
  refine ⟨⟨x,y,z,0⟩, ⟨x,-y,0,z⟩, ?_⟩
  simp only [weight, readout, probU, probV, Real.norm_eq_abs, sq_abs, neg_sq,
    abs_zero, zero_pow (by decide : 2 ≠ 0), Real.inner_apply]
  refine ⟨by linarith, by linarith, by ring, by linarith, by linarith, ?_⟩
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- Sharp two-probability certificate for an external flag. The upper estimate allows arbitrary
flag weights. Every admissible pair is attained with balanced flag and balanced clock readout. -/
theorem sharp :
    (∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
      (a b : Branch E F), weight a + weight b = 1 →
        |readout a - readout b| ≤ 1 - (Real.sqrt (probU a b) - Real.sqrt (probV a b))^2) ∧
    (∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q ≤ 1 →
      ∃ a b : Branch ℝ ℝ, weight a = 1/2 ∧ weight b = 1/2 ∧ readout a + readout b = 0 ∧
        probU a b = p ∧ probV a b = q ∧ readout a - readout b = 1 - (Real.sqrt p - Real.sqrt q)^2) := by
  exact ⟨fun _ _ h => bound _ _ h, attain⟩

end D5.S3.Quantum.Measurement.Clock.TaggedInterferenceContrast
