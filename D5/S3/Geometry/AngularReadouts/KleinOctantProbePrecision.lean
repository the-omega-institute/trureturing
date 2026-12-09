/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantProbePrecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantProbePrecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sampling the reference arcs at a common positive fraction of their length recovers a legal five-port word below a sharp circular error bound. At the boundary two distinct words admit the same observations on every core edge. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantProbePositions

namespace D5.S3.Geometry.AngularReadouts.KleinOctantProbePrecision
open KleinOctantProbePositions KleinOctantSubarcTransport KleinOctantFivePorts KleinOctantAffineControls KleinOctantBareLinks
set_option autoImplicit false

noncomputable def phase (τ : ℝ) (k : Q) : ℝ := (liftTurns k : ℝ) * τ / 4

theorem phase_segment (τ : ℝ) (k : Q) : (phase τ k : UnitAddCircle)=KleinOctantSubarcTransport.segment k 0 τ := by
  simp [phase, KleinOctantSubarcTransport.segment]

/-- Circular error in turns. The integer permits either observation to cross the origin. -/
def Near (τ ε y : ℝ) (k : Q) : Prop := ∃ z : ℤ, |y-phase τ k-z| ≤ ε

theorem periodic (τ ε y : ℝ) (k : Q) (a : ℤ) : Near τ ε (y+a) k ↔ Near τ ε y k := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z-a,?_⟩
    convert h using 2
    push_cast
    ring
  · rintro ⟨z,h⟩
    refine ⟨z+a,?_⟩
    convert h using 2
    push_cast
    ring

theorem separation {τ : ℝ} (pos : 0<τ) (unit : τ≤1) {k l : Q} (different : k≠l) (z : ℤ) :
    τ/4 ≤ |phase τ k-phase τ l-z| := by
  have range : ∀ j : Q, -1 ≤ liftTurns j ∧ liftTurns j ≤ 2 := by decide +kernel
  let d := liftTurns k - liftTurns l
  have unequal : liftTurns k ≠ liftTurns l := fun h => different (by
    simpa only [reduction] using congrArg (fun i : ℤ => (i : Q)) h)
  have bound : -3 ≤ d ∧ d ≤ 3 ∧ d ≠ 0 := by
    dsimp [d]
    obtain ⟨_,_⟩ := range k
    obtain ⟨_,_⟩ := range l
    omega
  rw [show phase τ k-phase τ l-z=(d:ℝ)*τ/4-z by simp [phase,d]; ring]
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · have hz' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have lo : (-3:ℝ)*τ ≤ (d:ℝ)*τ := mul_le_mul_of_nonneg_right (by exact_mod_cast bound.1) pos.le
    exact le_trans (by linarith) (le_abs_self _)
  · simp only [Int.cast_zero, sub_zero]
    rcases lt_or_gt_of_ne bound.2.2 with neg | plus
    · have hi : (d:ℝ)*τ ≤ (-1:ℝ)*τ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show d ≤ -1 by omega)) pos.le
      exact le_trans (by linarith) (neg_le_abs _)
    · have lo : (1:ℝ)*τ ≤ (d:ℝ)*τ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ d by omega)) pos.le
      exact le_trans (by linarith) (le_abs_self _)
  · have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have hi : (d:ℝ)*τ ≤ (3:ℝ)*τ := mul_le_mul_of_nonneg_right (by exact_mod_cast bound.2.1) pos.le
    exact le_trans (by linarith) (neg_le_abs _)

theorem near_unique {τ ε y : ℝ} (pos : 0<τ) (unit : τ≤1) (precise : ε<τ/8) {k l : Q}
    (left : Near τ ε y k) (right : Near τ ε y l) : k=l := by
  by_contra h
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  obtain ⟨_,_⟩ := abs_le.mp ha
  obtain ⟨_,_⟩ := abs_le.mp hb
  have sep := separation pos unit h (b-a)
  push_cast at sep
  exact (not_lt_of_ge sep) (abs_lt.mpr ⟨by linarith, by linarith⟩)

theorem recover {τ ε : ℝ} (pos : 0<τ) (unit : τ≤1) (precise : ε<τ/8)
    {n : Bool} {a b : Tag} {y : Fin 4 → ℝ}
    (left : ∀ i, Near τ ε (y i) (label n a (probe i)))
    (right : ∀ i, Near τ ε (y i) (label n b (probe i))) : a=b :=
  fixed.mp (fun i => near_unique pos unit precise (left i) (right i))

theorem boundary (n : Bool) {τ : ℝ} (pos : 0≤τ) : ∃ y : Edge → ℝ, ∀ e,
    Near τ (τ/8) (y e) (label n 0 e) ∧ Near τ (τ/8) (y e) (label n 3 e) := by
  refine ⟨fun e => (phase τ (label n 0 e)+phase τ (label n 3 e))/2,fun e => ?_⟩
  have adjacent : ∀ m : Bool, ∀ f : Edge,
      |liftTurns (label m 0 f)-liftTurns (label m 3 f)| ≤ 1 := by decide +kernel
  obtain ⟨lo,hi⟩ := abs_le.mp (adjacent n e)
  have dlo : (-1:ℝ)*τ ≤ ((liftTurns (label n 0 e):ℝ)-liftTurns (label n 3 e))*τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast lo) pos
  have dhi : ((liftTurns (label n 0 e):ℝ)-liftTurns (label n 3 e))*τ ≤ 1*τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) pos
  constructor <;> refine ⟨0,abs_le.mpr ⟨?_,?_⟩⟩ <;> simp only [phase,Int.cast_zero,sub_zero] <;> linarith

end D5.S3.Geometry.AngularReadouts.KleinOctantProbePrecision
