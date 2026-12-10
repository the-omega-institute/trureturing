/- GID: D5/S3/Geometry/Rotations/TwoAxisUniformRotation
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/TwoAxisUniformRotation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality]
   utility: none
   digest: Exact alternating schedules and sharp uniform length for two rotation circles. -/

import D5.S3.Geometry.Rotations.TwoAxisPaidRotation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Exact operator products for prescribed alternating schedules and the uniform word length. -/

noncomputable section

open Real Set InnerProductGeometry
open scoped InnerProductSpace

namespace D5.S3.Geometry.Rotations.TwoAxisUniformRotation

open D5.S3.Geometry.TwoAxisFiniteRotation
open D5.S3.Geometry.Rotations.AxisWordLatitude
open D5.S3.Geometry.Rotations.TwoAxisPaidRotation (IsLabeledAxisWord)

/-- Operator products for a chronological list of axis slots. The first slot
acts rightmost, and each slot permits the identity. -/
def Achieves : List Space → Orthogonal → Prop
  | [], R => R = 1
  | a :: rest, R => ∃ U ∈ axisCircle a, ∃ P, Achieves rest P ∧ P * U = R

/-- The schedule with first axis `a` and exactly `n` changes of axis. -/
def alternatingAxes (a b : Space) : ℕ → List Space
  | 0 => [a]
  | n + 1 => a :: alternatingAxes b a n

private theorem alternating_links (a b x : Space) (n : ℕ) :
    links x (alternatingAxes a b n) = angle x a :: List.replicate n (angle a b) := by
  induction n generalizing a b x with
  | zero => rfl
  | succ n ih =>
    rw [alternatingAxes, links, ih b a a, angle_comm b a, List.replicate_succ]

private theorem alternating_last (a b fallback : Space) (n : ℕ) :
    (alternatingAxes a b n).getLastD fallback = if Even n then a else b := by
  induction n generalizing a b fallback with
  | zero => simp [alternatingAxes]
  | succ n ih =>
    rw [alternatingAxes, List.getLastD_cons, ih]
    by_cases h : Even n <;> simp [Nat.even_add_one, h]

private theorem alternating_unit {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (n : ℕ) : ∀ c ∈ alternatingAxes a b n, ‖c‖ = 1 := by
  induction n generalizing a b with
  | zero => simpa [alternatingAxes] using ha
  | succ n ih =>
    simp only [alternatingAxes, List.mem_cons]
    rintro c (rfl | hc)
    · exact ha
    · exact ih hb ha c hc

private theorem foldedBand_replicate {d : ℝ} (hd : 0 ≤ d) (hπ : d ≤ π / 2)
    (n : ℕ) :
    foldedBand (0 :: List.replicate (n + 1) d) =
      (max 0 (2 * d - (n + 1 : ℕ) * d), min π ((n + 1 : ℕ) * d)) := by
  have hmax (j : ℕ) : (List.replicate j d).foldl max d = d := by
    induction j with
    | zero => rfl
    | succ j ih => simpa [List.replicate_succ] using ih
  have hshort : min d (π - d) = d := min_eq_left (by linarith)
  have hhalf : ¬ π / 2 < 0 := not_lt_of_ge (by positivity)
  have hcount : (0 :: List.replicate (n + 1) d).countP
      (fun s => decide (π / 2 < s)) = 0 := by
    simp [hhalf, hπ]
  unfold foldedBand
  rw [hcount]
  simp [hshort, Real.pi_pos.le, nsmul_eq_mul,
    List.foldl_cons, List.replicate_succ, max_eq_right hd, hmax, add_mul, add_comm]

private theorem reachable_iff_operator (axes : List Space) (x y : Space) :
    Reachable axes x y ↔ ∃ P, Achieves axes P ∧ P x = y := by
  induction axes generalizing x with
  | nil => simp [Reachable, Achieves, eq_comm]
  | cons a axes ih =>
    constructor
    · rintro ⟨U, hU, h⟩
      obtain ⟨P, hP, he⟩ := (ih (U x)).mp h
      exact ⟨P * U, ⟨U, hU, P, hP, rfl⟩, he⟩
    · rintro ⟨_, ⟨U, hU, P, hP, rfl⟩, he⟩
      exact ⟨U, hU, (ih (U x)).mpr ⟨P, hP, he⟩⟩

private theorem determinant_mul (P R : Orthogonal) :
    determinant (P * R) = determinant P * determinant R := by
  change LinearMap.det (P.toLinearMap * R.toLinearMap) = _
  exact map_mul _ _ _

private theorem achieves_det {axes : List Space} {P : Orthogonal} (h : Achieves axes P) :
    determinant P = 1 := by
  induction axes generalizing P with
  | nil =>
    have he : P = 1 := h
    exact he ▸ (axisCircle 0).one_mem.1
  | cons a axes ih =>
    obtain ⟨U, hU, Q, hQ, rfl⟩ := h
    rw [determinant_mul, hU.1, ih hQ, mul_one]

private theorem achieves_iff_reachable (a : Space) (axes : List Space)
    (R : Orthogonal) (hR : determinant R = 1) :
    Achieves (a :: axes) R ↔ Reachable (a :: axes) a (R a) := by
  rw [reachable_iff_operator]
  constructor
  · intro h
    exact ⟨R, h, rfl⟩
  · rintro ⟨_, ⟨U, hU, P, hP, rfl⟩, he⟩
    have hfix : P a = R a := by
      change P (U a) = R a at he
      rwa [hU.2] at he
    refine ⟨P⁻¹ * R, ⟨?_, ?_⟩, P, hP, mul_inv_cancel_left P R⟩
    · have h := determinant_mul P (P⁻¹ * R)
      rwa [mul_inv_cancel_left, hR, achieves_det hP, one_mul, eq_comm] at h
    · change P⁻¹ (R a) = a
      rw [← hfix]
      exact P.symm_apply_apply a

/-- For a proper operator, the test for the empty schedule is identity. For a
one-slot schedule it is fixation of the chosen axis. With one change the
endpoint colatitude equals the separation, and with two or more changes it
is bounded by the separation times the number of changes. -/
theorem alternating_schedule_iff {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd : angle a b ≤ π / 2) (length : ℕ) (R : Orthogonal) (hR : determinant R = 1) :
    (match length with
      | 0 => Achieves [] R
      | n + 1 => Achieves (alternatingAxes a b n) R) ↔
    (match length with
      | 0 => R = 1
      | 1 => R a = a
      | n + 2 =>
        let t := angle ((alternatingAxes a b (n + 1)).getLastD a) (R a)
        if n = 0 then t = angle a b else t ≤ (n + 1 : ℕ) * angle a b) := by
  cases length with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      change Achieves [a] R ↔ R a = a
      constructor
      · rintro ⟨U, hU, P, hP, h⟩
        change P = 1 at hP
        rw [hP, one_mul] at h
        exact h ▸ hU.2
      · intro h
        exact ⟨R, ⟨hR, h⟩, 1, rfl, one_mul R⟩
    | succ n =>
      let d := angle a b
      let axes := alternatingAxes a b (n + 1)
      let t := angle (axes.getLastD a) (R a)
      change Achieves axes R ↔ if n = 0 then t = d else t ≤ (n + 1 : ℕ) * d
      have hRa : ‖R a‖ = 1 := by simpa using ha
      have hlinks : links a axes = 0 :: List.replicate (n + 1) d := by
        rw [show axes = alternatingAxes a b (n + 1) from rfl, alternating_links,
          angle_self (norm_ne_zero_iff.mp (by rw [ha]; norm_num))]
      have h := prescribed_axis_word axes a ha (alternating_unit ha hb (n + 1))
      have hreach := h.2.1 (R a) hRa
      rw [h.1, hlinks, foldedBand_replicate (angle_nonneg a b) hd] at hreach
      have hoperator : Achieves axes R ↔ Reachable axes a (R a) :=
        achieves_iff_reachable a (alternatingAxes b a n) R hR
      rw [hoperator, hreach]
      change t ∈ Icc (max 0 (2 * d - (n + 1 : ℕ) * d)) (min π ((n + 1 : ℕ) * d)) ↔ _
      rw [mem_Icc, le_min_iff]
      have ht₀ : 0 ≤ t := angle_nonneg ..
      have htπ : t ≤ π := angle_le_pi ..
      have hd₀ : 0 ≤ d := angle_nonneg ..
      by_cases hn : n = 0
      · subst n
        simp only [Nat.zero_add, Nat.cast_one, one_mul, ite_true]
        rw [show 2 * d - d = d by ring, max_eq_right hd₀]
        exact ⟨fun h => le_antisymm h.2.2 h.1, fun h => ⟨h.ge, htπ, h.le⟩⟩
      · rw [ite_eq_right hn, max_eq_left]
        · exact ⟨fun h => h.2.2, fun h => ⟨ht₀, htπ, h⟩⟩
        · have h₂ : (2 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
          exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right h₂ hd₀)

end D5.S3.Geometry.Rotations.TwoAxisUniformRotation
