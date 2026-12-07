/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/Dynamics
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/Dynamics
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Labelled single-sheet Klein64 beats act on the three squared Bloch coordinates. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

abbrev Row := Fin 3
/-- The squares of the three Bloch components in the co-moving coordinates. -/
abbrev Population := Row → ℝ

/-- Squared retention on a component in the critical labelled beat. -/
def attenuation (j i : Row) : ℝ := if j = i then 1 else 1 / 8

/-- Conditional law of the next row given the history through the preceding row. -/
def rowWeight (previous next : Row) : ℝ := if previous = next then 1 / 2 else 1 / 4

def radiusSq (q : Population) : ℝ := ∑ i, q i

def dampedSq (j : Row) (q : Population) : ℝ := ∑ i, attenuation j i * q i

def beat (j : Row) (q : Population) : Population :=
  fun i => 4 * attenuation j i * q i / (1 + dampedSq j q) ^ 2

/-- At time t+1 use rows t, so rows 0 is the first acting row. -/
def orbit (rows : ℕ → Row) (initial : Population) : ℕ → Population
  | 0 => initial
  | t + 1 => beat (rows t) (orbit rows initial t)

def physical (q : Population) : Prop := (∀ i, 0 ≤ q i) ∧ radiusSq q ≤ 1

def purity (q : Population) : ℝ := (1 + radiusSq q) / 4


/-- The positive critical retention is 1/√8. -/
def criticalRetention : ℝ := (Real.sqrt 8)⁻¹

/-- Real signed amplitude, before squaring or dropping its sign. -/
def blochBeat (j : Row) (v : Row → ℝ) (i : Row) : ℝ :=
  let damp := fun k => (if j = k then 1 else criticalRetention) * v k
  2 * damp i / (1 + ∑ k : Row, (damp k) ^ 2)

def populations (v : Row → ℝ) : Population := fun i => v i ^ 2

private theorem attenuation_eq_sq (j k : Row) :
    (if j = k then (1 : ℝ) else criticalRetention) ^ 2 = attenuation j k := by
  have h : (Real.sqrt 8)^2 = (8 : ℝ) := Real.sq_sqrt (by norm_num)
  by_cases he : j = k
  · simp [he, attenuation]
  · simp [he, attenuation, criticalRetention, inv_pow, h, one_div]

/-- Squaring the genuine signed Bloch update intertwines it with the population beat. -/
theorem populations_blochBeat (j : Row) (v : Row → ℝ) :
    populations (blochBeat j v) = beat j (populations v) := by
  funext i
  simp only [populations, blochBeat, beat, dampedSq, div_pow, mul_pow, attenuation_eq_sq]
  ring

private theorem attenuation_bounds (j i : Row) :
    0 < attenuation j i ∧ attenuation j i ≤ 1 := by
  unfold attenuation
  split <;> norm_num

private theorem damped_bounds (j : Row) {q : Population} (hq : physical q) :
    0 ≤ dampedSq j q ∧ dampedSq j q ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (attenuation_bounds j i).1.le (hq.1 i), ?_⟩
  exact le_trans (Finset.sum_le_sum (fun i _ => mul_le_of_le_one_left (hq.1 i)
    (attenuation_bounds j i).2)) hq.2

private theorem radius_after_beat (j : Row) (q : Population) :
    radiusSq (beat j q) = 4 * dampedSq j q / (1 + dampedSq j q)^2 := by
  simp only [radiusSq, beat, dampedSq, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_assoc]

private theorem physical_beat (j : Row) {q : Population} (hq : physical q) :
    physical (beat j q) := by
  have hb := damped_bounds j hq
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (attenuation_bounds j i).1.le)
      (hq.1 i)) (sq_nonneg _)
  · rw [radius_after_beat, div_le_one (sq_pos_of_pos (by linarith : 0 < 1 + dampedSq j q))]
    nlinarith [sq_nonneg (1 - dampedSq j q)]

/-- For every row word the physical ball is invariant and the occupied coordinates
are precisely those of the preparation. Purity stays between one quarter and one half. -/
theorem orbit_physical_support (rows : ℕ → Row) {q : Population} (hq : physical q) (t : ℕ) :
    physical (orbit rows q t) ∧ (∀ i, 0 < orbit rows q t i ↔ 0 < q i) ∧
    1 / 4 ≤ purity (orbit rows q t) ∧ purity (orbit rows q t) ≤ 1 / 2 := by
  have hs : ∀ k : ℕ, physical (orbit rows q k) ∧
      ∀ i, 0 < orbit rows q k i ↔ 0 < q i := by
    intro k
    induction k with
    | zero => exact ⟨hq, fun _ => Iff.rfl⟩
    | succ k ih =>
      refine ⟨physical_beat _ ih.1, fun i => ?_⟩
      have hb := (damped_bounds (rows k) ih.1).1
      have hd : 0 < (1 + dampedSq (rows k) (orbit rows q k))^2 := sq_pos_of_pos (by linarith)
      change 0 < 4 * attenuation (rows k) i * orbit rows q k i / _ ↔ _
      rw [div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left
        (mul_pos (by norm_num) (attenuation_bounds _ _).1), ih.2 i]
  have h := hs t
  have hl : 0 ≤ radiusSq (orbit rows q t) := Finset.sum_nonneg fun i _ => h.1.1 i
  have hu := h.1.2
  exact ⟨h.1, h.2, by unfold purity; linarith, by unfold purity; linarith⟩

/-- After one labelled beat the extreme single-sheet purity is reached exactly
when the incident Bloch vector is already a pole on the retained axis. -/
theorem beat_purity_eq_half_iff (j : Row) {q : Population} (hq : physical q) :
    purity (beat j q) = 1 / 2 ↔ q j = 1 := by
  have hj : q j ≤ radiusSq q := Finset.single_le_sum (fun i _ => hq.1 i) (Finset.mem_univ j)
  have hm : 8 * dampedSq j q = radiusSq q + 7 * q j := by
    fin_cases j <;> simp [dampedSq, radiusSq, attenuation, Fin.sum_univ_three] <;> ring
  have hr := hq.2
  have hb := (damped_bounds j hq).1
  have hd : (1 + dampedSq j q)^2 ≠ 0 := ne_of_gt (sq_pos_of_pos (by linarith))
  unfold purity
  rw [radius_after_beat]
  constructor
  · intro he
    field_simp [hd] at he
    have : dampedSq j q = 1 := by nlinarith [sq_nonneg (1 - dampedSq j q)]
    linarith
  · intro he
    have h : dampedSq j q = 1 := by linarith
    norm_num [h]

end D5.S3.Quantum.AURICOmega.LabelledQubit
