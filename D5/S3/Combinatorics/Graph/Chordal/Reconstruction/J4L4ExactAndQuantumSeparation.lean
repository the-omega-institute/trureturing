/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/J4L4ExactAndQuantumSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact real four-point quartic Jung bound and its strict Schatten separation. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Upper
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Witness
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Witness

/-! # The four-point real quartic Jung constant and its Schatten separation -/

namespace SimpleGraph.QuarticJung

open LpHullGap (CoordinateSpace)

noncomputable section

/-- The maximum of the sixteen ordered pair costs, including repetitions. -/
def fourPointDiameter {E : Type*} (cost : E → E → ℝ) (X : Fin 4 → E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 => cost (X p.1) (X p.2))

/-- The maximum site cost at the given ambient center. -/
def fourPointRadiusAt {E : Type*} (cost : E → E → ℝ) (X : Fin 4 → E) (z : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => cost (X i) z)

/-- A quartic Jung coefficient is admissible if it works for every four-site list. -/
def FourPointBound {E : Type*} (cost : E → E → ℝ) (c : ℝ) : Prop :=
  ∀ X : Fin 4 → E, ∃ z : E, ∀ i, cost (X i) z ≤ c * fourPointDiameter cost X

/-- Fourth-power distance for the real coordinate norm. -/
def realCost {d : ℕ} (x y : CoordinateSpace 4 d) : ℝ := ‖x - y‖ ^ 4

/-- Fourth-power distance for the six-dimensional complex Schatten norm. -/
def schattenCost (x y : Matrix (Fin 6) (Fin 6) ℂ) : ℝ := schatten4Pow (x - y)

private theorem pair_le_diameter {E : Type*} (cost : E → E → ℝ) (X : Fin 4 → E)
    (i j : Fin 4) : cost (X i) (X j) ≤ fourPointDiameter cost X :=
  Finset.le_sup' (fun p : Fin 4 × Fin 4 => cost (X p.1) (X p.2)) (Finset.mem_univ (i, j))

private theorem diameter_eq_of_equidistant {E : Type*} {cost : E → E → ℝ}
    {X : Fin 4 → E} {D : ℝ} (hD : 0 ≤ D) (hzero : ∀ x, cost x x = 0)
    (hpair : ∀ i j, i ≠ j → cost (X i) (X j) = D) :
    fourPointDiameter cost X = D := by
  refine le_antisymm (Finset.sup'_le _ _ fun p _ => ?_) ?_
  · by_cases h : p.1 = p.2
    · rw [h, hzero]
      exact hD
    · exact (hpair _ _ h).le
  · rw [← hpair 0 1 (by decide)]
    exact pair_le_diameter cost X 0 1

private theorem real_cost_upper {d : ℕ} : FourPointBound (@realCost d) (3 / 20) := by
  intro X
  let raw : Fin 4 → Fin d → ℝ := fun i t => X i t
  obtain ⟨z, hz⟩ := real_l4_upper_of_pairwise raw (D := fourPointDiameter realCost X)
    (fun i j => by
      rw [show quarticDistance (raw i) (raw j) = realCost (X i) (X j)
        from quarticDistance_eq_norm_pow (X i) (X j)]
      exact pair_le_diameter realCost X i j)
  refine ⟨WithLp.toLp _ z, fun i => ?_⟩
  rw [realCost, ← quarticDistance_eq_norm_pow]
  exact hz i

private theorem root_bound {d : ℕ} (X : Fin 4 → CoordinateSpace 4 d)
    (z : CoordinateSpace 4 d) (i : Fin 4)
    (h : ‖X i - z‖ ^ 4 ≤ (3 / 20 : ℝ) * fourPointDiameter realCost X) :
    ‖X i - z‖ ≤ (3 / 20 : ℝ) ^ (1 / 4 : ℝ) *
      fourPointDiameter (fun a b : CoordinateSpace 4 d => ‖a - b‖) X := by
  let dist : CoordinateSpace 4 d → CoordinateSpace 4 d → ℝ := fun a b => ‖a - b‖
  have hnon : 0 ≤ fourPointDiameter dist X :=
    (norm_nonneg _).trans (pair_le_diameter dist X 0 0)
  have hpower : fourPointDiameter realCost X ≤ fourPointDiameter dist X ^ 4 :=
    Finset.sup'_le _ _ fun p _ =>
      pow_le_pow_left₀ (norm_nonneg _) (pair_le_diameter dist X p.1 p.2) 4
  have hconst : ((3 / 20 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 3 / 20 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  change ‖X i - z‖ ≤ (3 / 20 : ℝ) ^ (1 / 4 : ℝ) * fourPointDiameter dist X
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_nonneg (by positivity) hnon)
  rw [mul_pow, hconst]
  exact h.trans (mul_le_mul_of_nonneg_left hpower (by norm_num))

/-- Every list of four real ell-four points has the sharp ambient radius bound,
expressed both in fourth powers and in the ordinary norm. -/
theorem real_l4_four_point_upper {d : ℕ} (X : Fin 4 → CoordinateSpace 4 d) :
    ∃ z : CoordinateSpace 4 d, ∀ i : Fin 4,
      ‖X i - z‖ ^ 4 ≤ (3 / 20 : ℝ) * fourPointDiameter realCost X ∧
      ‖X i - z‖ ≤ (3 / 20 : ℝ) ^ (1 / 4 : ℝ) *
        fourPointDiameter (fun a b : CoordinateSpace 4 d => ‖a - b‖) X := by
  obtain ⟨z, hz⟩ := real_cost_upper X
  exact ⟨z, fun i => ⟨hz i, root_bound X z i (hz i)⟩⟩

/-- In twelve coordinates, a fourth-power Jung coefficient works exactly when
it is at least three twentieths. -/
theorem real_l4_twelve_four_point_exact (c : ℝ) :
    FourPointBound (@realCost 12) c ↔ 3 / 20 ≤ c := by
  constructor
  · intro hc
    obtain ⟨X, hp, _, hr⟩ := exists_real_l4_witness
    have hd : fourPointDiameter realCost X = 40 :=
      diameter_eq_of_equidistant (by norm_num) (fun x => by simp [realCost]) hp
    obtain ⟨z, hz⟩ := hc X
    obtain ⟨i, hi⟩ := hr z
    have hb : (6 : ℝ) ≤ c * 40 := hi.trans (hd ▸ hz i)
    linarith
  · intro hc X
    obtain ⟨z, hz⟩ := real_l4_four_point_upper X
    have hnon : 0 ≤ fourPointDiameter realCost X :=
      (show 0 ≤ realCost (X 0) (X 0) by simp [realCost]).trans (pair_le_diameter realCost X 0 0)
    exact ⟨z, fun i => (hz i).1.trans (mul_le_mul_of_nonneg_right hc hnon)⟩

private theorem schatten_witness_diameter :
    fourPointDiameter schattenCost schattenWitness = 49953 / 64 :=
  diameter_eq_of_equidistant (by norm_num)
    (fun x => by simp [schattenCost, schatten4Pow])
    (fun _ _ h => schatten_witness.2.2.1 _ _ h)

/-- The six-dimensional Schatten witness attains its minimum radius at zero,
and its radius-to-diameter ratio to the fourth power is at least the stated bound
for every complex ambient center. -/
theorem schatten4_six_four_point_lower :
    ∃ X : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ,
      fourPointDiameter schattenCost X = 49953 / 64 ∧
      fourPointRadiusAt schattenCost X 0 = 255459 / 2048 ∧
      ∀ Z : Matrix (Fin 6) (Fin 6) ℂ,
        (85153 / 532832 : ℝ) * fourPointDiameter schattenCost X ≤
          fourPointRadiusAt schattenCost X Z := by
  refine ⟨schattenWitness, schatten_witness_diameter, ?_, ?_⟩
  · apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      simpa [schattenCost] using (schatten_witness.2.1 i).le
    · calc
        (255459 / 2048 : ℝ) = schattenCost (schattenWitness 0) 0 := by
          simpa [schattenCost] using (schatten_witness.2.1 0).symm
        _ ≤ fourPointRadiusAt schattenCost schattenWitness 0 :=
          Finset.le_sup' (fun i => schattenCost (schattenWitness i) 0) (Finset.mem_univ 0)
  · intro Z
    rw [schatten_witness_diameter]
    have hratio : (85153 / 532832 : ℝ) * (49953 / 64) = 255459 / 2048 := by norm_num
    rw [hratio]
    obtain ⟨i, hi⟩ := schatten_witness.2.2.2.2 Z
    exact hi.trans (Finset.le_sup' (fun j => schattenCost (schattenWitness j) Z)
      (Finset.mem_univ i))

/-- The least coefficient valid in all finite real dimensions is three
twentieths. The infimum of admissible coefficients for the six-dimensional
complex Schatten space is strictly larger. -/
theorem schatten4_six_strict_real_l4_separation :
    IsLeast {c : ℝ | ∀ d : ℕ, FourPointBound (@realCost d) c} (3 / 20) ∧
      (85153 / 532832 : ℝ) > 3 / 20 ∧
      (85153 / 532832 : ℝ) ≤ sInf {c : ℝ | FourPointBound schattenCost c} := by
  refine ⟨⟨fun _ => real_cost_upper, fun _ hc => ?_⟩, by norm_num, ?_⟩
  · exact (real_l4_twelve_four_point_exact _).mp (hc 12)
  have hunit : FourPointBound schattenCost 1 := by
    intro X
    exact ⟨X 0, fun i => by simpa using pair_le_diameter schattenCost X i 0⟩
  apply le_csInf ⟨1, hunit⟩
  intro c hc
  obtain ⟨X, hd, _, hr⟩ := schatten4_six_four_point_lower
  obtain ⟨Z, hZ⟩ := hc X
  have hh : fourPointRadiusAt schattenCost X Z ≤ c * fourPointDiameter schattenCost X :=
    Finset.sup'_le _ _ fun i _ => hZ i
  apply le_of_mul_le_mul_right (hr Z |>.trans hh)
  rw [hd]
  norm_num

end

end SimpleGraph.QuarticJung
