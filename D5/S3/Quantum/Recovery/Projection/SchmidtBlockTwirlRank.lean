/- GID: D5/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/SchmidtBlockTwirlRank
   mirror-E: none(waiver:finite-algebraic-proof)
   anchors: []
   utility: none
   digest: Exact finite Schmidt-block order constant, explicit extremizer and ancillary dimension profile. -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace TwirlRank

theorem weighted_amplitude_upper {I : Type*} (s : Finset I) (a d : I → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i) (x : I → ℂ) :
    ‖∑ i ∈ s, (a i : ℂ) * x i‖ ^ 2 ≤
       (∑ i ∈ s, d i) * ∑ i ∈ s, a i ^ 2 / d i * ‖x i‖ ^ 2 := by
  have hnorm : ‖∑ i ∈ s, (a i : ℂ) * x i‖ ≤ ∑ i ∈ s, a i * ‖x i‖ := by
    calc
      _ ≤ ∑ i ∈ s, ‖(a i : ℂ) * x i‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha i hi)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => (hd i hi).le)
  · intro i hi
    exact mul_nonneg (div_nonneg (sq_nonneg _) (hd i hi).le) (sq_nonneg _)
  · intro i hi
    have h : (a i * ‖x i‖) ^ 2 = d i * (a i ^ 2 / d i * ‖x i‖ ^ 2) := by
      field_simp [(hd i hi).ne']
    exact h.le

theorem weighted_amplitude_attained {I : Type*} (s : Finset I) (a d : I → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i) :
    let x : I → ℂ := fun i => (↑(d i / a i) : ℂ)
    ‖∑ i ∈ s, (a i : ℂ) * x i‖ ^ 2 =
       (∑ i ∈ s, d i) * ∑ i ∈ s, a i ^ 2 / d i * ‖x i‖ ^ 2 := by
  dsimp only
  have hn : (∑ i ∈ s, (a i : ℂ) * (↑(d i / a i) : ℂ)) = ↑(∑ i ∈ s, d i) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    exact_mod_cast (mul_div_cancel₀ (d i) (ha i hi).ne' : a i * (d i / a i) = d i)
  have hq : (∑ i ∈ s, a i ^ 2 / d i * ‖(↑(d i / a i) : ℂ)‖ ^ 2) = ∑ i ∈ s, d i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hd i hi) (ha i hi))]
    field_simp [(ha i hi).ne', (hd i hi).ne']
  rw [hn,hq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i hi => (hd i hi).le)]
  ring

theorem weighted_amplitude_optimal {I : Type*} (s : Finset I) (a d : I → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i) (C : ℝ) :
    (∀ x : I → ℂ, ‖∑ i ∈ s, (a i : ℂ) * x i‖ ^ 2 ≤
       C * ∑ i ∈ s, a i ^ 2 / d i * ‖x i‖ ^ 2) ↔ ∑ i ∈ s, d i ≤ C := by
  constructor
  · intro h
    let x : I → ℂ := fun i => ↑(d i / a i)
    have he := weighted_amplitude_attained s a d ha hd
    dsimp only at he
    have hle := h x
    dsimp only [x] at hle
    rw [he] at hle
    have hq : (∑ i ∈ s, a i ^ 2 / d i * ‖(↑(d i / a i) : ℂ)‖ ^ 2) = ∑ i ∈ s, d i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos (hd i hi) (ha i hi))]
      field_simp [(ha i hi).ne', (hd i hi).ne']
    rw [hq] at hle
    exact le_of_mul_le_mul_right hle (Finset.sum_pos hd hs)
  · intro h x
    refine (weighted_amplitude_upper s a d ha hd x).trans ?_
    exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun i hi =>
      mul_nonneg (div_nonneg (sq_nonneg _) (hd i hi).le) (sq_nonneg _))

#print axioms weighted_amplitude_optimal

#print axioms weighted_amplitude_upper
#print axioms weighted_amplitude_attained

/-- An orbit with average overlap at most its uniform-support reciprocal contains a
    witness for the exact complementary worst-case loss. -/
theorem average_overlap_loss {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (R : ℝ) (o : I → ℝ)
    (havg : ∑ i ∈ s, o i ≤ (s.card : ℝ) * (1 / R)) :
    ∃ i ∈ s, 1 - 1/R ≤ 1 - o i := by
  by_contra! h
  have hlt : (∑ _i ∈ s, (1/R : ℝ)) < ∑ i ∈ s, o i := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    linarith [h i hi]
  simp [nsmul_eq_mul] at hlt
  exact (not_lt_of_ge (by simpa [one_div] using havg)) hlt

/-- Finite ancillary rank profile: each irrep contributes its dimension times
    the smaller of its dimension and the available multiplicity-reference dimension. -/
def profileRank {I : Type*} (s : Finset I) (d m : I → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ s, d i * min (d i) (m i * k)

theorem profileRank_mono {I : Type*} (s : Finset I) (d m : I → ℕ)
    {k l : ℕ} (h : k ≤ l) : profileRank s d m k ≤ profileRank s d m l := by
  unfold profileRank
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (min_le_min_left _ (Nat.mul_le_mul_left _ h))

theorem profileRank_saturated {I : Type*} (s : Finset I) (d m : I → ℕ)
    (hd : ∀ i ∈ s, 0 < d i) (k : ℕ) :
    profileRank s d m k = ∑ i ∈ s, d i * d i ↔
      ∀ i ∈ s, d i ≤ m i * k := by
  constructor
  · intro h i hi
    by_contra! hn
    have hlt : profileRank s d m k < ∑ i ∈ s, d i * d i := by
      unfold profileRank
      apply Finset.sum_lt_sum
      · intro j hj
        exact Nat.mul_le_mul_left _ (min_le_left _ _)
      · exact ⟨i,hi,Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (min_le_right _ _) hn) (hd i hi)⟩
    exact (ne_of_lt hlt) h
  · intro h
    unfold profileRank
    exact Finset.sum_congr rfl (fun i hi => by rw [min_eq_left (h i hi)])

#print axioms average_overlap_loss
#print axioms profileRank_mono
#print axioms profileRank_saturated

/-- Literal pure-state quadratic form in Schmidt-adapted block coordinates. -/
noncomputable def blockP {I : Type*} (s : Finset I) (d : I → ℕ)
    (j0 : (i : I) → Fin (d i)) (a : I → ℝ) (x : (i : I) → Fin (d i) → ℂ) : ℝ :=
  ‖∑ i ∈ s, (a i : ℂ) * x i (j0 i)‖^2

/-- Quadratic form of the twirled block diagonal matrix. Each slot has d_i coordinates. -/
noncomputable def blockQ {I : Type*} (s : Finset I) (d : I → ℕ)
    (a : I → ℝ) (x : (i : I) → Fin (d i) → ℂ) : ℝ :=
  ∑ i ∈ s, (a i)^2 / (d i : ℝ) * ∑ j : Fin (d i), ‖x i j‖^2

theorem blockQ_nonneg {I : Type*} (s : Finset I) (d : I → ℕ)
    (a : I → ℝ) (x : (i : I) → Fin (d i) → ℂ) :
    0 ≤ blockQ s d a x := by
  unfold blockQ
  exact Finset.sum_nonneg fun i hi =>
    mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j hj => sq_nonneg _)

theorem block_upper {I : Type*} (s : Finset I) (d : I → ℕ)
    (j0 : (i : I) → Fin (d i)) (a : I → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i)
    (x : (i : I) → Fin (d i) → ℂ) :
    blockP s d j0 a x ≤ (∑ i ∈ s, (d i : ℝ)) * blockQ s d a x := by
  unfold blockP blockQ
  have hdr : ∀ i ∈ s, 0 < (d i : ℝ) := fun i hi => by exact_mod_cast hd i hi
  refine (weighted_amplitude_upper s a (fun i => (d i : ℝ)) ha hdr
    (fun i => x i (j0 i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i hi => (hdr i hi).le)
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (hdr i hi).le)
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖x i j‖) (Finset.mem_univ (j0 i))

/-- Explicit sparse extremizer: populated only at the Schmidt coordinate in each block. -/
noncomputable def blockWitness {I : Type*} (d : I → ℕ)
    (j0 : (i : I) → Fin (d i)) (a : I → ℝ) (i : I) (j : Fin (d i)) : ℂ :=
  if j = j0 i then ↑((d i : ℝ)/a i) else 0

theorem blockWitness_P {I : Type*} (s : Finset I) (d : I → ℕ)
    (j0 : (i : I) → Fin (d i)) (a : I → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) :
    blockP s d j0 a (blockWitness d j0 a) = (∑ i ∈ s, (d i : ℝ))^2 := by
  unfold blockP
  have hn : (∑ i ∈ s, (a i : ℂ) * blockWitness d j0 a i (j0 i)) =
      ↑(∑ i ∈ s, (d i : ℝ)) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    simp only [blockWitness, ite_true]
    exact_mod_cast (mul_div_cancel₀ (d i : ℝ) (ha i hi).ne' :
      a i * ((d i : ℝ)/a i) = (d i : ℝ))
  rw [hn,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i hi => Nat.cast_nonneg _)]

theorem blockWitness_Q {I : Type*} (s : Finset I) (d : I → ℕ)
    (j0 : (i : I) → Fin (d i)) (a : I → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i) :
    blockQ s d a (blockWitness d j0 a) = ∑ i ∈ s, (d i : ℝ) := by
  unfold blockQ
  apply Finset.sum_congr rfl
  intro i hi
  have hdr : 0 < (d i : ℝ) := by exact_mod_cast hd i hi
  have hz : (∑ j : Fin (d i), ‖blockWitness d j0 a i j‖^2) =
      ‖(↑((d i : ℝ)/a i) : ℂ)‖^2 := by
    rw [Finset.sum_eq_single (j0 i)]
    · simp [blockWitness]
    · intro j hj hne
      simp [blockWitness, hne]
    · simp
  rw [hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hdr (ha i hi))]
  field_simp [(ha i hi).ne',hdr.ne']

/-- Exact smallest PSD-order constant in the literal finite Schmidt-block model. -/
theorem block_optimal {I : Type*} (s : Finset I) (hs : s.Nonempty)
    (d : I → ℕ) (j0 : (i : I) → Fin (d i)) (a : I → ℝ)
    (ha : ∀ i ∈ s, 0 < a i) (hd : ∀ i ∈ s, 0 < d i) (C : ℝ) :
    (∀ x : (i : I) → Fin (d i) → ℂ, blockP s d j0 a x ≤ C * blockQ s d a x) ↔
      ∑ i ∈ s, (d i : ℝ) ≤ C := by
  constructor
  · intro h
    have hw := h (blockWitness d j0 a)
    rw [blockWitness_P s d j0 a ha,blockWitness_Q s d j0 a ha hd,
      pow_two] at hw
    exact le_of_mul_le_mul_right hw
      (Finset.sum_pos (fun i hi => by exact_mod_cast hd i hi) hs)
  · intro h x
    exact (block_upper s d j0 a ha hd x).trans
      (mul_le_mul_of_nonneg_right h (blockQ_nonneg s d a x))

/-- Trace of the diagonal twirl: exactly the original pure squared-amplitude mass. -/
theorem block_trace {I : Type*} (s : Finset I) (d : I → ℕ) (a : I → ℝ)
    (hd : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, ∑ _j : Fin (d i), (a i)^2/(d i : ℝ)) = ∑ i ∈ s, a i ^ 2 := by
  apply Finset.sum_congr rfl
  intro i hi
  have hz : (d i : ℝ) ≠ 0 := by exact_mod_cast (hd i hi).ne'
  simp [nsmul_eq_mul]
  field_simp

/-- Uniform twirled support yields exactly the scalar multiple of the identity form. -/
theorem uniform_blockQ {I : Type*} (s : Finset I) (d : I → ℕ) (a : I → ℝ)
    (R : ℝ) (hu : ∀ i ∈ s, (a i)^2/(d i : ℝ)=1/R)
    (x : (i : I) → Fin (d i) → ℂ) :
    blockQ s d a x = (∑ i ∈ s, ∑ j : Fin (d i), ‖x i j‖^2)/R := by
  unfold blockQ
  calc
    _ = ∑ i ∈ s, (1/R) * ∑ j : Fin (d i), ‖x i j‖^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hu i hi]
    _ = _ := by rw [←Finset.mul_sum]; ring

#print axioms blockQ_nonneg
#print axioms block_upper
#print axioms blockWitness_P
#print axioms blockWitness_Q
#print axioms block_optimal
#print axioms block_trace
#print axioms uniform_blockQ

end TwirlRank
