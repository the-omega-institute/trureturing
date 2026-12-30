/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddPeriodScoreWitness
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grouped real scores have integer witnesses at a common scale. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodVertexBound
import D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
import Batteries.Tactic.OpenPrivate

/-! Scaled optima in the unit box and in the grouped parity box. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

open Matrix Finset Set
open scoped Matrix Nat

open private divisorLcm divisor_lcm_pos dimensionDenominatorBound integerBoxScoreRhs
  interior_score_vertex_lcm_clears from D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodVertexBound



open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift
open D5.S3.Combinatorics.Polycubes.GroupedRounding
open private ArbitraryCoverOddPeriod.unitRhs ArbitraryCoverOddPeriod.unit_constraints from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod
open private ArbitraryCoverOddPeriod.rowCoefficients from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

private theorem bounded_box_witness {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (inhabited : A.Nonempty)
    (coeff : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1) (N : ℕ)
    (cap : dimensionDenominatorBound (Fintype.card I) = N) :
    ∃ s : ℤ, 0 ≤ s ∧ ∃ u : I → ℤ,
      (∀ i, 0 ≤ u i ∧ u i ≤ ((divisorLcm N : ℕ) : ℤ)) ∧
      (∀ σ ∈ A, s ≤ ∑ i, σ i * u i) ∧
      (∀ (n : ℕ) (y : I → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ A, z ≤ ∑ i, (σ i : ℝ) * y i) →
        z ≤ n * Fintype.card I →
        ((divisorLcm N : ℕ) : ℝ) * z ≤ n * (s : ℝ)) := by
  let B := Fintype.card I + 1
  let C := halfspaces (scoreMatrix A) (ArbitraryCoverOddPeriod.unitRhs A B)
  have contained : C ⊆ halfspaces (scoreMatrix A) (scoreRhs A B) := by
    intro x hx
    obtain ⟨hobj, hbox, rows⟩ := (ArbitraryCoverOddPeriod.unit_constraints A B x).mp hx
    apply (score_constraints A B x).mpr
    refine ⟨fun i => ?_, rows⟩
    cases i with
    | none => exact hobj
    | some i => simpa [scoreBound, abs_of_nonneg (hbox i).1] using (hbox i).2
  have closed : IsClosed C := by
    let bounds (j : ScoreConstraint A) :=
      (LinearMap.proj j).comp (((scoreMatrix A).map (Int.castRingHom ℝ)).mulVecLin)
    have eq : C = ⋂ j : ScoreConstraint A,
        {x | bounds j x ≤ (ArbitraryCoverOddPeriod.unitRhs A B j : ℝ)} := by
      ext x
      simp [C, halfspaces, bounds]
    rw [eq]
    exact isClosed_iInter fun j =>
      isClosed_le (LinearMap.continuous_of_finiteDimensional _) continuous_const
  have compact : IsCompact C := (score_polytope A B).1.of_isClosed_subset closed contained
  have nonempty : C.Nonempty := by
    refine ⟨0, (ArbitraryCoverOddPeriod.unit_constraints A B 0).mpr ?_⟩
    simp
  obtain ⟨x, hx, optimum⟩ :=
    max_coordinate_extremePoint _ _ none compact nonempty
  have h := (ArbitraryCoverOddPeriod.unit_constraints A B x).mp (extremePoints_subset hx)
  have s0 : 0 ≤ x none := optimum 0 ((ArbitraryCoverOddPeriod.unit_constraints A B 0).mpr (by simp))
  have upper : x none ≤ (Fintype.card I : ℝ) := by
    obtain ⟨σ, member⟩ := inhabited
    refine (h.2.2 σ member).trans ?_
    calc
      _ ≤ ∑ _ : I, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        obtain a | a := coeff σ member i
        · simpa [a] using (h.2.1 i).2
        · simp [a]
          linarith [(h.2.1 i).1]
      _ = _ := by simp
  have interior : |x none| < (B : ℝ) := by
    rw [abs_of_nonneg s0]
    push_cast [B]
    linarith
  have rhs_eq : ArbitraryCoverOddPeriod.unitRhs A B =
      integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B := by
    funext row
    rcases row with ⟨b, c⟩ | s
    · cases b <;> cases c <;> rfl
    · rfl
  have hx' := hx
  change x ∈ (halfspaces (scoreMatrix A) (ArbitraryCoverOddPeriod.unitRhs A B)).extremePoints ℝ at hx'
  rw [rhs_eq] at hx'
  obtain ⟨v, integer⟩ := interior_score_vertex_lcm_clears A coeff _ _ B x hx' (by exact_mod_cast interior)
  rw [cap] at integer
  have positive : 0 < ((divisorLcm N : ℕ) : ℝ) := by exact_mod_cast divisor_lcm_pos N
  have scaledNonnegative : 0 ≤ (v none : ℝ) := by rw [← integer]; positivity
  refine ⟨v none, by exact_mod_cast scaledNonnegative, fun i => v (some i), ?_, ?_, ?_⟩
  · intro i
    constructor
    · have lower := mul_nonneg positive.le (h.2.1 i).1
      rw [integer] at lower
      exact_mod_cast lower
    · have upper := mul_le_mul_of_nonneg_left (h.2.1 i).2 positive.le
      rw [integer, mul_one] at upper
      exact_mod_cast upper
  · intro σ hσ
    have le := mul_le_mul_of_nonneg_left (h.2.2 σ hσ) positive.le
    rw [integer, Finset.mul_sum] at le
    have coeff (i : I) : ((divisorLcm N : ℕ) : ℝ) * ((σ i : ℝ) * x (some i)) = (σ i : ℝ) * v (some i) := by
      rw [mul_left_comm, integer]
    simp only [coeff] at le
    exact_mod_cast le
  · intro n y z box rows upper
    by_cases hz : z ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos positive.le hz).trans
        (mul_nonneg (by positivity) scaledNonnegative)
    · have hn : 0 < (n : ℝ) := by
        by_contra! hzero
        have : n = 0 := by exact_mod_cast (le_antisymm hzero (by positivity) : (n : ℝ) = 0)
        simp_all
      let Y : Option I → ℝ := fun i => i.elim (z / n) (fun a => y a / n)
      have admissible : Y ∈ C := by
        apply (ArbitraryCoverOddPeriod.unit_constraints A B Y).mpr
        refine ⟨?_, fun i => ?_, fun σ hσ => ?_⟩
        · change |z / (n : ℝ)| ≤ (B : ℝ)
          rw [abs_of_nonneg (div_nonneg (le_of_not_ge hz) hn.le), div_le_iff₀ hn]
          have capB : (Fintype.card I : ℝ) ≤ (B : ℝ) := by simp [B]
          exact upper.trans (by nlinarith only [mul_le_mul_of_nonneg_left capB hn.le])
        · refine ⟨div_nonneg (box i).1 hn.le, ?_⟩
          change y i / (n : ℝ) ≤ 1
          rw [div_le_iff₀ hn, one_mul]
          exact (box i).2
        · change z / (n : ℝ) ≤ ∑ i, (σ i : ℝ) * (y i / (n : ℝ))
          simpa [Finset.sum_div, mul_div_assoc] using div_le_div_of_nonneg_right (rows σ hσ) hn.le
      have opt : z ≤ x none * n := (div_le_iff₀ hn).mp (optimum Y admissible)
      calc
        ((divisorLcm N : ℕ) : ℝ) * z ≤ ((divisorLcm N : ℕ) : ℝ) * (x none * n) := mul_le_mul_of_nonneg_left opt positive.le
        _ = (n : ℝ) * v none := by rw [← mul_assoc, integer, mul_comm]



open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill ParityScoreRounding
open GroupedRounding.FourAxisOddRadiusOnset GroupedRounding.RealAxisScores
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.OddRadiusOneExceptionEventual

open private ArbitraryCoverOddPeriod.real_score_upper ArbitraryCoverOddPeriod.real_score_shift
  ArbitraryCoverOddPeriod.grid_score_exists ArbitraryCoverOddPeriod.real_interval_scores
  ArbitraryCoverOddPeriod.grid_score_shift from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

def halfPeriod (k : ℕ) : ℕ := divisorLcm (dimensionDenominatorBound k)

private theorem fixed_shift_witness {k : ℕ} (M : Finset (Finset (Fin k))) (inhabited : M.Nonempty) :
    ∃ s : ℤ, ∃ u : Fin k → ℤ,
      0 ≤ s ∧ (∀ i, 0 ≤ u i ∧ u i ≤ (halfPeriod k : ℤ)) ∧
      (∀ σ ∈ M, s ≤ signedAxisScore σ u) ∧
      (∀ (n : ℕ) (y : Fin k → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ M, z ≤ signedAxisScore σ y) →
        (halfPeriod k : ℝ) * z ≤ n * (s : ℝ)) := by
  let A := M.image ArbitraryCoverOddPeriod.rowCoefficients
  have coeff : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro σ hσ i
    obtain ⟨S, _, rfl⟩ := mem_image.mp hσ
    by_cases hi : i ∈ S <;> norm_num [ArbitraryCoverOddPeriod.rowCoefficients, hi]
  have cap : dimensionDenominatorBound (Fintype.card (Fin k)) = dimensionDenominatorBound k := by
    rw [Fintype.card_fin]
  obtain ⟨s, sPos, u, box, lower, upper⟩ := bounded_box_witness A (inhabited.image _) coeff _ cap
  refine ⟨s, u, sPos, box, ?_, ?_⟩
  · intro S hS
    simpa [ArbitraryCoverOddPeriod.rowCoefficients, signedAxisScore] using
      lower _ (mem_image_of_mem _ hS)
  · intro n y z allowed bound
    apply upper n y z allowed
    · rintro _ hy
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hy
      simpa [ArbitraryCoverOddPeriod.rowCoefficients, signedAxisScore, apply_ite] using bound S hS
    obtain ⟨S, hS⟩ := inhabited
    refine (bound S hS).trans ?_
    unfold signedAxisScore
    calc
      _ ≤ ∑ _ : Fin k, (n : ℝ) := by
        apply sum_le_sum
        intro i _
        by_cases inRow : i ∈ S
        · simpa [inRow] using (allowed i).2
        · simp [inRow]
          linarith [(allowed i).1]
      _ = (n : ℝ) * Fintype.card (Fin k) := by simp [mul_comm]

private def axisRhs {I : Type*} (A : Finset (I → ℤ)) (B r : ℕ) : ScoreConstraint A → ℤ
  | .inl (false, none) => B
  | .inl (true, none) => B
  | .inl (false, some _) => -((r % 2 : ℕ) : ℤ)
  | .inl (true, some _) => r
  | .inr _ => 0

private theorem axis_constraints {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (B r : ℕ) (x : Option I → ℝ) :
    x ∈ halfspaces (scoreMatrix A) (axisRhs A B r) ↔
      |x none| ≤ B ∧ (∀ i, ((r % 2 : ℕ) : ℝ) ≤ x (some i) ∧ x (some i) ≤ (r : ℝ)) ∧
      ∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i) := by
  let M := (scoreMatrix A).map (Int.castRingHom ℝ)
  have box (s : Bool) (i : Option I) :
      (M *ᵥ x) (.inl (s,i)) = if s then x i else -x i := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct]
  have row (σ : ↥A) : (M *ᵥ x) (.inr σ) = x none - ∑ i, (σ.val i : ℝ) * x (some i) := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option,
      Finset.sum_neg_distrib, sub_eq_add_neg, neg_mul]
  change (∀ j, (M *ᵥ x) j ≤ (axisRhs A B r j : ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, fun σ hσ => ?_⟩
    · have lower := h (.inl (false, none))
      rw [box] at lower
      simpa [axisRhs] using neg_le_neg lower
    · have upper := h (.inl (true, none))
      simpa [box, axisRhs] using upper
    · have lower := h (.inl (false, some i))
      rw [box] at lower
      simp only [Bool.false_eq_true, ite_false, axisRhs, Int.cast_neg, Int.cast_natCast] at lower
      simpa only [neg_neg] using neg_le_neg lower
    · have upper := h (.inl (true, some i))
      simpa [box, axisRhs] using upper
    · have bound := h (.inr ⟨σ, hσ⟩)
      simpa [row, axisRhs, sub_nonpos] using bound
  · rintro ⟨obj, enter, below⟩ (⟨s, i⟩ | σ)
    · rw [box]
      cases s with
      | false =>
        obtain ⟨lo, _⟩ := abs_le.mp obj
        cases i with
        | none => simpa [axisRhs] using neg_le_neg lo
        | some i =>
          simp only [Bool.false_eq_true, ite_false, axisRhs, Int.cast_neg, Int.cast_natCast]
          exact neg_le_neg (enter i).1
      | true =>
        obtain ⟨_, hi⟩ := abs_le.mp obj
        cases i with
        | none => simpa [axisRhs] using hi
        | some i => simpa [axisRhs] using (enter i).2
    · rw [row]
      simpa [axisRhs, sub_nonpos] using below σ.val σ.property

private theorem axis_polytope_compact {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (B r : ℕ) :
    IsCompact (halfspaces (scoreMatrix A) (axisRhs A B r)) := by
  let C := halfspaces (scoreMatrix A) (axisRhs A B r)
  have closed : IsClosed C := by
    let bounds (j : ScoreConstraint A) :=
      (LinearMap.proj j).comp (((scoreMatrix A).map (Int.castRingHom ℝ)).mulVecLin)
    have eq : C = ⋂ j : ScoreConstraint A,
        {x | bounds j x ≤ (axisRhs A B r j : ℝ)} := by
      ext x
      simp [C, halfspaces, bounds]
    rw [eq]
    exact isClosed_iInter fun j =>
      isClosed_le (LinearMap.continuous_of_finiteDimensional _) continuous_const
  have inside : C ⊆ Set.Icc (fun _ => -((max B r : ℕ) : ℝ)) (fun _ => ((max B r : ℕ) : ℝ)) := by
    intro x hx
    obtain ⟨hx0, labels, _⟩ := (axis_constraints A B r x).mp hx
    have obj : (B : ℝ) ≤ (max B r : ℕ) := by exact_mod_cast le_max_left B r
    have lab : (r : ℝ) ≤ (max B r : ℕ) := by exact_mod_cast le_max_right B r
    refine ⟨?_, ?_⟩
    · rintro (_ | i)
      · exact (neg_le_neg obj).trans (abs_le.mp hx0).1
      · have lower : -((max B r : ℕ) : ℝ) ≤ ((r % 2 : ℕ) : ℝ) :=
          (neg_nonpos.mpr (by positivity)).trans (by positivity)
        exact lower.trans (labels i).1
    · rintro (_ | i)
      · exact (abs_le.mp hx0).2.trans obj
      · exact (labels i).2.trans lab
  exact isCompact_Icc.of_isClosed_subset closed inside



private theorem rational_axis_optimum {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (r : ℕ) :
    ∃ x : Fin k → ℝ, ∃ z : ℝ, ∃ v : Fin k → ℤ,
      (∀ i, ((r % 2 : ℕ) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ)) ∧
      (∀ S ∈ M, z ≤ signedAxisScore S x) ∧
      IsGreatest (realScores M r rows) z ∧
      (∀ i, (halfPeriod k : ℝ) * x i = v i) := by
  classical
  let A := M.image ArbitraryCoverOddPeriod.rowCoefficients
  let H := k * r
  let B := H + 1
  let space := halfspaces (scoreMatrix A) (axisRhs A B r)
  have convert (x : Option (Fin k) → ℝ) : x ∈ space ↔
      |x none| ≤ (B : ℝ) ∧
      (∀ i, ((r % 2 : ℕ) : ℝ) ≤ x (some i) ∧ x (some i) ≤ (r : ℝ)) ∧
      ∀ S ∈ M, x none ≤ signedAxisScore S (fun i => x (some i)) := by
    rw [show space = halfspaces (scoreMatrix A) (axisRhs A B r) by rfl, axis_constraints]
    constructor
    · rintro ⟨hb, hbox, score⟩
      exact ⟨hb, hbox, fun S hS => by
        simpa [ArbitraryCoverOddPeriod.rowCoefficients, signedAxisScore, apply_ite] using
          score _ (mem_image_of_mem _ hS)⟩
    · rintro ⟨hb, hbox, score⟩
      refine ⟨hb, hbox, fun σ hσ => ?_⟩
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hσ
      simpa [ArbitraryCoverOddPeriod.rowCoefficients, signedAxisScore, apply_ite] using score S hS
  have score_bound (x : Fin k → ℝ) (box : ∀ i, 0 ≤ x i ∧ x i ≤ (r : ℝ)) (S : Finset (Fin k)) :
      |signedAxisScore S x| ≤ (H : ℝ) := by
    unfold signedAxisScore
    calc
      _ ≤ ∑ i : Fin k, |(if i ∈ S then 1 else -1) * x i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin k, (r : ℝ) := by
        apply sum_le_sum
        intro i _
        by_cases member : i ∈ S
        · simpa [member, abs_of_nonneg (box i).1] using (box i).2
        · simpa [member, abs_of_nonneg (box i).1] using (box i).2
      _ = _ := by simp [H]
  let baseline (p : Option (Fin k)) : ℝ := p.elim (-(H : ℝ)) (fun _ => (r % 2 : ℕ))
  have rlo : ((r % 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.mod_le r 2
  have Hlt : (H : ℝ) < (B : ℝ) := by simp [B]
  have minimal : baseline ∈ space :=
    (convert baseline).mpr ⟨by simpa [baseline] using Hlt.le, fun _ => ⟨le_rfl, rlo⟩,
      fun S _ => (abs_le.mp (score_bound _ (fun _ => ⟨by positivity, rlo⟩) S)).1⟩
  obtain ⟨x, extreme, optimal⟩ :=
    max_coordinate_extremePoint (scoreMatrix A) (axisRhs A B r) none
      (axis_polytope_compact A B r) ⟨baseline, minimal⟩
  have opt := (convert x).mp (extremePoints_subset extreme)
  have low : -(H : ℝ) ≤ x none := optimal baseline minimal
  have high : x none ≤ (H : ℝ) :=
    (opt.2.2 _ (rows 0).property).trans
      (abs_le.mp (score_bound _ (fun i => ⟨by linarith [(opt.2.1 i).1], (opt.2.1 i).2⟩)
        (rows 0).val)).2
  have strict : |x none| < (B : ℝ) := abs_lt.mpr ⟨by linarith, high.trans_lt Hlt⟩
  have signs : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro σ member i
    obtain ⟨S, _, rfl⟩ := mem_image.mp member
    by_cases hi : i ∈ S <;> simp [ArbitraryCoverOddPeriod.rowCoefficients, hi]
  have rhs_eq : axisRhs A B r = integerBoxScoreRhs A (fun _ => (r % 2 : ℕ))
      (fun _ => (r : ℤ)) B := by
    funext row
    rcases row with ⟨b, c⟩ | s
    · cases b <;> cases c <;> rfl
    · rfl
  rw [rhs_eq] at extreme
  obtain ⟨v, scaled⟩ := interior_score_vertex_lcm_clears A signs _ _ B x extreme (by exact_mod_cast strict)
  refine ⟨fun i => x (some i), x none, fun i => v (some i), opt.2.1, opt.2.2, ?_,
    fun i => by simpa [halfPeriod, dimensionDenominatorBound] using scaled (some i)⟩
  constructor
  · exact (real_score_iff_axis_labels M r rows complete _).mpr ⟨_, opt.2⟩
  · intro z feasible
    by_cases low : z ≤ -(H : ℝ)
    · exact low.trans (optimal baseline minimal)
    obtain ⟨y, fit, score⟩ := (real_score_iff_axis_labels M r rows complete _).mp feasible
    have hi : z ≤ (H : ℝ) :=
      (score _ (rows 0).property).trans ((abs_le.mp (score_bound y
        (fun i => ⟨(by positivity : (0:ℝ) ≤ ((r % 2 : ℕ) : ℝ)).trans (fit i).1, (fit i).2⟩)
          (rows 0).val)).2)
    let Y (i : Option (Fin k)) : ℝ := i.elim z y
    have lowerB : -(B : ℝ) ≤ z := (neg_le_neg Hlt.le).trans (le_of_not_ge low)
    exact optimal Y ((convert Y).mpr ⟨abs_le.mpr ⟨lowerB, hi.trans Hlt.le⟩, fit, score⟩)



open private ArbitraryCoverOddPeriod.signed_add ArbitraryCoverOddPeriod.signed_smul
  ArbitraryCoverOddPeriod.signed_cast from
  D5.S3.Combinatorics.Polycubes.GroupedRounding.ArbitraryCoverOddPeriod

private theorem floored_real_threshold_iff_scaled {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (n : ℕ) (t : ℤ) :
    t ≤ ⌊sSup (realScores M (2 * n + 1) rows)⌋ ↔
      ∃ v : Fin k → ℕ, (∀ i, v i ≤ 2 * halfPeriod k * n) ∧
        ∀ S ∈ M, (halfPeriod k : ℤ) * (t - signedAxisScore S (fun _ => (1 : ℤ))) ≤
          signedAxisScore S (fun i => (v i : ℤ)) := by
  let q := halfPeriod k
  let r := 2 * n + 1
  have qpos : (0 : ℝ) < (q : ℝ) := by
    exact_mod_cast (show 0 < q from divisor_lcm_pos (dimensionDenominatorBound k))
  have odd : r % 2 = 1 := by dsimp [r]; omega
  obtain ⟨x, best, scaled, box, scores, optimum, exactScale⟩ := rational_axis_optimum M rows complete r
  have low (i : Fin k) : (1 : ℝ) ≤ x i := by simpa only [odd, Nat.cast_one] using (box i).1
  change t ≤ ⌊sSup (realScores M r rows)⌋ ↔ _
  rw [optimum.csSup_eq]
  constructor
  · intro bound
    let v (i : Fin k) := (scaled i - (q : ℤ)).toNat
    have nz (i : Fin k) : 0 ≤ scaled i - (q : ℤ) := by
      have le := mul_le_mul_of_nonneg_left (low i) qpos.le
      rw [mul_one, exactScale i] at le
      exact sub_nonneg.mpr (by exact_mod_cast le)
    have value (i : Fin k) : (v i : ℝ) = (q : ℝ) * x i - q := by
      have eq := Int.toNat_of_nonneg (nz i)
      change (v i : ℤ) = _ at eq
      exact_mod_cast (show ((v i : ℤ) : ℝ) = (q : ℝ) * x i - q from by
        rw [eq, Int.cast_sub, Int.cast_natCast, exactScale i])
    refine ⟨v, ?_, ?_⟩
    · intro i
      have upper : (v i : ℝ) ≤ (2 * (q : ℝ) * n) := by
        rw [value]
        have high := mul_le_mul_of_nonneg_left (box i).2 qpos.le
        simp only [r, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at high
        linarith
      exact_mod_cast upper
    · intro S hS
      have th := (Int.le_floor.mp bound).trans (scores S hS)
      have le := mul_le_mul_of_nonneg_left th qpos.le
      rw [← ArbitraryCoverOddPeriod.signed_smul] at le
      have scale_eq : (fun i => (q : ℝ) * x i) = (fun _ => (q : ℝ)) + (fun i => (v i : ℝ)) := by
        funext i
        simp only [Pi.add_apply, value]
        ring
      rw [scale_eq, ArbitraryCoverOddPeriod.signed_add,
        show (fun _ : Fin k => (q : ℝ)) = (fun _ => (q : ℝ) * 1) by simp,
        ArbitraryCoverOddPeriod.signed_smul] at le
      have h : (q : ℝ) * ((t : ℝ) - signedAxisScore S (fun _ => (1 : ℝ))) ≤
          signedAxisScore S (fun i => (v i : ℝ)) := by
        rw [mul_sub]
        exact sub_le_iff_le_add.mpr (le.trans_eq (add_comm _ _))
      have signed_one := ArbitraryCoverOddPeriod.signed_cast S (fun _ => (1 : ℤ))
      have signed_v := ArbitraryCoverOddPeriod.signed_cast S (fun i => (v i : ℤ))
      simp only [Int.cast_one, Int.cast_natCast] at signed_one signed_v
      rw [← signed_one, ← signed_v] at h
      exact_mod_cast h
  · rintro ⟨v, boxV, scoreV⟩
    let y (i : Fin k) := (1 : ℝ) + (v i : ℝ) / q
    have fit (i : Fin k) : ((r % 2 : ℕ) : ℝ) ≤ y i ∧ y i ≤ (r : ℝ) := by
      have upper : (v i : ℝ) ≤ 2 * (q : ℝ) * n := by exact_mod_cast boxV i
      have scaledUpper : (v i : ℝ) / q ≤ 2 * (n : ℝ) := (div_le_iff₀ qpos).mpr (by
        simpa only [mul_right_comm] using upper)
      simp only [odd, Nat.cast_one, r, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      exact ⟨le_add_of_nonneg_right (div_nonneg (by positivity) qpos.le), by dsimp [y]; linarith⟩
    apply Int.le_floor.mpr
    apply optimum.2
    refine (real_score_iff_axis_labels M r rows complete _).mpr ⟨y, fit, fun S hS => ?_⟩
    have int := scoreV S hS
    have cast : (q : ℝ) * ((t : ℝ) - ((signedAxisScore S (fun _ => (1 : ℤ)) : ℤ) : ℝ)) ≤
        ((signedAxisScore S (fun i => (v i : ℤ)) : ℤ) : ℝ) := by exact_mod_cast int
    rw [ArbitraryCoverOddPeriod.signed_cast, ArbitraryCoverOddPeriod.signed_cast] at cast
    have compare : (t : ℝ) - signedAxisScore S (fun _ => ((1 : ℤ) : ℝ)) ≤
        signedAxisScore S (fun i => ((v i : ℤ) : ℝ)) / q := by
      rw [le_div_iff₀ qpos, mul_comm]
      exact cast
    have y_eq : y = (fun _ => (1 : ℝ)) + (fun i => (q : ℝ)⁻¹ * (v i : ℝ)) := by
      funext i
      simp only [y, Pi.add_apply, div_eq_mul_inv, mul_comm]
    rw [y_eq, ArbitraryCoverOddPeriod.signed_add, ArbitraryCoverOddPeriod.signed_smul]
    simpa only [Int.cast_one, Int.cast_natCast, div_eq_mul_inv, mul_comm, add_comm] using
      (sub_le_iff_le_add.mp compare)



end D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
