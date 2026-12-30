/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/UnitScoreOptimization
   generality: I
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shared score-polytope geometry and normalization of scaled optima. -/
import D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset

/-! Compact score polytopes and integer witnesses from an optimal unit-box point. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.UnitScoreOptimization

open Matrix Finset Set
open scoped Matrix Nat
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open FourAxisOddRadiusOnset

def integerBoxScoreRhs {I : Type*} (A : Finset (I → ℤ))
    (L U : I → ℤ) (B : ℤ) : ScoreConstraint A → ℤ
  | .inl (_, none) => B
  | .inl (true, some j) => U j
  | .inl (false, some j) => -L j
  | .inr _ => 0

theorem boxed_score_constraints {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (L U : I → ℤ) (B : ℤ) (x : Option I → ℝ) :
    x ∈ halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B) ↔
      |x none| ≤ (B : ℝ) ∧ (∀ i, (L i : ℝ) ≤ x (some i) ∧ x (some i) ≤ (U i : ℝ)) ∧
      ∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i) := by
  let M := (scoreMatrix A).map (Int.castRingHom ℝ)
  have box (s : Bool) (i : Option I) :
      (M *ᵥ x) (.inl (s,i)) = if s then x i else -x i := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct]
  have row (σ : ↥A) : (M *ᵥ x) (.inr σ) = x none - ∑ i, (σ.val i : ℝ) * x (some i) := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option,
      Finset.sum_neg_distrib, sub_eq_add_neg, neg_mul]
  change (∀ j, (M *ᵥ x) j ≤ (integerBoxScoreRhs A L U B j : ℝ)) ↔ _
  constructor
  · intro h
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, fun σ hσ => ?_⟩
    · have lower := h (.inl (false, none))
      rw [box] at lower
      simpa [integerBoxScoreRhs] using neg_le_neg lower
    · simpa [box, integerBoxScoreRhs] using h (.inl (true, none))
    · have lower := h (.inl (false, some i))
      rw [box] at lower
      simpa [integerBoxScoreRhs] using neg_le_neg lower
    · simpa [box, integerBoxScoreRhs] using h (.inl (true, some i))
    · simpa [row, integerBoxScoreRhs, sub_nonpos] using h (.inr ⟨σ, hσ⟩)
  · rintro ⟨obj, enter, below⟩ (⟨s, i⟩ | σ)
    · rw [box]
      obtain ⟨lo, hi⟩ := abs_le.mp obj
      cases s with
      | false =>
        cases i with
        | none => simpa [integerBoxScoreRhs] using neg_le_neg lo
        | some i => simpa [integerBoxScoreRhs] using neg_le_neg (enter i).1
      | true =>
        cases i with
        | none => simpa [integerBoxScoreRhs] using hi
        | some i => simpa [integerBoxScoreRhs] using (enter i).2
    · simpa [row, integerBoxScoreRhs, sub_nonpos] using below σ.val σ.property

theorem halfspaces_compact_of_box {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) (b : m → ℤ) (lo hi : n → ℝ)
    (inside : halfspaces A b ⊆ Set.Icc lo hi) : IsCompact (halfspaces A b) := by
  let normals (i : m) := (LinearMap.proj i).comp (A.map (Int.castRingHom ℝ)).mulVecLin
  have eq : halfspaces A b = ⋂ i, {x | normals i x ≤ (b i : ℝ)} := by
    ext x
    simp [halfspaces, normals]
  have closed : IsClosed (halfspaces A b) := by
    rw [eq]
    exact isClosed_iInter fun i =>
      isClosed_le (LinearMap.continuous_of_finiteDimensional (normals i)) continuous_const
  exact isCompact_Icc.of_isClosed_subset closed inside

theorem boxed_score_polytope_compact {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset (I → ℤ)) (L U : I → ℤ) (B : ℤ) :
    IsCompact (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)) := by
  apply halfspaces_compact_of_box _ _ (fun i => i.elim (-(B : ℝ)) fun j => L j)
    (fun i => i.elim (B : ℝ) fun j => U j)
  intro x hx
  obtain ⟨hobj, hbox, _⟩ := (boxed_score_constraints A L U B x).mp hx
  exact ⟨fun i => i.casesOn (abs_le.mp hobj).1 fun j => (hbox j).1,
    fun i => i.casesOn (abs_le.mp hobj).2 fun j => (hbox j).2⟩

theorem scaled_unit_box_witness {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) (B q : ℕ) (space : Set (Option I → ℝ))
    (hB : Fintype.card I ≤ B) (positive : 0 < q)
    (constraints : ∀ x, x ∈ space ↔
      |x none| ≤ (B : ℝ) ∧ (∀ i, 0 ≤ x (some i) ∧ x (some i) ≤ 1) ∧
      ∀ σ ∈ A, x none ≤ ∑ i, (σ i : ℝ) * x (some i))
    (x : Option I → ℝ) (mem : x ∈ space) (optimum : ∀ y ∈ space, y none ≤ x none)
    (v : Option I → ℤ) (integer : ∀ i, (q : ℝ) * x i = (v i : ℝ)) :
    0 ≤ v none ∧ (∀ i, 0 ≤ v (some i) ∧ v (some i) ≤ (q : ℤ)) ∧
      (∀ σ ∈ A, v none ≤ ∑ i, σ i * v (some i)) ∧
      (∀ (n : ℕ) (y : I → ℝ) (z : ℝ),
        (∀ i, 0 ≤ y i ∧ y i ≤ (n : ℝ)) →
        (∀ σ ∈ A, z ≤ ∑ i, (σ i : ℝ) * y i) →
        z ≤ n * Fintype.card I → (q : ℝ) * z ≤ n * (v none : ℝ)) := by
  have h := (constraints x).mp mem
  have qpos : 0 < (q : ℝ) := by exact_mod_cast positive
  have s0 : 0 ≤ x none := optimum 0 ((constraints 0).mpr (by simp))
  have scaledNonnegative : 0 ≤ (v none : ℝ) := by rw [← integer]; positivity
  refine ⟨by exact_mod_cast scaledNonnegative, ?_, ?_, ?_⟩
  · intro i
    constructor
    · have lower := mul_nonneg qpos.le (h.2.1 i).1
      rw [integer] at lower
      exact_mod_cast lower
    · have upper := mul_le_mul_of_nonneg_left (h.2.1 i).2 qpos.le
      rw [integer, mul_one] at upper
      exact_mod_cast upper
  · intro σ hσ
    have le := mul_le_mul_of_nonneg_left (h.2.2 σ hσ) qpos.le
    rw [integer, Finset.mul_sum] at le
    have coeff (i : I) : (q : ℝ) * ((σ i : ℝ) * x (some i)) = (σ i : ℝ) * v (some i) := by
      rw [mul_left_comm, integer]
    simp only [coeff] at le
    exact_mod_cast le
  · intro n y z box rows upper
    by_cases hz : z ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos qpos.le hz).trans
        (mul_nonneg (by positivity) scaledNonnegative)
    · have hn : 0 < (n : ℝ) := by
        by_contra! hzero
        have : n = 0 := by exact_mod_cast (le_antisymm hzero (by positivity) : (n : ℝ) = 0)
        simp_all
      let Y : Option I → ℝ := fun i => i.elim (z / n) (fun a => y a / n)
      have admissible : Y ∈ space := by
        apply (constraints Y).mpr
        refine ⟨?_, fun i => ?_, fun σ hσ => ?_⟩
        · change |z / (n : ℝ)| ≤ (B : ℝ)
          rw [abs_of_nonneg (div_nonneg (le_of_not_ge hz) hn.le), div_le_iff₀ hn]
          rw [mul_comm (B : ℝ)]
          exact upper.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) hn.le)
        · refine ⟨div_nonneg (box i).1 hn.le, ?_⟩
          change y i / (n : ℝ) ≤ 1
          rw [div_le_iff₀ hn, one_mul]
          exact (box i).2
        · change z / (n : ℝ) ≤ ∑ i, (σ i : ℝ) * (y i / (n : ℝ))
          simpa [Finset.sum_div, mul_div_assoc] using div_le_div_of_nonneg_right (rows σ hσ) hn.le
      have opt : z ≤ x none * n := (div_le_iff₀ hn).mp (optimum Y admissible)
      calc
        (q : ℝ) * z ≤ (q : ℝ) * (x none * n) := mul_le_mul_of_nonneg_left opt qpos.le
        _ = (n : ℝ) * v none := by rw [← mul_assoc, integer, mul_comm]

theorem signed_row_image_iff {k : ℕ} {R : Type*} [Ring R] [LE R]
    (M : Finset (Finset (Fin k))) (x : Fin k → R) (z : R) :
    (∀ σ ∈ M.image (fun S i => if i ∈ S then (1 : ℤ) else -1),
      z ≤ ∑ i, (σ i : R) * x i) ↔ ∀ S ∈ M, z ≤ signedAxisScore S x := by
  constructor
  · intro score S hS
    simpa [signedAxisScore, apply_ite] using score _ (mem_image_of_mem _ hS)
  · intro score σ hσ
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hσ
    simpa [signedAxisScore, apply_ite] using score S hS

theorem abs_signed_axis_score_le {k : ℕ} (x : Fin k → ℝ) (r : ℝ)
    (box : ∀ i, 0 ≤ x i ∧ x i ≤ r) (S : Finset (Fin k)) :
    |signedAxisScore S x| ≤ (k : ℝ) * r := by
  unfold signedAxisScore
  calc
    _ ≤ ∑ i : Fin k, |(if i ∈ S then 1 else -1) * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, r := by
      apply sum_le_sum
      intro i _
      by_cases member : i ∈ S <;> simpa [member, abs_of_nonneg (box i).1] using (box i).2
    _ = _ := by simp

end D5.S3.Combinatorics.Polycubes.GroupedRounding.UnitScoreOptimization
