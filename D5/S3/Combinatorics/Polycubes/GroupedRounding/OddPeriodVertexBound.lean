/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddPeriodVertexBound
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed score vertices admit dimension-only denominators. -/
import D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UnitScoreOptimization
import D5.S3.Observer.Separation.FixedSkeletonWeightedInclusion.RowCertificates

/-! Denominator bounds for signed score polytopes. -/

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodVertexBound

open Matrix Finset Set
open scoped Matrix Nat

open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Observer.Separation.FixedSkeletonWeightedInclusion.RowCertificates
  (active_constraint_kernel_zero)
open D5.S3.LinearAlgebra.Matrix.BinaryMinorDenominators

/-- A common scale clearing the bounded vertex denominators in dimension `k`. -/
def halfPeriod (k : ℕ) : ℕ := divisorLcm (dimensionDenominatorBound k)

private theorem tight_rows_kernel {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℤ) (b : m → ℤ) (x v : n → ℝ)
    (hx : x ∈ (halfspaces M b).extremePoints ℝ)
    (kernel : ∀ i, (M.map (Int.castRingHom ℝ) *ᵥ x) i = (b i : ℝ) →
      (M.map (Int.castRingHom ℝ) *ᵥ v) i = 0) : v = 0 := by
  let normals (i : m) := (LinearMap.proj i).comp (M.map (Int.castRingHom ℝ)).mulVecLin
  exact active_constraint_kernel_zero normals (fun i => (b i : ℝ)) x hx v kernel


open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity.RationalShift

open UnitScoreOptimization (integerBoxScoreRhs)

private theorem free_labels_and_score_determined_by_tight_rows {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ)) (L U : I → ℤ) (B : ℤ)
    (x : Option I → ℝ) (extreme : x ∈
      (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ))
    (v : I → ℝ) (s : ℝ)
    (fixed : ∀ i, x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ) → v i = 0)
    (tight : ∀ σ ∈ A, x none = ∑ i, (σ i : ℝ) * x (some i) →
      s = ∑ i, (σ i : ℝ) * v i) :
    v = 0 ∧ s = 0 := by
  let move : Option I → ℝ := fun j => j.elim s v
  let M := (scoreMatrix A).map (Int.castRingHom ℝ)
  have box (sign : Bool) (coord : Option I) (w : Option I → ℝ) :
      (M *ᵥ w) (.inl (sign, coord)) = if sign then w coord else -w coord := by
    cases sign <;> simp [M, scoreMatrix, Matrix.mulVec, dotProduct]
  have score (σ : ↥A) (w : Option I → ℝ) :
      (M *ᵥ w) (.inr σ) = w none - ∑ j, (σ.val j : ℝ) * w (some j) := by
    simp [M, scoreMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option,
      Finset.sum_neg_distrib, neg_mul, sub_eq_add_neg]
  have zero : move = 0 := tight_rows_kernel _ _ x move extreme (by
    intro row h
    change (M *ᵥ x) row = (integerBoxScoreRhs A L U B row : ℝ) at h
    change (M *ᵥ move) row = 0
    rcases row with ⟨sign, coord⟩ | σ
    · rw [box] at h ⊢
      cases coord with
      | none =>
        obtain ⟨lo, hi⟩ := abs_lt.mp interior
        cases sign <;> simp [integerBoxScoreRhs] at h <;> linarith
      | some j =>
        cases sign
        · have lower : x (some j) = (L j : ℝ) := by
            simpa [integerBoxScoreRhs] using h
          simp [move, fixed j (Or.inl lower)]
        · have upper : x (some j) = (U j : ℝ) := by
            simpa [integerBoxScoreRhs] using h
          simp [move, fixed j (Or.inr upper)]
    · rw [score] at h ⊢
      have active : x none = ∑ j, (σ.val j : ℝ) * x (some j) := by
        apply sub_eq_zero.mp
        simpa [integerBoxScoreRhs] using h
      change s - ∑ j, (σ.val j : ℝ) * v j = 0
      exact sub_eq_zero.mpr (tight _ σ.property active))
  exact ⟨funext fun i => congrFun zero (some i), congrFun zero none⟩


private theorem exists_tight_score_row_at_interior_objective_vertex {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ)) (L U : I → ℤ) (B : ℤ)
    (x : Option I → ℝ) (extreme : x ∈
      (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) :
    ∃ σ ∈ A, x none = ∑ i, (σ i : ℝ) * x (some i) := by
  by_contra noneTight
  have impossible := free_labels_and_score_determined_by_tight_rows A L U B x extreme
    interior 0 1 (fun _ _ => rfl) (fun σ member eq => (noneTight ⟨σ, member, eq⟩).elim)
  exact one_ne_zero impossible.2


private theorem vertex_lcm_clears_with_free_bound {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ))
    (sign : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1)
    (L U : I → ℤ) (B : ℤ) (x : Option I → ℝ)
    (extreme : x ∈ (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) (d N : ℕ)
    (free_bound : Fintype.card {i // ¬(x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ))} ≤ d)
    (cap : ∀ a ≤ d, ∀ M : Matrix (Fin a) (Fin a) ℤ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → M.det.natAbs ≤ N) :
    ∃ z : Option I → ℤ, ∀ j, (divisorLcm N : ℝ) * x j = z j := by
  classical
  let free (i : I) := ¬(x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ))
  let Free := {i // free i}
  let Fixed := {i // ¬ free i}
  let fixedLabel (i : I) : ℤ := if x (some i) = (L i : ℝ) then L i else U i
  have label_eq (i : I) (hi : ¬ free i) : x (some i) = (fixedLabel i : ℝ) := by
    have ends : x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ) := not_not.mp hi
    rcases ends with left | right
    · simp [fixedLabel, left]
    · by_cases left : x (some i) = (L i : ℝ)
      · simp [fixedLabel, left]
      · simp [fixedLabel, right]
  have split (f : I → ℝ) :
      (∑ i : Free, f i.val) + (∑ i : Fixed, f i.val) = ∑ i, f i :=
    Fintype.sum_subtype_add_sum_subtype free f
  let Tight := {σ : ↥A // x none = ∑ i, (σ.val i : ℝ) * x (some i)}
  obtain ⟨refRow, hrefRow, hrefScore⟩ := exists_tight_score_row_at_interior_objective_vertex
    A L U B x extreme interior
  let ref : Tight := ⟨⟨refRow, hrefRow⟩, hrefScore⟩
  let coefficients : Matrix Tight Free ℤ := fun σ i => σ.val.val i.val
  let rhs (σ : Tight) : ℤ := -(∑ i : Fixed, σ.val.val i.val * fixedLabel i.val)
  let freeLabels (i : Free) := x (some i.val)
  have rows (σ : Tight) :
      (∑ i, (coefficients σ i : ℝ) * freeLabels i) - x none = (rhs σ : ℝ) := by
    have equality := σ.property
    rw [← split (fun i => (σ.val.val i : ℝ) * x (some i))] at equality
    have pinned :
        (∑ i : Fixed, (σ.val.val i.val : ℝ) * x (some i.val)) = -(rhs σ : ℝ) := by
      unfold rhs
      push_cast
      rw [neg_neg]
      exact Finset.sum_congr rfl fun i _ => by rw [label_eq i.val i.property]
    unfold coefficients freeLabels
    linarith only [equality, pinned]
  have parity (σ : Tight) : ∃ c : ℤ, rhs ref - rhs σ = 2 * c := by
    have coordinate (i : Fixed) : ∃ t : ℤ, σ.val.val i.val - ref.val.val i.val = 2 * t := by
      obtain ha | ha := sign _ σ.val.property i.val <;>
        obtain hb | hb := sign _ ref.val.property i.val
      · exact ⟨0, by rw [ha, hb]; norm_num⟩
      · exact ⟨1, by rw [ha, hb]; norm_num⟩
      · exact ⟨-1, by rw [ha, hb]; norm_num⟩
      · exact ⟨0, by rw [ha, hb]; norm_num⟩
    choose t ht using coordinate
    refine ⟨∑ i : Fixed, t i * fixedLabel i.val, ?_⟩
    unfold rhs
    rw [mul_sum]
    calc
      _ = ∑ i : Fixed, (σ.val.val i.val - ref.val.val i.val) * fixedLabel i.val := by
        simp only [sub_mul, sum_sub_distrib]
        ring
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [ht i, mul_assoc]
  have kernel (v : Free → ℝ) (s : ℝ)
      (null : ∀ σ, (∑ i, (coefficients σ i : ℝ) * v i) - s = 0) : v = 0 := by
    let extend (i : I) : ℝ := if hi : free i then v ⟨i, hi⟩ else 0
    have fixed (i : I) (endpoint : x (some i) = (L i : ℝ) ∨ x (some i) = (U i : ℝ)) :
        extend i = 0 := by
      have hn : ¬ free i := fun h => h endpoint
      exact dite_eq_right hn
    have tight (σ : I → ℤ) (member : σ ∈ A)
        (active : x none = ∑ i, (σ i : ℝ) * x (some i)) :
        s = ∑ i, (σ i : ℝ) * extend i := by
      let index : Tight := ⟨⟨σ, member⟩, active⟩
      have zero := sub_eq_zero.mp (null index)
      change (∑ i : Free, (σ i.val : ℝ) * v i) = s at zero
      rw [← split (fun i => (σ i : ℝ) * extend i)]
      have part₀ : (∑ i : Fixed, (σ i.val : ℝ) * extend i.val) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [show extend i.val = 0 from dite_eq_right i.property, mul_zero]
      rw [part₀, add_zero, ← zero]
      exact Finset.sum_congr rfl fun i _ => by rw [show extend i.val = v i from dite_eq_left i.property]
    have isolated := free_labels_and_score_determined_by_tight_rows A L U B x extreme
      interior extend s fixed tight
    funext i
    simpa [extend, i.property] using congrFun isolated.1 i.val
  obtain ⟨labels, labelIntegral, value, scoreIntegral⟩ :=
    signed_score_rows_lcm_clears_of_bound coefficients ref
      (fun σ i => sign _ σ.val.property i.val) rhs parity freeLabels (x none) rows kernel
      (cap (Fintype.card Free) free_bound)
  let Q := divisorLcm N
  refine ⟨fun j => j.elim value (fun i => if hi : free i then labels ⟨i, hi⟩
    else (Q : ℤ) * fixedLabel i), ?_⟩
  intro j
  cases j with
  | none => exact scoreIntegral
  | some i =>
    change (Q : ℝ) * x (some i) =
      ((if hi : free i then labels ⟨i, hi⟩ else (Q : ℤ) * fixedLabel i : ℤ) : ℝ)
    by_cases hi : free i
    · simpa only [dite_eq_left hi] using labelIntegral ⟨i, hi⟩
    · rw [dite_eq_right hi, label_eq i hi, Int.cast_mul, Int.cast_natCast]

private theorem det_le_dimension_bound {a d : ℕ} (small : a ≤ d)
    (M : Matrix (Fin a) (Fin a) ℤ) (binary : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M.det.natAbs ≤ dimensionDenominatorBound d := by
  have bound : M.det.natAbs ≤ binaryMinorBound a := by
    simpa only [Fintype.card_fin] using binary_det_natAbs_le M binary
  exact bound.trans (Finset.le_sup (f := binaryMinorBound)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le small)))


theorem interior_score_vertex_lcm_clears {I : Type*}
    [Fintype I] [DecidableEq I] (A : Finset (I → ℤ))
    (sign : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1)
    (L U : I → ℤ) (B : ℤ) (x : Option I → ℝ)
    (extreme : x ∈ (halfspaces (scoreMatrix A) (integerBoxScoreRhs A L U B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) :
    ∃ z : Option I → ℤ,
      ∀ j, (divisorLcm (dimensionDenominatorBound (Fintype.card I)) : ℝ) * x j = z j := by
  classical
  exact vertex_lcm_clears_with_free_bound A sign L U B x extreme interior _ _
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    (fun _ small => det_le_dimension_bound small)

theorem unit_box_vertex_lcm_clears_of_bound {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Finset (I → ℤ)) (sign : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1)
    (B : ℤ) (x : Option I → ℝ)
    (extreme : x ∈ (halfspaces (scoreMatrix A)
      (integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) {N : ℕ}
    (cap : ∀ a ≤ Fintype.card I - 1, ∀ M : Matrix (Fin a) (Fin a) ℤ,
      (∀ i j, M i j = 0 ∨ M i j = 1) → M.det.natAbs ≤ N) :
    ∃ z : Option I → ℤ,
      ∀ j, (divisorLcm N : ℝ) * x j = z j := by
  classical
  have fixed : ∃ i : I, x (some i) = (0 : ℤ) ∨ x (some i) = (1 : ℤ) := by
    by_contra absent
    have endpoints (i : I) (endpt : x (some i) = ((0 : ℤ) : ℝ) ∨
        x (some i) = ((1 : ℤ) : ℝ)) : x (some i) = 0 :=
      (absent ⟨i, endpt⟩).elim
    have zero := free_labels_and_score_determined_by_tight_rows A (fun _ => 0) (fun _ => 1)
      B x extreme interior (fun i => x (some i)) (x none) endpoints (fun _ _ eq => eq)
    let i : I := Classical.choice inferInstance
    exact absent ⟨i, Or.inl (by simpa using congrFun zero.1 i)⟩
  let Free := {i : I // ¬(x (some i) = ((0 : ℤ) : ℝ) ∨ x (some i) = ((1 : ℤ) : ℝ))}
  have fewer : Fintype.card Free < Fintype.card I := by
    apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
    intro onto
    obtain ⟨i, hi⟩ := fixed
    obtain ⟨j, equal⟩ := onto i
    have interiorLabel := j.property
    rw [equal] at interiorLabel
    exact interiorLabel hi
  exact vertex_lcm_clears_with_free_bound A sign _ _ B x extreme interior _ _
    (by change Fintype.card Free ≤ _; omega) cap

theorem unit_box_vertex_lcm_clears {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Finset (I → ℤ)) (sign : ∀ σ ∈ A, ∀ i, σ i = 1 ∨ σ i = -1)
    (B : ℤ) (x : Option I → ℝ)
    (extreme : x ∈ (halfspaces (scoreMatrix A)
      (integerBoxScoreRhs A (fun _ => 0) (fun _ => 1) B)).extremePoints ℝ)
    (interior : |x none| < (B : ℝ)) :
    ∃ z : Option I → ℤ,
      ∀ j, (halfPeriod (Fintype.card I - 1) : ℝ) * x j = z j :=
  unit_box_vertex_lcm_clears_of_bound A sign B x extreme interior
    (fun _ small => det_le_dimension_bound small)


end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPeriodVertexBound
