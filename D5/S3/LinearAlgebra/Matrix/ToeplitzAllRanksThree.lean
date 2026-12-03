/- GID: D5/S3/LinearAlgebra/Matrix/ToeplitzAllRanksThree
   generality: I
   mirror-B: none(waiver:d5-only-integration-scope)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp ordinary Toeplitz factor count in dimension three is three for all, invertible, and singular complex matrices. -/

import D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo
import D5.S3.LinearAlgebra.Matrix.ToeplitzInvertibleThree
import Mathlib.Data.Nat.Find

/-!
# The sharp Toeplitz number in dimension three

This is the dimension-three specialization of García-Marco, Márquez-Corbella
and Seco, arXiv:2506.16432v1, Conjecture 5.3. The minimum is over positive
lengths, as in Proposition 3.1. The rank-one construction is from
Proposition 4.1 and the diagonal lower bound uses Theorem 3.2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open D5.S3.Quantum.Matrix.Toeplitz.FactorizationRefutation (IsOrdinaryToeplitz)

namespace ToeplitzAllRanksThree

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

/-- A positive length for an ordered product of ordinary Toeplitz matrices. -/
def HasToeplitzDecomposition (A : Mat3) (k : ℕ) : Prop :=
  0 < k ∧ ∃ F : Fin k → Mat3, (∀ i, IsOrdinaryToeplitz (F i)) ∧ A = (List.ofFn F).prod

private lemma toeplitz_iff (M : Mat3) :
    IsOrdinaryToeplitz M ↔
      M 0 0 = M 1 1 ∧ M 0 1 = M 1 2 ∧ M 1 0 = M 2 1 ∧ M 1 1 = M 2 2 := by
  constructor
  · intro h
    exact ⟨h 0 0 (by decide) (by decide), h 0 1 (by decide) (by decide),
      h 1 0 (by decide) (by decide), h 1 1 (by decide) (by decide)⟩
  · rintro ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ i j hi hj
    fin_cases i <;> fin_cases j <;> first | contradiction | assumption

private lemma toeplitz_one : IsOrdinaryToeplitz (1 : Mat3) :=
  (toeplitz_iff _).mpr (by simp)

private lemma toeplitz_literal (a b c d e : ℂ) :
    IsOrdinaryToeplitz !![a, b, c; d, a, b; e, d, a] :=
  (toeplitz_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩

private lemma toeplitz_coordinates (A : Mat3) (h : IsOrdinaryToeplitz A) :
    A = !![A 0 0, A 0 1, A 0 2; A 1 0, A 0 0, A 0 1; A 2 0, A 1 0, A 0 0] := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := (toeplitz_iff _).mp h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← h₁₁, ← h₀₀, ← h₀₁, ← h₁₀]

private lemma zero_of_rank_zero (A : Mat3) (h : A.rank = 0) : A = 0 := by
  let W := Submodule.span ℂ (Set.range A.row)
  have hdim : Module.finrank ℂ W = 0 := A.rank_eq_finrank_span_row ▸ h
  have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdim
  ext i j
  have hrow : A.row i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  rw [hbot, Submodule.mem_bot] at hrow
  exact congrFun hrow j

private lemma rank_one_product (A : Mat3) (h : A.rank = 1) :
    ∃ L T R : Mat3, IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz T ∧
      IsOrdinaryToeplitz R ∧ A = L * T * R := by
  let W := Submodule.span ℂ (Set.range A.row)
  have hdim : Module.finrank ℂ W = 1 := A.rank_eq_finrank_span_row ▸ h
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hdim
  have hrow (i : Fin 3) : ∃ c : ℂ, c • v = (⟨A.row i,
      Submodule.subset_span (Set.mem_range_self i)⟩ : W) := hv _
  choose u hu using hrow
  let w : Fin 3 → ℂ := v
  have he (i j : Fin 3) : A i j = u i * w j :=
    (congrArg (fun r : W => r.val j) (hu i)).symm
  refine ⟨!![u 0, 0, 0; u 1, u 0, 0; u 2, u 1, u 0],
    !![0, 0, 1; 0, 0, 0; 0, 0, 0], !![w 2, 0, 0; w 1, w 2, 0; w 0, w 1, w 2],
    toeplitz_literal (u 0) 0 0 (u 1) (u 2), toeplitz_literal 0 0 1 0 0,
    toeplitz_literal (w 2) 0 0 (w 1) (w 0), ?_⟩
  ext i j
  rw [he]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma hasThree_of_product {A L T R : Mat3} (hL : IsOrdinaryToeplitz L)
    (hT : IsOrdinaryToeplitz T) (hR : IsOrdinaryToeplitz R) (hA : A = L * T * R) :
    HasToeplitzDecomposition A 3 := by
  let F : Fin 3 → Mat3 := ![L, T, R]
  refine ⟨by decide, F, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hL
    · exact hT
    · exact hR
  · simpa [F, List.ofFn_succ, Matrix.mul_assoc] using hA

/-- All invertible inputs admit three factors which are themselves invertible. -/
theorem invertible_three (A : Mat3) (hA : IsUnit A) :
    ∃ F : Fin 3 → Mat3, (∀ i, IsOrdinaryToeplitz (F i)) ∧
      (∀ i, IsUnit (F i)) ∧ A = (List.ofFn F).prod := by
  have hRank : A.rank = 3 := by
    simpa using Matrix.mulVec_surjective_iff_rank_eq_card.mp
      (Matrix.mulVec_surjective_iff_isUnit.mpr hA)
  exact ToeplitzInvertibleThree.exists_ordered_toeplitz_product A hRank

/-- Every complex matrix of size three has an ordinary Toeplitz decomposition of length three. -/
theorem all_three (A : Mat3) : HasToeplitzDecomposition A 3 := by
  have hr : A.rank ≤ 3 := A.rank_le_width
  have hc : A.rank = 0 ∨ A.rank = 1 ∨ A.rank = 2 ∨ A.rank = 3 := by omega
  rcases hc with h | h | h | h
  · rw [zero_of_rank_zero A h]
    exact hasThree_of_product ((toeplitz_iff (0 : Mat3)).mpr (by simp))
      toeplitz_one toeplitz_one (by simp)
  · obtain ⟨L, T, R, hL, hT, hR, he⟩ := rank_one_product A h
    exact hasThree_of_product hL hT hR he
  · obtain ⟨L, T, R, hL, hT, hR, he⟩ :=
      D5.S3.LinearAlgebra.Matrix.ToeplitzRankTwo.exists_toeplitz_factorization A h
    exact hasThree_of_product hL hT hR he
  · obtain ⟨F, hF, -, he⟩ := ToeplitzInvertibleThree.exists_ordered_toeplitz_product A h
    exact ⟨by decide, F, hF, he⟩

/-- The original Toeplitz number is the least positive factor count. -/
noncomputable def toeplitzNumber (A : Mat3) : ℕ := by
  classical
  exact Nat.find (show ∃ k, HasToeplitzDecomposition A k from ⟨3, all_three A⟩)

theorem toeplitzNumber_spec (A : Mat3) :
    HasToeplitzDecomposition A (toeplitzNumber A) ∧
      ∀ k, HasToeplitzDecomposition A k → toeplitzNumber A ≤ k := by
  classical
  exact ⟨Nat.find_spec _, fun _ hk => Nat.find_min' _ hk⟩

private lemma no_two_diagonal (d e f : ℂ)
    (hne : e * (d - e) * (f - d) * (f - e) ≠ 0) :
    ¬ ∃ L R : Mat3, IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz R ∧
      L * R = diagonal ![d, e, f] := by
  rintro ⟨L, R, hL, hR, h⟩
  let a₀ := L 2 0
  let a₁ := L 1 0
  let a₂ := L 0 0
  let a₃ := L 0 1
  let a₄ := L 0 2
  let b₀ := R 2 0
  let b₁ := R 1 0
  let b₂ := R 0 0
  let b₃ := R 0 1
  let b₄ := R 0 2
  have heq : !![a₂, a₃, a₄; a₁, a₂, a₃; a₀, a₁, a₂] *
      !![b₂, b₃, b₄; b₁, b₂, b₃; b₀, b₁, b₂] = diagonal ![d, e, f] :=
    (congrArg₂ (· * ·) (toeplitz_coordinates L hL) (toeplitz_coordinates R hR)).symm.trans h
  have hEntry (i j : Fin 3) := congrArg (fun M : Mat3 => M i j) heq
  have p₁ : a₂ * b₂ + a₃ * b₁ + a₄ * b₀ - d = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sub_eq_zero] using hEntry 0 0
  have p₂ : a₂ * b₃ + a₃ * b₂ + a₄ * b₁ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using hEntry 0 1
  have p₃ : a₂ * b₄ + a₃ * b₃ + a₄ * b₂ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using hEntry 0 2
  have p₄ : a₁ * b₂ + a₂ * b₁ + a₃ * b₀ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using hEntry 1 0
  have p₅ : a₁ * b₃ + a₂ * b₂ + a₃ * b₁ - e = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sub_eq_zero] using hEntry 1 1
  have p₆ : a₁ * b₄ + a₂ * b₃ + a₃ * b₂ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using hEntry 1 2
  have p₇ : a₀ * b₂ + a₁ * b₁ + a₂ * b₀ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using hEntry 2 0
  have p₈ : a₀ * b₃ + a₁ * b₂ + a₂ * b₁ = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using hEntry 2 1
  have p₉ : a₀ * b₄ + a₁ * b₃ + a₂ * b₂ - f = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sub_eq_zero] using hEntry 2 2
  apply hne
  -- The nine coefficients are those of Theorem 3.2 in row-major order.
  linear_combination
    ((f - e) * (a₂ * b₂ * (d - e) + a₃ * b₁ * (d - f))) * p₁ +
    (a₃ * b₀ * (d - f) * (e - f)) * p₂ +
    (a₂ * b₀ * (d - e) * (e - f)) * p₃ +
    (a₁ * b₄ * (d - f) * (d - e) - a₂ * b₃ * (d - e) * (e - f) + a₃ * b₂ * (d - f) * (d + f - 2 * e)) * p₄ +
    ((d - f) * (a₁ * b₃ * (e - d) + a₃ * b₁ * (e - f) + (f - e) * (d - e))) * p₅ +
    ((d - e) * (a₂ * b₁ * (e - f) + a₃ * b₀ * (f - d))) * p₆ +
    (a₂ * b₄ * (d - e) * (f - e) + a₃ * b₃ * (d - f) * (d + f - 2 * e)) * p₇ +
    ((f - d) * (a₁ * b₄ * (d - e) + a₃ * b₂ * (d + f - 2 * e))) * p₈ +
    ((d - e) * (a₁ * b₃ * (d - f) + a₂ * b₂ * (e - f))) * p₉

private lemma number_eq_three_of_no_two (A : Mat3)
    (h : ¬ ∃ L R : Mat3, IsOrdinaryToeplitz L ∧ IsOrdinaryToeplitz R ∧ L * R = A) :
    toeplitzNumber A = 3 := by
  have hle := (toeplitzNumber_spec A).2 3 (all_three A)
  have hd := (toeplitzNumber_spec A).1
  have hpos := hd.1
  rcases (show toeplitzNumber A = 1 ∨ toeplitzNumber A = 2 ∨ toeplitzNumber A = 3 by omega)
    with hk | hk | hk
  · rw [hk] at hd
    obtain ⟨-, F, hF, he⟩ := hd
    exact False.elim (h ⟨F 0, 1, hF 0, toeplitz_one,
      by simpa [List.ofFn_succ] using he.symm⟩)
  · rw [hk] at hd
    obtain ⟨-, F, hF, he⟩ := hd
    exact False.elim (h ⟨F 0, F 1, hF 0, hF 1,
      by simpa [List.ofFn_succ] using he.symm⟩)
  · exact hk

/-- The lower bound is attained by an invertible matrix. -/
theorem invertible_witness :
    IsUnit (diagonal (![1, 2, 3] : Fin 3 → ℂ)) ∧
      toeplitzNumber (diagonal (![1, 2, 3] : Fin 3 → ℂ)) = 3 := by
  refine ⟨?_, number_eq_three_of_no_two _ (no_two_diagonal 1 2 3 (by norm_num))⟩
  norm_num [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal, Fin.prod_univ_three]

/-- The lower bound is also attained by a rank-two singular matrix. -/
theorem rank_two_witness :
    (diagonal (![0, 1, 2] : Fin 3 → ℂ)).rank = 2 ∧
      ¬ IsUnit (diagonal (![0, 1, 2] : Fin 3 → ℂ)) ∧
      toeplitzNumber (diagonal (![0, 1, 2] : Fin 3 → ℂ)) = 3 := by
  refine ⟨?_, ?_, number_eq_three_of_no_two _ (no_two_diagonal 0 1 2 (by norm_num))⟩
  · rw [Matrix.rank_diagonal]
    rw [Fintype.card_subtype]
    have hs : Finset.filter (fun i => (![0, 1, 2] : Fin 3 → ℂ) i ≠ 0) Finset.univ =
        ({1, 2} : Finset (Fin 3)) := by
      ext i
      fin_cases i <;> norm_num
    rw [hs]
    decide
  · simp [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_three]

/-- The maxima of the Toeplitz number over all, invertible, and singular inputs are three. -/
theorem sharp_factor_count :
    IsGreatest (Set.range toeplitzNumber) 3 ∧
    IsGreatest (toeplitzNumber '' {A : Mat3 | IsUnit A}) 3 ∧
    IsGreatest (toeplitzNumber '' {A : Mat3 | ¬ IsUnit A}) 3 := by
  have hupper (A : Mat3) : toeplitzNumber A ≤ 3 :=
    (toeplitzNumber_spec A).2 3 (all_three A)
  refine ⟨⟨⟨_, invertible_witness.2⟩, ?_⟩,
    ⟨⟨_, invertible_witness.1, invertible_witness.2⟩, ?_⟩,
    ⟨⟨_, rank_two_witness.2.1, rank_two_witness.2.2⟩, ?_⟩⟩
  · rintro _ ⟨A, rfl⟩
    exact hupper A
  · rintro _ ⟨A, -, rfl⟩
    exact hupper A
  · rintro _ ⟨A, -, rfl⟩
    exact hupper A

end ToeplitzAllRanksThree
