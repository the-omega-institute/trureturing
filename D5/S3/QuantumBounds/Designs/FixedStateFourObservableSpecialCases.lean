/- GID: D5/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/FixedStateFourObservableSpecialCases
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Dimension four and uniform and rank-one fixed-state determinant ranges. -/

import D5.S3.QuantumBounds.Designs.FixedStateFourObservable

/-! Dimension and range specializations for the covariance quotient. -/

noncomputable section

open scoped NNReal
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.QuantumBounds.Designs.FixedStateFourObservable

open D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveSkewCanonical
open SkewBlock (Four)
open FixedStateWeightedCoordinates (LivePair Support diagonalState)
open FixedStateObservableGram (covariance alternating densityMatrix)
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)

variable {d : Type*} [Fintype d] [LinearOrder d]

/-- The real dimension of the covariance quotient. -/
def quotientDimension (ρ : DensityState d) : ℕ :=
  let r := (densityMatrix ρ).rank
  r * (2 * Fintype.card d - r) - 1

/-- The attained determinant ratios over Hermitian quadruples of positive covariance. -/
def attainedRatios (ρ : DensityState d) : Set ℝ :=
  {r | ∃ A : Four → Matrix d d ℂ, (∀ i, (A i).IsHermitian) ∧
    (covariance ρ A).PosDef ∧ (alternating ρ A).det / (covariance ρ A).det = r}

/-- Exactly the rank-one states on three levels have a four-dimensional covariance quotient. -/
theorem quotient_dimension_four_iff (ρ : DensityState d) :
    quotientDimension ρ = 4 ↔ (densityMatrix ρ).rank = 1 ∧ Fintype.card d = 3 := by
  let r := (densityMatrix ρ).rank
  let n := Fintype.card d
  have hrn : r ≤ n := Matrix.rank_le_card_width _
  change r * (2 * n - r) - 1 = 4 ↔ r = 1 ∧ n = 3
  constructor
  · intro h
    have hprod : r * (2 * n - r) = 5 := by omega
    have hbound : r * n ≤ 5 := hprod ▸ Nat.mul_le_mul_left r (by omega)
    have hr : r < 3 := by
      by_contra! hbad
      have hh : 3 * 3 ≤ r * n := Nat.mul_le_mul hbad (hbad.trans hrn)
      omega
    interval_cases r
    · simp at hprod
    · simp at hprod
      omega
    · omega
  · rintro ⟨hr, hn⟩
    norm_num [hr, hn]

private theorem diagonal_support_rank (p : d → ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) :
    (densityMatrix (diagonalState p hp ht)).rank = Fintype.card (Support p) := by
  classical
  change (Matrix.diagonal fun i => (p i : ℂ)).rank = _
  rw [Matrix.rank_diagonal]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight fun i => by
    rw [Complex.ofReal_ne_zero]
    exact ⟨fun h => lt_of_le_of_ne (hp i) h.symm, ne_of_gt⟩

private theorem diagonal_rank_eq {ρ : DensityState d} {p : d → ℝ}
    {hp : ∀ i, 0 ≤ p i} {ht : ∑ i, p i = 1} {U : Matrix.unitaryGroup d ℂ}
    (hstate : densityMatrix (diagonalState p hp ht) =
      (Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) U).symm (densityMatrix ρ)) :
    Fintype.card (Support p) = (densityMatrix ρ).rank := by
  rw [← diagonal_support_rank p hp ht, hstate, Unitary.conjStarAlgAut_symm_apply,
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det (U : Matrix d d ℂ)).mp Unitary.isUnit_coe),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det (star ↑U : Matrix d d ℂ)).mp
        (Unitary.isUnit_coe (U := star U)))]

omit [Fintype d] in
private theorem uniform_pair_speed {p : d → ℝ} (h : ∀ i j, p i = p j) (i : LivePair p) :
    pairSpeed p i = 0 := by
  apply NNReal.eq
  change |signedWeight p i| = 0
  simp [signedWeight, h i.1.1.1 i.1.1.2]

/-- For a scalar density matrix the attained set is empty up to size two and is {0}
from size three onward. -/
theorem maximally_mixed_four_observable_range (ρ : DensityState d)
    (hρ : densityMatrix ρ = (Fintype.card d : ℂ)⁻¹ • (1 : Matrix d d ℂ)) :
    attainedRatios ρ = if Fintype.card d < 3 then ∅ else {0} := by
  classical
  obtain ⟨p, hp, ht, U, hstate, hsharp⟩ := fixed_state_sharp_range ρ
  have hr := diagonal_rank_eq hstate
  let n := Fintype.card d
  have hn : 0 < n := by
    by_contra! hn
    have hEmpty : IsEmpty d := Fintype.card_eq_zero_iff.mp (by omega)
    simp at ht
  have hpval (i : d) : (p i : ℂ) = (n : ℂ)⁻¹ := by
    change Matrix.diagonal (fun j => (p j : ℂ)) = _ at hstate
    rw [hρ, map_smul, map_one] at hstate
    simpa using congrArg (fun M : Matrix d d ℂ => M i i) hstate
  have hfull : (densityMatrix ρ).rank = n := by
    rw [← hr]
    exact Fintype.card_congr
      (Equiv.subtypeUnivEquiv fun i => lt_of_le_of_ne (hp i) (Ne.symm (by
        intro hz
        have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        exact (inv_ne_zero hne) (by simpa only [hz, Complex.ofReal_zero] using
          (hpval i).symm))))
  have hs : ∀ i, pairSpeed p i = 0 :=
    uniform_pair_speed fun i j => Complex.ofReal_injective ((hpval i).trans (hpval j).symm)
  have ha : firstSpeed p = 0 := by
    unfold firstSpeed
    simp [hs]
  have hb : secondSpeed p = 0 := by
    unfold secondSpeed
    split <;> simp [hs]
  change attainedRatios ρ = _
  change attainedRatios ρ = _ at hsharp
  rw [hsharp, hfull, show 2 * n - n = n by omega, ha, hb]
  change (if n * n - 1 < 4 then ∅ else if n * n - 1 = 4 then {1}
    else Set.Icc 0 (0 ^ 2 * 0 ^ 2)) = if n < 3 then ∅ else {0}
  by_cases h : n < 3
  · have hs : n * n ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    simp [h, show n * n - 1 < 4 by omega]
  · have hs : 3 * 3 ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    simp [h, show ¬n * n - 1 < 4 by omega, show n * n - 1 ≠ 4 by omega]

private theorem rank_one_pair_speed {p : d → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hr : Fintype.card (Support p) = 1) (i : LivePair p) : pairSpeed p i = 1 := by
  have : Subsingleton (Support p) := Fintype.card_le_one_iff_subsingleton.mp hr.le
  have hz : p i.1.1.1 = 0 ∨ p i.1.1.2 = 0 := by
    by_contra! hn
    have h : (⟨i.1.1.1, lt_of_le_of_ne (hp _) (Ne.symm hn.1)⟩ : Support p) =
        ⟨i.1.1.2, lt_of_le_of_ne (hp _) (Ne.symm hn.2)⟩ := Subsingleton.elim _ _
    exact (ne_of_lt i.1.2) (congrArg Subtype.val h)
  have hi := i.2
  apply NNReal.eq
  change |signedWeight p i| = 1
  rcases hz with hl | hr
  · simp only [hl, zero_add] at hi
    rw [signedWeight, hl, sub_zero, zero_add, div_self hi.ne', abs_one]
  · simp only [hr, add_zero] at hi
    rw [signedWeight, hr, zero_sub, add_zero, neg_div, div_self hi.ne', abs_neg, abs_one]

/-- The attained set at a rank-one density matrix, including the pure qutrit endpoint. -/
theorem pure_four_observable_range (ρ : DensityState d) (hρ : (densityMatrix ρ).rank = 1) :
    attainedRatios ρ =
      if Fintype.card d < 3 then ∅ else if Fintype.card d = 3 then {1} else Set.Icc 0 1 := by
  classical
  obtain ⟨p, hp, ht, U, hstate, hsharp⟩ := fixed_state_sharp_range ρ
  have hs := (diagonal_rank_eq hstate).trans hρ
  let n := Fintype.card d
  have hn : 1 ≤ n := hρ ▸ Matrix.rank_le_card_width (densityMatrix ρ)
  change attainedRatios ρ = _ at hsharp
  rw [hsharp, hρ, one_mul]
  change (if 2 * n - 1 - 1 < 4 then ∅ else if 2 * n - 1 - 1 = 4 then {1}
    else Set.Icc 0 ((firstSpeed p : ℝ) ^ 2 * (secondSpeed p : ℝ) ^ 2)) =
    if n < 3 then ∅ else if n = 3 then {1} else Set.Icc 0 1
  by_cases hsmall : n < 3
  · rw [ite_eq_left hsmall, ite_eq_left (show 2 * n - 1 - 1 < 4 by omega)]
  · by_cases hthree : n = 3
    · rw [ite_eq_right hsmall, ite_eq_left hthree, ite_eq_right (show ¬2 * n - 1 - 1 < 4 by omega),
        ite_eq_left (show 2 * n - 1 - 1 = 4 by omega)]
    · have hpos : 4 < 2 * n - 1 - 1 := by omega
      have hd := FixedStateWeightedCoordinates.coordinate_finrank p hp ht
      dsimp only at hd
      rw [diagonal_support_rank p hp ht, hs, one_mul] at hd
      have hdiag := FixedStateWeightedCoordinates.diagonal_finrank p hp ht
      rw [hs] at hdiag
      dsimp only [FixedStateWeightedCoordinates.Coordinates] at hd
      rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace] at hd
      have hpair : 2 ≤ Fintype.card (LivePair p) := by omega
      have hnon : Nonempty (LivePair p) := Fintype.card_pos_iff.mp (by omega)
      have hrest : (rest p hnon).Nonempty := by
        apply Finset.card_pos.mp
        have he := Finset.card_erase_of_mem (Finset.mem_univ (firstPair p hnon))
        rw [Finset.card_univ] at he
        change 0 < (Finset.univ.erase (firstPair p hnon)).card
        omega
      have hone : ∀ i, pairSpeed p i = 1 := rank_one_pair_speed hp hs
      have ha : firstSpeed p = 1 := (exists_firstPair p hnon).choose_spec.trans (hone _)
      have hb : secondSpeed p = 1 := by
        unfold secondSpeed
        rw [dite_eq_left hnon]
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (rest p hnon) hrest (pairSpeed p)
        exact hi.trans (hone i)
      rw [ite_eq_right hsmall, ite_eq_right hthree, ite_eq_right (not_lt_of_ge hpos.le),
        ite_eq_right hpos.ne', ha, hb]
      norm_num

end D5.S3.QuantumBounds.Designs.FixedStateFourObservable
