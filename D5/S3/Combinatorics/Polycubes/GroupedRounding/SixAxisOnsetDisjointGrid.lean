/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetDisjointGrid
   generality: I
   mirror-B: none(waiver:covered-by-six-axis-sharp-onset-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisOnsetDisjointGrid.certified
   digest: Grid witnesses and disjoint rows certify a constant six-axis gap. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetCore

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStructuralArguments

open Finset GroupedFillTick IntervalGroupedScore IntervalRowFiber
open FourAxisOddRadiusOnset RealAxisScores FiniteOddRadiusOnset OddRadiusOneExceptionEventual
open ParityScoreRounding
open private compressed_feasible_scores label
  from D5.S3.Combinatorics.Polycubes.MembershipParityFill

private theorem signed_score_as_difference {k : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin k)) (x : Fin k → R) :
    signedAxisScore S x = 2 * (∑ i ∈ S, x i) - ∑ i, x i := by
  unfold signedAxisScore
  calc
    _ = ∑ i : Fin k, (2 * (if i ∈ S then x i else 0) - x i) := by
      apply sum_congr rfl
      intro i _
      by_cases member : i ∈ S <;> simp [member, two_mul]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp

private theorem score_complement {k : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin k)) (x : Fin k → R) :
    signedAxisScore Sᶜ x = -signedAxisScore S x := by
  have total : (∑ i ∈ S, x i) + ∑ i ∈ Sᶜ, x i = ∑ i, x i := sum_add_sum_compl S x
  rw [signed_score_as_difference, signed_score_as_difference, ← total]
  ring

private theorem sum_labels_mod_two {k : ℕ}
    (S : Finset (Fin k)) (x : Fin k → ℤ) (odd : ∀ i, x i % 2 = 1) :
    (∑ i ∈ S, x i) % 2 = (S.card : ℤ) % 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i U absent ih =>
    simp only [sum_insert absent, card_insert_of_notMem absent, Int.natCast_add]
    have hi := odd i
    omega

private theorem signed_score_mod_four {k : ℕ}
    (S : Finset (Fin k)) (x : Fin k → ℤ) (odd : ∀ i, x i % 2 = 1) :
    (signedAxisScore S x + ∑ i, x i) % 4 = (2 * (S.card : ℤ)) % 4 := by
  have sumParity := sum_labels_mod_two S x odd
  rw [signed_score_as_difference]
  omega

theorem gap_one_of_complementary_parities {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (even : k % 2 = 0)
    (S T : Finset (Fin k)) (s : S ∈ M) (sc : Sᶜ ∈ M) (t : T ∈ M) (tc : Tᶜ ∈ M)
    (different : S.card % 2 ≠ T.card % 2)
    (r : ℕ)
    (x : Fin k → ℝ) (xBox : ∀ i, 1 ≤ x i ∧ x i ≤ r)
    (xRows : ∀ U ∈ M, 0 ≤ signedAxisScore U x)
    (y : Fin k → ℤ) (yBox : ∀ i, parityOK 1 r (y i))
    (yRows : ∀ U ∈ M, -2 ≤ signedAxisScore U y) :
    ∀ R ≥ r, R % 2 = 1 → floorGap M rows R = 1 := by
  intro R grows oddR
  have realOpt : IsGreatest (realScores M R rows) 0 := by
    constructor
    · apply (real_score_iff_axis_labels M R rows complete _).mpr
      have rLe : (r : ℝ) ≤ R := by exact_mod_cast grows
      exact ⟨x, fun i => ⟨by simpa [oddR] using (xBox i).1, (xBox i).2.trans rLe⟩, xRows⟩
    · intro v feasible
      obtain ⟨w, _, hb⟩ := (real_score_iff_axis_labels M R rows complete v).mp feasible
      have first := hb S s
      have second := hb Sᶜ sc
      rw [score_complement] at second
      linarith only [first, second]
  have gridFit : achieves (groupedBest M R rows) (-2) := by
    refine grouped_grid_score_of_axis_labels M R rows complete _ y ?_ yRows
    intro i
    have growsInt : (r : ℤ) ≤ R := by exact_mod_cast grows
    obtain ⟨lo, hi, congruence⟩ := yBox i
    rw [oddR]
    exact ⟨lo, hi.trans growsInt, congruence⟩
  have gridUpper (u : ℤ) (fit : achieves (groupedBest M R rows) u) : u ≤ -2 := by
    rw [groupedBest_correct M R rows complete, ← compressed_feasible_scores M M Subset.rfl
      (fun U mem => ⟨U, mem, Subset.rfl⟩)] at fit
    obtain ⟨z, hz⟩ := fit
    let w (i : Fin k) : ℤ := label (z i)
    have wOdd (i : Fin k) : w i % 2 = 1 := by
      dsimp [w, label]
      omega
    have allSum : (∑ i, w i) % 2 = 0 := by
      have atUniv := sum_labels_mod_two (univ : Finset (Fin k)) w wOdd
      simp only [card_univ, Fintype.card_fin] at atUniv
      omega
    by_contra! bigger
    have scoreZero (U : Finset (Fin k)) (hm : U ∈ M) (hc : Uᶜ ∈ M) :
        signedAxisScore U w = 0 := by
      have first : u ≤ signedAxisScore U w := hz U hm
      have second : u ≤ signedAxisScore Uᶜ w := hz _ hc
      rw [score_complement] at second
      rw [signed_score_as_difference] at first second ⊢
      omega
    have parityS := signed_score_mod_four S w wOdd
    have parityT := signed_score_mod_four T w wOdd
    rw [scoreZero S s sc, zero_add] at parityS
    rw [scoreZero T t tc, zero_add] at parityT
    omega
  obtain ⟨value, read, lower⟩ := gridFit
  have gridValue := le_antisymm (gridUpper value ⟨value, read, le_rfl⟩) lower
  norm_num [floorGap, realOpt.csSup_eq, read, gridValue]


theorem gap_zero_of_small_disjoint_rows {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (minSize : ℕ)
    (minimum : ∀ U ∈ M, minSize ≤ U.card)
    (S T : Finset (Fin k)) (s : S ∈ M) (t : T ∈ M) (disjoint : Disjoint S T)
    (small : S.card + T.card ≤ 2 * minSize + 1) (r : ℕ) (odd : r % 2 = 1) :
    floorGap M rows r = 0 := by
  have smallReal : (S.card : ℝ) + T.card ≤ 2 * (minSize : ℝ) + 1 := by exact_mod_cast small
  have upper (value : ℝ) (fit : value ∈ realScores M r rows) :
      value ≤ 2 * (minSize : ℝ) - k + 1 := by
    obtain ⟨x, xBox, xRows⟩ := (real_score_iff_axis_labels M r rows complete value).mp fit
    have positive (i : Fin k) : 1 ≤ x i := by simpa [odd] using (xBox i).1
    let U := S ∪ T
    have complementLower : ((Uᶜ).card : ℝ) ≤ ∑ i ∈ Uᶜ, x i := by
      simpa using (sum_le_sum (s := Uᶜ) (fun i _ => positive i) :
        (∑ _ ∈ Uᶜ, (1 : ℝ)) ≤ ∑ i ∈ Uᶜ, x i)
    have complementSize : ((Uᶜ).card : ℝ) = (k : ℝ) - S.card - T.card := by
      have sumSize : U.card + (Uᶜ).card = k := by
        calc
          _ = (U ∪ Uᶜ).card := (card_union_of_disjoint disjoint_compl_right).symm
          _ = k := by simp
      have unionSize : U.card = S.card + T.card := card_union_of_disjoint disjoint
      have all : (S.card : ℝ) + T.card + (Uᶜ).card = k := by
        exact_mod_cast (unionSize ▸ sumSize : S.card + T.card + (Uᶜ).card = k)
      linarith
    have total := sum_add_sum_compl U x
    dsimp only [U] at total
    rw [sum_union disjoint] at total
    have sBound := xRows S s
    have tBound := xRows T t
    rw [signed_score_as_difference] at sBound tBound
    linarith only [total, complementLower, complementSize, smallReal, sBound, tBound]
  let gridValue : ℤ := 2 * (minSize : ℤ) - k
  have gridFit : achieves (groupedBest M r rows) gridValue := by
    refine grouped_grid_score_of_axis_labels M r rows complete gridValue (fun _ => 1) ?_ ?_
    · intro i
      unfold parityOK
      simp only [odd, Nat.cast_one]
      omega
    · intro U member
      have minCard : (minSize : ℤ) ≤ (U.card : ℤ) := by exact_mod_cast minimum U member
      rw [signed_score_as_difference]
      simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]
      dsimp [gridValue]
      omega
  obtain ⟨value, read, lower⟩ := gridFit
  have realMember : (value : ℝ) ∈ realScores M r rows :=
    grid_threshold_real M rows r complete value ⟨value, read, le_rfl⟩
  have capSup := csSup_le ⟨_, realMember⟩ upper
  have gridBelow := le_csSup
    (show BddAbove (realScores M r rows) from ⟨_, upper⟩) realMember
  have lowReal : 2 * (minSize : ℝ) - k ≤ (value : ℝ) := by
    dsimp [gridValue] at lower
    exact_mod_cast lower
  unfold floorGap
  rw [read]
  simp only [Option.getD]
  apply le_antisymm
  · apply Int.floor_le_iff.mpr
    norm_num
    linarith only [capSup, lowReal]
  · apply Int.le_floor.mpr
    norm_num
    linarith only [gridBelow]


theorem gap_zero_of_disjoint_pair_with_grid {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows)
    (S T : Finset (Fin k)) (s : S ∈ M) (t : T ∈ M) (disjoint : Disjoint S T)
    (r0 : ℕ) (grid : ℤ) (small : (S.card : ℤ) + T.card - k < grid + 2)
    (y : Fin k → ℤ) (yBox : ∀ i, parityOK 1 r0 (y i))
    (yRows : ∀ U ∈ M, grid ≤ signedAxisScore U y) :
    ∀ r ≥ r0, r % 2 = 1 → floorGap M rows r = 0 := by
  intro r grows odd
  let limit : ℝ := (S.card : ℝ) + T.card - k
  have upper (value : ℝ) (fit : value ∈ realScores M r rows) : value ≤ limit := by
    obtain ⟨x, xBox, xRows⟩ := (real_score_iff_axis_labels M r rows complete value).mp fit
    have positive (i : Fin k) : 1 ≤ x i := by simpa [odd] using (xBox i).1
    let U := S ∪ T
    have complementLower : ((Uᶜ).card : ℝ) ≤ ∑ i ∈ Uᶜ, x i := by
      simpa using (sum_le_sum (s := Uᶜ) (fun i _ => positive i) :
        (∑ _ ∈ Uᶜ, (1 : ℝ)) ≤ ∑ i ∈ Uᶜ, x i)
    have complementSize : ((Uᶜ).card : ℝ) = (k : ℝ) - S.card - T.card := by
      have sumSize : U.card + (Uᶜ).card = k := by
        calc
          _ = (U ∪ Uᶜ).card := (card_union_of_disjoint disjoint_compl_right).symm
          _ = k := by simp
      have unionSize : U.card = S.card + T.card := card_union_of_disjoint disjoint
      have all : (S.card : ℝ) + T.card + (Uᶜ).card = k := by
        exact_mod_cast (unionSize ▸ sumSize : S.card + T.card + (Uᶜ).card = k)
      linarith
    have total := sum_add_sum_compl U x
    dsimp only [U] at total
    rw [sum_union disjoint] at total
    have sBound := xRows S s
    have tBound := xRows T t
    rw [signed_score_as_difference] at sBound tBound
    dsimp [limit]
    linarith only [total, complementLower, complementSize, sBound, tBound]
  have gridFit : achieves (groupedBest M r rows) grid := by
    refine grouped_grid_score_of_axis_labels M r rows complete grid y ?_ yRows
    intro i
    have growsInt : (r0 : ℤ) ≤ r := by exact_mod_cast grows
    obtain ⟨lo, hi, congruence⟩ := yBox i
    rw [odd]
    exact ⟨lo, hi.trans growsInt, congruence⟩
  obtain ⟨value, read, lower⟩ := gridFit
  have realMember : (value : ℝ) ∈ realScores M r rows :=
    grid_threshold_real M rows r complete value ⟨value, read, le_rfl⟩
  have capSup := csSup_le ⟨_, realMember⟩ upper
  have gridBelow := le_csSup (show BddAbove (realScores M r rows) from ⟨_, upper⟩) realMember
  have lowReal : (grid : ℝ) ≤ value := by exact_mod_cast lower
  have fine : limit < (grid : ℝ) + 2 := by
    dsimp [limit]
    exact_mod_cast small
  unfold floorGap
  rw [read]
  simp only [Option.getD]
  apply le_antisymm
  · apply Int.floor_le_iff.mpr
    norm_num
    linarith only [capSup, lowReal, fine]
  · apply Int.le_floor.mpr
    norm_num
    linarith only [gridBelow]


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisStructuralArguments

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetDisjointGrid
open Finset FiniteOddRadiusOnset SixAxisStructuralArguments FourAxisOddRadiusOnset ParityScoreRounding

private structure Certificate where
  id : ℕ
  masks : List ℕ
  first : ℕ
  second : ℕ
  score : ℤ
  grid : Fin 6 → ℤ

private def row (mask : ℕ) : Finset (Fin 6) :=
  univ.filter fun i => mask.testBit i.val

private def cover (c : Certificate) : Finset (Finset (Fin 6)) :=
  c.masks.toFinset.image row

private def certified : List Certificate := [
  ⟨87, [56, 52, 50, 44, 42, 38, 28, 26, 22, 14, 1], 38, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨88, [52, 50, 44, 42, 38, 28, 26, 22, 14, 1], 28, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨89, [50, 44, 42, 38, 28, 26, 22, 14, 1], 26, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨90, [44, 42, 38, 28, 26, 22, 14, 1], 22, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨91, [50, 42, 38, 28, 26, 22, 14, 1], 22, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨92, [42, 38, 28, 26, 22, 14, 1], 26, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨93, [38, 28, 26, 22, 14, 1], 14, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨94, [28, 26, 22, 14, 1], 28, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨95, [60, 50, 42, 38, 26, 22, 14, 1], 60, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨96, [50, 42, 38, 26, 22, 14, 1], 42, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨97, [60, 42, 38, 26, 22, 14, 1], 60, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨98, [42, 38, 26, 22, 14, 1], 26, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨99, [60, 38, 26, 22, 14, 1], 60, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨100, [38, 26, 22, 14, 1], 14, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨101, [60, 26, 22, 14, 1], 26, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨102, [26, 22, 14, 1], 14, 1, -2, ![5, 3, 1, 1, 1, 1]⟩,
  ⟨103, [60, 58, 38, 22, 14, 1], 58, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨104, [58, 38, 22, 14, 1], 14, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨105, [38, 22, 14, 1], 14, 1, -2, ![5, 3, 1, 1, 1, 1]⟩,
  ⟨106, [60, 58, 22, 14, 1], 58, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨107, [58, 22, 14, 1], 22, 1, -2, ![5, 3, 1, 1, 1, 1]⟩,
  ⟨108, [22, 14, 1], 14, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨109, [60, 58, 54, 14, 1], 58, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨110, [58, 54, 14, 1], 54, 1, -2, ![5, 3, 1, 1, 1, 1]⟩,
  ⟨111, [54, 14, 1], 14, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨112, [14, 1], 14, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨113, [60, 58, 54, 46, 30, 1], 60, 1, -2, ![5, 1, 1, 1, 1, 1]⟩,
  ⟨114, [58, 54, 46, 30, 1], 54, 1, -2, ![5, 1, 1, 1, 1, 1]⟩,
  ⟨115, [54, 46, 30, 1], 30, 1, -2, ![5, 3, 1, 1, 1, 1]⟩,
  ⟨116, [46, 30, 1], 46, 1, -2, ![5, 1, 1, 1, 1, 1]⟩,
  ⟨117, [30, 1], 30, 1, -2, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨118, [62, 1], 62, 1, 0, ![7, 1, 1, 1, 1, 3]⟩,
  ⟨298, [60, 58, 57, 6, 5, 3], 58, 5, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨299, [58, 57, 6, 5, 3], 58, 5, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨300, [57, 6, 5, 3], 57, 6, 0, ![7, 7, 3, 1, 1, 1]⟩,
  ⟨395, [49, 14, 9, 5, 3], 49, 14, 0, ![7, 3, 3, 3, 1, 1]⟩,
  ⟨396, [60, 58, 54, 14, 9, 5, 3], 60, 3, 0, ![7, 5, 5, 5, 1, 1]⟩,
  ⟨397, [58, 54, 14, 9, 5, 3], 54, 9, 0, ![5, 3, 3, 3, 1, 1]⟩,
  ⟨398, [54, 14, 9, 5, 3], 54, 9, 0, ![7, 5, 5, 5, 1, 1]⟩,
  ⟨400, [60, 58, 54, 46, 33, 30, 17, 9, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨401, [58, 54, 46, 33, 30, 17, 9, 5, 3], 46, 17, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨402, [54, 46, 33, 30, 17, 9, 5, 3], 54, 9, 0, ![7, 5, 1, 1, 1, 1]⟩,
  ⟨403, [46, 33, 30, 17, 9, 5, 3], 46, 17, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨404, [33, 30, 17, 9, 5, 3], 33, 30, 0, ![7, 3, 1, 1, 3, 1]⟩,
  ⟨405, [60, 58, 54, 46, 30, 17, 9, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨406, [58, 54, 46, 30, 17, 9, 5, 3], 46, 17, 0, ![7, 5, 1, 1, 1, 1]⟩,
  ⟨407, [54, 46, 30, 17, 9, 5, 3], 54, 9, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨408, [46, 30, 17, 9, 5, 3], 46, 17, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨414, [60, 58, 54, 49, 46, 30, 9, 5, 3], 54, 9, 0, ![7, 3, 3, 3, 1, 3]⟩,
  ⟨415, [58, 54, 49, 46, 30, 9, 5, 3], 54, 9, 0, ![7, 5, 1, 1, 1, 1]⟩,
  ⟨416, [54, 49, 46, 30, 9, 5, 3], 54, 9, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨418, [60, 58, 54, 46, 30, 9, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨419, [58, 54, 46, 30, 9, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨420, [54, 46, 30, 9, 5, 3], 54, 9, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨462, [49, 41, 38, 25, 22, 14, 5, 3], 49, 14, 0, ![7, 5, 3, 1, 1, 1]⟩,
  ⟨465, [41, 38, 25, 22, 14, 5, 3], 41, 22, 0, ![7, 5, 3, 1, 1, 1]⟩,
  ⟨468, [38, 25, 22, 14, 5, 3], 38, 25, 0, ![7, 3, 5, 1, 1, 1]⟩,
  ⟨471, [49, 41, 25, 22, 14, 5, 3], 41, 22, 0, ![7, 5, 3, 1, 1, 1]⟩,
  ⟨474, [41, 25, 22, 14, 5, 3], 41, 22, 0, ![7, 5, 5, 3, 1, 1]⟩,
  ⟨475, [60, 58, 25, 22, 14, 5, 3], 58, 5, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨476, [58, 25, 22, 14, 5, 3], 58, 5, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨478, [60, 58, 57, 38, 22, 14, 5, 3], 60, 3, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨479, [58, 57, 38, 22, 14, 5, 3], 58, 5, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨482, [60, 58, 57, 22, 14, 5, 3], 58, 5, 0, ![7, 7, 7, 1, 5, 1]⟩,
  ⟨483, [58, 57, 22, 14, 5, 3], 58, 5, 0, ![7, 7, 5, 3, 1, 1]⟩,
  ⟨488, [54, 49, 41, 25, 14, 5, 3], 49, 14, 0, ![7, 5, 3, 1, 1, 1]⟩,
  ⟨489, [49, 41, 25, 14, 5, 3], 49, 14, 0, ![7, 3, 5, 1, 1, 1]⟩,
  ⟨490, [60, 58, 54, 41, 25, 14, 5, 3], 60, 3, 0, ![5, 3, 3, 3, 1, 1]⟩,
  ⟨491, [58, 54, 41, 25, 14, 5, 3], 58, 5, 0, ![7, 5, 5, 5, 1, 1]⟩,
  ⟨494, [60, 58, 54, 25, 14, 5, 3], 60, 3, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨495, [58, 54, 25, 14, 5, 3], 58, 5, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨498, [60, 58, 57, 54, 14, 5, 3], 58, 5, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨499, [58, 57, 54, 14, 5, 3], 58, 5, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨504, [60, 58, 54, 49, 46, 41, 30, 25, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨505, [58, 54, 49, 46, 41, 30, 25, 5, 3], 58, 5, 0, ![5, 3, 1, 1, 1, 1]⟩,
  ⟨508, [60, 58, 54, 46, 41, 30, 25, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨509, [58, 54, 46, 41, 30, 25, 5, 3], 58, 5, 0, ![7, 5, 1, 1, 1, 1]⟩,
  ⟨514, [60, 58, 54, 46, 30, 25, 5, 3], 60, 3, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨515, [58, 54, 46, 30, 25, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨525, [60, 58, 57, 54, 46, 30, 5, 3], 60, 3, 0, ![7, 3, 3, 1, 3, 3]⟩,
  ⟨526, [58, 57, 54, 46, 30, 5, 3], 58, 5, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨553, [50, 49, 42, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 42, 21, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨555, [49, 42, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨557, [42, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 42, 21, 0, ![7, 7, 3, 3, 3, 3]⟩,
  ⟨559, [49, 41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 37, 26, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨561, [41, 38, 37, 26, 25, 22, 21, 14, 13, 3], 37, 26, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨563, [38, 37, 26, 25, 22, 21, 14, 13, 3], 38, 25, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨565, [49, 41, 37, 26, 25, 22, 21, 14, 13, 3], 37, 26, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨567, [41, 37, 26, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨569, [37, 26, 25, 22, 21, 14, 13, 3], 37, 26, 0, ![7, 7, 5, 1, 5, 1]⟩,
  ⟨570, [60, 26, 25, 22, 21, 14, 13, 3], 60, 3, 0, ![7, 7, 5, 3, 5, 1]⟩,
  ⟨573, [58, 49, 41, 38, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨574, [49, 41, 38, 37, 25, 22, 21, 14, 13, 3], 38, 25, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨576, [58, 41, 38, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨577, [41, 38, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨579, [58, 38, 37, 25, 22, 21, 14, 13, 3], 38, 25, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨580, [38, 37, 25, 22, 21, 14, 13, 3], 38, 25, 0, ![5, 5, 1, 1, 1, 1]⟩,
  ⟨582, [58, 49, 41, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨583, [49, 41, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨585, [58, 41, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨586, [41, 37, 25, 22, 21, 14, 13, 3], 41, 22, 0, ![5, 5, 1, 1, 1, 1]⟩,
  ⟨587, [60, 58, 37, 25, 22, 21, 14, 13, 3], 60, 3, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨590, [60, 58, 25, 22, 21, 14, 13, 3], 60, 3, 0, ![7, 7, 5, 3, 5, 1]⟩,
  ⟨593, [60, 58, 57, 38, 37, 22, 21, 14, 13, 3], 60, 3, 0, ![5, 5, 5, 3, 1, 1]⟩,
  ⟨597, [60, 58, 57, 37, 22, 21, 14, 13, 3], 60, 3, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨601, [60, 58, 57, 22, 21, 14, 13, 3], 60, 3, 0, ![7, 7, 7, 5, 1, 1]⟩,
  ⟨606, [58, 54, 49, 41, 37, 25, 21, 14, 13, 3], 49, 14, 0, ![7, 7, 1, 1, 1, 1]⟩,
  ⟨607, [54, 49, 41, 37, 25, 21, 14, 13, 3], 49, 14, 0, ![3, 3, 1, 1, 1, 1]⟩,
  ⟨608, [49, 41, 37, 25, 21, 14, 13, 3], 49, 14, 0, ![7, 3, 1, 5, 1, 1]⟩,
  ⟨609, [60, 58, 54, 41, 37, 25, 21, 14, 13, 3], 60, 3, 0, ![7, 5, 5, 5, 1, 1]⟩,
  ⟨613, [60, 58, 54, 37, 25, 21, 14, 13, 3], 60, 3, 0, ![7, 5, 5, 3, 3, 1]⟩,
  ⟨617, [60, 58, 54, 25, 21, 14, 13, 3], 60, 3, 0, ![7, 7, 5, 5, 3, 1]⟩,
  ⟨621, [60, 58, 57, 54, 37, 21, 14, 13, 3], 60, 3, 0, ![3, 3, 3, 1, 1, 1]⟩,
  ⟨627, [60, 58, 57, 54, 21, 14, 13, 3], 60, 3, 0, ![7, 7, 7, 1, 1, 5]⟩,
  ⟨633, [60, 58, 57, 54, 53, 14, 13, 3], 60, 3, 0, ![7, 7, 7, 1, 1, 5]⟩,
  ⟨640, [60, 58, 54, 49, 46, 41, 37, 30, 25, 21, 13, 3], 60, 3, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨644, [60, 58, 54, 46, 41, 37, 30, 25, 21, 13, 3], 60, 3, 0, ![7, 3, 3, 3, 3, 1]⟩,
  ⟨650, [60, 58, 54, 46, 37, 30, 25, 21, 13, 3], 60, 3, 0, ![7, 3, 1, 3, 3, 3]⟩,
  ⟨655, [60, 58, 54, 46, 30, 25, 21, 13, 3], 60, 3, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨668, [60, 58, 57, 54, 46, 37, 30, 21, 13, 3], 60, 3, 0, ![7, 3, 1, 3, 3, 3]⟩,
  ⟨676, [60, 58, 57, 54, 46, 30, 21, 13, 3], 60, 3, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨692, [60, 58, 57, 54, 53, 46, 30, 13, 3], 60, 3, 0, ![3, 1, 1, 1, 1, 1]⟩,
  ⟨708, [60, 58, 57, 54, 53, 46, 45, 30, 29, 3], 60, 3, 0, ![1, 3, 1, 1, 1, 1]⟩,
]

private def Valid (c : Certificate) : Prop :=
  let S := row c.first
  let T := row c.second
  S ∈ cover c ∧ T ∈ cover c ∧ Disjoint S T ∧
    (S.card : ℤ) + T.card - 6 < c.score + 2 ∧
    (∀ i, parityOK 1 7 (c.grid i)) ∧
    (∀ U ∈ cover c, c.score ≤ signedAxisScore U c.grid)

private instance (c : Certificate) : Decidable (Valid c) := by
  unfold Valid parityOK
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem verified : certified.all (fun c => decide (Valid c)) = true := by
  decide +kernel


theorem gap_zero_at_every_odd_radius_from_seven (c : Certificate) (member : c ∈ certified)
    {m : ℕ} (rows : Fin (m + 1) → ↥(cover c)) (complete : Function.Surjective rows) :
    ∀ r ≥ 7, r % 2 = 1 → floorGap (cover c) rows r = 0 := by
  have valid : Valid c := of_decide_eq_true ((List.all_eq_true.mp verified) c member)
  obtain ⟨s, t, separated, small, fit, score⟩ := valid
  exact gap_zero_of_disjoint_pair_with_grid _ rows complete _ _ s t separated 7 c.score
    small _ fit score


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetDisjointGrid

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding
open SixAxisOnset
namespace SixAxisOnsetDisjointGrid

def masks : List (List ℕ) := certified.map Certificate.masks

theorem certifiedMasks : CertifiedMasks masks := by
  intro ms mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
  intro m rows complete n hn
  have zero := gap_zero_at_every_odd_radius_from_seven c hc rows complete
  exact (zero _ (by omega) (by omega)).trans (zero _ (by omega) (by omega)).symm

end SixAxisOnsetDisjointGrid
end D5.S3.Combinatorics.Polycubes.GroupedRounding
