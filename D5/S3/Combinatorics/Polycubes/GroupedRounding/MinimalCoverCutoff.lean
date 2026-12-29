/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/MinimalCoverCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite odd-radius cutoff window reduces to inclusion-minimal covers, with a constant singleton branch. -/
import D5.S3.Combinatorics.Polycubes.CompactGroupedFillTick
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SmallOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealGeneratingSubcover
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OneExceptionSubcoverOrder

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick CompactGroupedFillTick IntervalGroupedScore IntervalRowFiber
open IntervalThresholdObstruction MembershipParityFill ParityScoreRounding
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.FourAxisOddRadiusOnset
open GroupedRounding.RealAxisScores GroupedRounding.RealGeneratingSubcover
open GroupedRounding.SmallOddRadiusOnset GroupedRounding.OneExceptionSubcoverOrder
open GroupedRounding.OddRadiusOneExceptionEventual GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
open CooperativeFillTime ConvexFillRate FillTimePeriodicity OddBoundaryCapacity OrderedFillProbe

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff

set_option autoImplicit false

private theorem score_transport {k m n : ℕ}
    (M N : Finset (Finset (Fin k))) (r : ℕ)
    (rowsM : Fin (m + 1) → ↥M) (rowsN : Fin (n + 1) → ↥N)
    (completeM : Function.Surjective rowsM) (completeN : Function.Surjective rowsN)
    (subset : N ⊆ M) (generates : ∀ S ∈ M, ∃ T ∈ N, T ⊆ S)
    (threshold : NaturalThreshold M) :
    floorGap M rowsM r = floorGap N rowsN r := by
  obtain ⟨d, L, R, D, e, reachable, distanceBound, cover⟩ :=
    (natural_threshold_iff_reachable_cover M ⟨(rowsM 0).val, (rowsM 0).property⟩).mp threshold
  have signs := signFamily_nonempty L R D reachable
  have cardinal : (bilateralAxes L R).card = k := by
    simpa [Axis] using (Fintype.card_congr e).symm
  have axesBound : (bilateralAxes L R).card ≤ D := cardinal ▸ distanceBound
  let feasible := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
  have feasibleM : M ⊆ feasible := fun S hS => (cover S).mp ⟨S, hS, Subset.rfl⟩
  have coversM : ∀ S ∈ feasible, ∃ T ∈ M, T ⊆ S := fun S hS => (cover S).mpr hS
  have feasibleN : N ⊆ feasible := subset.trans feasibleM
  have coversN : ∀ S ∈ feasible, ∃ T ∈ N, T ⊆ S := by
    intro S hS
    obtain ⟨U, hU, incl⟩ := coversM S hS
    obtain ⟨T, hT, smaller⟩ := generates U hU
    exact ⟨T, hT, smaller.trans incl⟩
  have same : groupedBest M r rowsM = groupedBest N r rowsN := by
    apply option_eq_of_achieves
    intro z
    rw [groupedBest_correct M r rowsM completeM z, groupedBest_correct N r rowsN completeN z]
    exact (compressed_rectangle_scores L R D r e signs axesBound M z feasibleM coversM).symm.trans
      (compressed_rectangle_scores L R D r e signs axesBound N z feasibleN coversN)
  unfold floorGap
  rw [same, real_scores_generating_subcover M N r rowsM rowsN completeM completeN subset generates]

private theorem constant_row_floorGap {k m : ℕ} {M : Finset (Finset (Fin k))}
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (constant : ∀ i, rows i = rows 0) (r : ℕ) : floorGap M rows r = 0 := by
  classical
  let S := (rows 0).val
  have only_row (T) (member : T ∈ M) : T = S := by
    obtain ⟨i, hi⟩ := complete ⟨T, member⟩
    exact congrArg Subtype.val (hi.symm.trans (constant i))
  let x : Fin k → ℤ := fun i => if i ∈ S then (r : ℤ) else ((r % 2 : ℕ) : ℤ)
  let z := signedAxisScore S x
  have parity (i) : parityOK (r % 2 : ℕ) r (x i) := by
    have hr : r % 2 ≤ r := Nat.mod_le _ _
    by_cases hi : i ∈ S <;> simp [x, hi, parityOK] <;> omega
  have member_z : (z : ℝ) ∈ realScores M r rows := by
    apply (real_score_iff_axis_labels M r rows complete _).mpr
    refine ⟨fun i => (x i : ℝ), fun i => ?_, fun T member => ?_⟩
    · have lower : (((r % 2 : ℕ) : ℤ) : ℝ) ≤ (x i : ℝ) :=
        Int.cast_le.mpr (parity i).1
      have upper : ((x i : ℤ) : ℝ) ≤ (((r : ℕ) : ℤ) : ℝ) :=
        Int.cast_le.mpr (parity i).2.1
      simpa only [Int.cast_natCast] using And.intro lower upper
    · rw [only_row T member]
      unfold z signedAxisScore
      push_cast
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S <;> simp [hi]
  have upper (s) (hs : s ∈ realScores M r rows) : s ≤ (z : ℝ) := by
    obtain ⟨y, box, scores⟩ := (real_score_iff_axis_labels M r rows complete s).mp hs
    refine (scores S (rows 0).property).trans ?_
    unfold z signedAxisScore
    push_cast
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · simpa [x, hi] using (box i).2
    · have lower : ((((r % 2 : ℕ) : ℤ) : ℝ)) ≤ y i := by
        simpa only [Int.cast_natCast] using (box i).1
      simpa only [ite_eq_right hi, neg_one_mul, x] using neg_le_neg lower
  have real_eq : sSup (realScores M r rows) = (z : ℝ) :=
    IsGreatest.csSup_eq ⟨member_z, upper⟩
  have grid_has := grouped_grid_score_of_axis_labels M r rows complete z x parity
    (fun T member => by rw [only_row T member])
  obtain ⟨actual, hactual, lower⟩ := grid_has
  have actual_has : achieves (groupedBest M r rows) actual := ⟨actual, hactual, le_rfl⟩
  have actual_le : actual ≤ z := by
    exact_mod_cast upper (actual : ℝ) (grid_threshold_real M rows r complete actual actual_has)
  have grid_eq : groupedBest M r rows = some z := hactual.trans (congrArg some (le_antisymm actual_le lower))
  simp [floorGap, real_eq, grid_eq]

/-- The finite cutoff test only needs inclusion antichains of eligible rows. -/
theorem cutoff_window_minimal_rows (k cut : ℕ) :
    PhysicalCutoff k cut ↔
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)),
      IsAntichain (· ⊆ ·) (↑M : Set (Finset (Fin k))) →
      NaturalThreshold M → m + 1 = M.card → M.card ≤ 4 * k - 2 →
      Function.Bijective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, cut ≤ r → r < 32 * k + 48 → r % 2 = 1 →
        floorGap M rows (r + 4) = floorGap M rows r) := by
  classical
  rw [uniform_physical_cutoff_iff_finite_window]
  constructor
  · intro test M m rows exception _ threshold len size bij regular varies r lower upper odd
    exact test M m rows exception threshold len size bij regular varies r lower upper odd
  · intro test M m rows exception threshold len size bij regular varies r lower upper odd
    let N := essentialRows M
    have subset : N ⊆ M :=
      fun S hS => ((mem_essentialRows M S).mp hS).prop
    have generates : ∀ S ∈ M, ∃ T ∈ N, T ⊆ S := fun _ hS => essentialRows_cover M hS
    have antichain : IsAntichain (· ⊆ ·) (↑N : Set (Finset (Fin k))) := by
      intro A hA B hB different incl
      have a := ((mem_essentialRows M A).mp hA).prop
      have b := (mem_essentialRows M B).mp hB
      exact different (b.eq_of_le a incl)
    have thresholdN : NaturalThreshold N := by
      obtain ⟨w, q, h⟩ := threshold
      refine ⟨w, q, fun S => ?_⟩
      rw [← h S]
      constructor
      · rintro ⟨U, hu, incl⟩
        exact ⟨U, subset hu, incl⟩
      · rintro ⟨U, hu, incl⟩
        obtain ⟨V, hv, hVU⟩ := generates U hu
        exact ⟨V, hv, hVU.trans incl⟩
    let positions := univ.filter (fun i : Fin (m + 1) => (rows i).val ∈ N)
    obtain ⟨T, hT, _⟩ := generates _ (rows 0).property
    obtain ⟨j, hj⟩ := bij.surjective ⟨T, subset hT⟩
    have j_pos : j ∈ positions := mem_filter.mpr ⟨mem_univ _, by
      rw [hj]
      exact hT⟩
    have pos_nonempty := Finset.card_pos.mpr ⟨j, j_pos⟩
    let n := positions.card - 1
    have position_count : positions.card = n + 1 := by dsimp [n]; omega
    let pick := positions.orderEmbOfFin position_count
    let retained (i : Fin (n + 1)) : ↥N :=
      ⟨(rows (pick i)).val, (mem_filter.mp (positions.orderEmbOfFin_mem position_count i)).2⟩
    have row_eq (i) : (retained i).val = (rows (pick i)).val := rfl
    have injective : Function.Injective retained := by
      intro i j same
      have value_eq : (retained i).val = (retained j).val := congrArg Subtype.val same
      exact pick.injective (bij.injective (Subtype.ext value_eq))
    have surjective : Function.Surjective retained := by
      intro T
      obtain ⟨i, hi⟩ := bij.surjective ⟨T.val, subset T.property⟩
      have member : i ∈ positions := mem_filter.mpr ⟨mem_univ _, by
        rw [hi]
        exact T.property⟩
      have in_range : i ∈ Set.range pick := by
        rw [Finset.range_orderEmbOfFin]
        exact member
      obtain ⟨j, hj⟩ := in_range
      exact ⟨j, Subtype.ext (by change (rows (pick j)).val = T.val; rw [hj, hi])⟩
    have bijN : Function.Bijective retained := ⟨injective, surjective⟩
    have countN : n + 1 = N.card := by
      simpa only [Fintype.card_fin, Fintype.card_coe] using
        Fintype.card_congr (Equiv.ofBijective retained bijN)
    have sizeN : N.card ≤ 4 * k - 2 := (card_le_card subset).trans size
    have same (t) := score_transport M N t rows retained bij.surjective surjective subset generates threshold
    rw [same (r+4), same r]
    by_cases distinct : ∃ i, retained i ≠ retained 0
    · obtain ⟨e, eVaries, eRegular⟩ :=
        (retained_order_one_exception rows retained pick subset row_eq exception regular).2 distinct
      exact test N n retained e antichain thresholdN countN sizeN bijN eRegular eVaries
        r lower upper odd
    · push Not at distinct
      rw [constant_row_floorGap retained surjective distinct (r+4),
        constant_row_floorGap retained surjective distinct r]

end D5.S3.Combinatorics.Polycubes.GroupedRounding.MinimalCoverCutoff
