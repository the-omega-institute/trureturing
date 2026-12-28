/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every complete four-axis cover has zero grouped floor discrepancy. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SmallOddRadiusOnset
import Mathlib.Combinatorics.SetFamily.LYM

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill ParityScoreRounding
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.OddRadiusOneExceptionEventual
open GroupedRounding.SmallOddRadiusOnset

set_option autoImplicit false

private abbrev Row := Finset (Fin 4)

private def signedAxisScore {k : ℕ} {R : Type*} [Ring R] (S : Finset (Fin k)) (x : Fin k → R) : R :=
  ∑ i, (if i ∈ S then 1 else -1) * x i

private theorem axis_score_by_groups {k : ℕ} {R : Type*} [Ring R]
    (M : Finset (Finset (Fin k))) (S : Finset (Fin k)) (member : S ∈ M) (x : Fin k → R) :
    signedAxisScore S x = ∑ W ∈ groups M, (if S ∈ W then 1 else -1) * (∑ i ∈ axesAt M W, x i) := by
  let a (W : Finset (Finset (Fin k))) : R := if S ∈ W then 1 else -1
  have mapped : ∀ i ∈ (univ : Finset (Fin k)), mask M i ∈ groups M :=
    fun i _ => mem_image_of_mem _ (mem_univ i)
  calc
    _ = ∑ i : Fin k, a (mask M i) * x i := by
      apply sum_congr rfl
      intro i _
      simp [a, mask, member]
    _ = ∑ W ∈ groups M, ∑ i ∈ axesAt M W, a (mask M i) * x i := by
      symm
      exact sum_fiberwise_of_maps_to mapped _
    _ = _ := by
      apply sum_congr rfl
      intro W _
      change (∑ i ∈ axesAt M W, a (mask M i) * x i) = a W * ∑ i ∈ axesAt M W, x i
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]

private theorem grouped_row_as_labels {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (x : ↥(groups M) → ℝ) (i : Fin (m + 1)) :
    originalRows (groupMember rows) (rowOffset M r fun j => (rows j).val) x i =
      ∑ g : ↥(groups M), (if (rows i).val ∈ g.val then 1 else -1) * ((low M r g : ℝ) + 2 * x g) := by
  unfold originalRows rowOffset
  change ((∑ w ∈ groups M, rowSign (fun j => (rows j).val) w i * low M r w : ℤ) : ℝ) +
    2 * (∑ g : ↥(groups M), (coeff (groupMember rows i g) : ℝ) * x g) = _
  push_cast
  rw [← Finset.sum_attach, Finset.attach_eq_univ, Finset.mul_sum, ← Finset.sum_add_distrib]
  change (∑ g : ↥(groups M), ((rowSign (fun j => (rows j).val) g.val i : ℝ) * (low M r g.val : ℝ) +
      2 * ((coeff (groupMember rows i g) : ℝ) * x g))) = _
  apply Finset.sum_congr rfl
  intro g _
  by_cases member : (rows i).val ∈ g.val
  · simp [rowSign, coeff, groupMember, member]
  · simp [rowSign, coeff, groupMember, member]; ring

/-- A grouped real threshold is witnessed by axis labels, with the same scores. -/
private theorem axis_labels_of_real_score {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (s : ℝ)
    (feasible : s ∈ realScores M r rows) :
    ∃ x : Fin k → ℝ, (∀ i, (↑(r % 2) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ)) ∧
      ∀ S ∈ M, s ≤ signedAxisScore S x := by
  obtain ⟨counts, box, scores⟩ := feasible
  let n (g : ↥(groups M)) := (axesAt M g.val).card
  let groupOf (i : Fin k) : ↥(groups M) := ⟨mask M i, mem_image_of_mem _ (mem_univ i)⟩
  let label (g : ↥(groups M)) : ℝ := (low M r g : ℝ) + 2 * counts g
  have positive (g : ↥(groups M)) : (0 : ℝ) < n g := by
    obtain ⟨i, hi, eq⟩ := mem_image.mp g.property
    have member : i ∈ axesAt M g.val := mem_filter.mpr ⟨hi, eq⟩
    exact_mod_cast card_pos.mpr ⟨i, member⟩
  have bounds (g : ↥(groups M)) :
      (n g : ℝ) * (↑(r % 2) : ℝ) ≤ label g ∧ label g ≤ (n g : ℝ) * (r : ℝ) := by
    have lowEq : (low M r g : ℝ) = (n g : ℝ) * (↑(r % 2) : ℝ) := by
      rw [show low M r g = (n g : ℤ) * ((r % 2 : ℕ) : ℤ) by rfl, Int.cast_mul]
      simp only [Int.cast_natCast]
    have spanEq : (n g : ℝ) * (r : ℝ) = (low M r g : ℝ) + 2 * (groupCapacity r g : ℝ) := by
      exact_mod_cast (show (n g : ℤ) * (r : ℤ) = low M r g +
        2 * (groupCapacity r g : ℤ) from span (n g) r)
    rw [← lowEq, spanEq]
    dsimp [label]
    constructor <;> linarith [(box g).1, (box g).2]
  let x (i : Fin k) : ℝ := label (groupOf i) / n (groupOf i)
  have total (g : ↥(groups M)) : (∑ i ∈ axesAt M g.val, x i) = label g := by
    calc
      _ = ∑ _ ∈ axesAt M g.val, (label g / n g : ℝ) := by
        apply sum_congr rfl
        intro i hi
        have same : groupOf i = g := Subtype.ext (mem_filter.mp hi).2
        simp [x, same]
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        change (n g : ℝ) * (label g / n g) = label g
        field_simp [ne_of_gt (positive g)]
  refine ⟨x, ?_, ?_⟩
  · intro i
    exact ⟨(le_div_iff₀ (positive _)).2 (by linarith [(bounds (groupOf i)).1]),
      (div_le_iff₀ (positive _)).2 (by linarith [(bounds (groupOf i)).2])⟩
  · intro S member
    obtain ⟨i, same⟩ := complete ⟨S, member⟩
    have rowEq : (rows i).val = S := congrArg Subtype.val same
    have bound := scores i
    rw [grouped_row_as_labels, rowEq] at bound
    rw [axis_score_by_groups M S member, ← Finset.sum_attach, Finset.attach_eq_univ]
    change s ≤ ∑ g : ↥(groups M), (if S ∈ g.val then 1 else -1) * (∑ i ∈ axesAt M g.val, x i)
    simp only [total]
    exact bound

/-- Integer axis witnesses aggregate to valid grouped grid labels. -/
private theorem grouped_grid_score_of_axis_labels {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (z : ℤ)
    (x : Fin k → ℤ) (box : ∀ i, parityOK (r % 2 : ℕ) r (x i))
    (score : ∀ S ∈ M, z ≤ signedAxisScore S x) : achieves (groupedBest M r rows) z := by
  apply (groupedBest_correct M r rows complete z).mpr
  let y (g : Finset (Finset (Fin k))) := ∑ i ∈ axesAt M g, x i
  refine ⟨y, ?_, ?_⟩
  · intro g _
    have lower := sum_le_sum (s := axesAt M g) (fun i _ => (box i).1)
    have upper := sum_le_sum (s := axesAt M g) (fun i _ => (box i).2.1)
    refine ⟨by simpa [low, y, nsmul_eq_mul] using lower,
      by simpa [high, y, nsmul_eq_mul] using upper, ?_⟩
    have gap : y g - low M r g = ∑ i ∈ axesAt M g, (x i - (r % 2 : ℕ)) := by
      simp [y, low, sum_sub_distrib]
    rw [gap]
    apply Int.emod_eq_zero_of_dvd
    exact dvd_sum fun i _ => Int.dvd_iff_emod_eq_zero.mpr (box i).2.2
  · intro S hS
    rw [← axis_score_by_groups M S hS x]
    exact score S hS

private def singletonStar (pivot : Fin 4) : Finset Row :=
  insert {pivot} <| (univ : Row).powerset.filter fun row => row.card = 2 ∧ pivot ∉ row

private def tripleStar (pivot : Fin 4) : Finset Row :=
  (singletonStar pivot).image fun row => univ \ row

private def patternForm (M : Finset Row) : Prop :=
  M.card ≤ 3 ∨
    (∀ S ∈ M, (S : Row).card = 1) ∨
    (∀ S ∈ M, (S : Row).card = 3) ∨
    ((∀ S ∈ M, (S : Row).card = 2) ∧ ∃ S ∈ M, ∃ T ∈ M, Disjoint S T) ∨
    (∃ pivot, M = singletonStar pivot) ∨
    (∃ pivot, M = tripleStar pivot)

private theorem card_le_one_of_top (C : Finset Row) (anti : IsAntichain (· ⊆ ·) (↑C : Set Row))
    {T : Row} (member : T ∈ C) (top : ∀ S ∈ C, S ⊆ T) : C.card ≤ 1 := by
  have small : C ⊆ {T} := by
    intro S hS
    apply mem_singleton.mpr
    by_contra different
    exact anti hS member different (top S hS)
  simpa using card_le_card small

private theorem card_le_one_of_bottom (C : Finset Row) (anti : IsAntichain (· ⊆ ·) (↑C : Set Row))
    {T : Row} (member : T ∈ C) (bottom : ∀ S ∈ C, T ⊆ S) : C.card ≤ 1 := by
  have small : C ⊆ {T} := by
    intro S hS
    apply mem_singleton.mpr
    by_contra different
    exact anti member hS (fun eq => different eq.symm) (bottom S hS)
  simpa using card_le_card small

private theorem singleton_case (C : Finset Row) (anti : IsAntichain (· ⊆ ·) (↑C : Set Row))
    (large : 4 ≤ C.card) (pivot : Fin 4) (center : ({pivot} : Row) ∈ C) :
    (∀ S ∈ C, (S : Row).card = 1) ∨ C = singletonStar pivot := by
  let leaves : Row := univ.erase pivot
  let rest := C.erase ({pivot} : Row)
  have leavesCard : leaves.card = 3 := by simp [leaves, card_erase_of_mem]
  have restSize : 3 ≤ rest.card := by
    rw [show rest.card = C.card - 1 from card_erase_of_mem center]
    omega
  have antiRest : IsAntichain (· ⊆ ·) (↑rest : Set Row) :=
    anti.subset fun _ hS => mem_of_mem_erase hS
  have inside {S : Row} (member : S ∈ rest) : S ⊆ leaves := by
    apply subset_erase.mpr
    refine ⟨subset_univ _, ?_⟩
    intro pivotIn
    obtain ⟨different, hS⟩ := mem_erase.mp member
    exact anti center hS different.symm (singleton_subset_iff.mpr pivotIn)
  have range {S : Row} (member : S ∈ rest) : 1 ≤ S.card ∧ S.card ≤ 2 := by
    constructor
    · by_contra h
      have zero : S.card = 0 := by omega
      have empty := card_eq_zero.mp zero
      subst S
      have atMost := card_le_one_of_bottom rest antiRest member (fun _ _ => empty_subset _)
      omega
    · by_contra h
      have size : leaves.card ≤ S.card := by omega
      have equal := eq_of_subset_of_card_le (inside member) size
      have atMost := card_le_one_of_top rest antiRest member (fun T hT => equal ▸ inside hT)
      omega
  by_cases leafSingleton : ∃ S ∈ rest, (S : Row).card = 1
  · obtain ⟨L, hL, one⟩ := leafSingleton
    obtain ⟨i, rfl⟩ := card_eq_one.mp one
    have iLeaf : i ∈ leaves := inside hL (mem_singleton_self i)
    have avoid {T : Row} (hT : T ∈ rest) (different : T ≠ {i}) : T ⊆ leaves.erase i := by
      apply subset_erase.mpr
      refine ⟨inside hT, ?_⟩
      intro contains
      exact antiRest hL hT different.symm (singleton_subset_iff.mpr contains)
    left
    intro S hS
    by_cases same : S = {pivot}
    · simp [same]
    · have restMem : S ∈ rest := mem_erase.mpr ⟨same, hS⟩
      by_contra notOne
      have two : S.card = 2 := by have h := range restMem; omega
      have different : S ≠ {i} := fun eq => notOne (by simp [eq])
      have whole : S = leaves.erase i := by
        apply eq_of_subset_of_card_le (avoid restMem different)
        rw [card_erase_of_mem iLeaf, leavesCard, two]
      have only : rest ⊆ ({ {i}, S } : Finset Row) := by
        intro T hT
        by_cases sameLeaf : T = {i}
        · simp [sameLeaf]
        · have samePair : T = S := by
            by_contra distinct
            exact antiRest hT restMem distinct (whole ▸ avoid hT sameLeaf)
          simp [samePair]
      have bound := (card_le_card only).trans (card_insert_le _ _)
      simp at bound
      omega
  · have pairs (S : Row) (hS : S ∈ rest) : S.card = 2 := by
      have rank := range hS
      have cannot : S.card ≠ 1 := fun h => leafSingleton ⟨S, hS, h⟩
      omega
    have complete : rest = leaves.powersetCard 2 := by
      apply eq_of_subset_of_card_le (fun S hS => mem_powersetCard.mpr ⟨inside hS, pairs S hS⟩)
      simpa [card_powersetCard, leavesCard] using restSize
    right
    have form : leaves.powersetCard 2 =
        ((univ : Row).powerset.filter (fun S => S.card = 2 ∧ pivot ∉ S)) := by
      ext S
      rw [mem_powersetCard, mem_filter, mem_powerset]
      change (S ⊆ (univ : Row).erase pivot ∧ S.card = 2) ↔ _
      rw [subset_erase]
      simp [and_comm]
    rw [singletonStar, ← form, ← complete]
    exact (insert_erase center).symm

private def dual (C : Finset Row) : Finset Row := C.image fun S => Sᶜ

private theorem dual_twice (C : Finset Row) : dual (dual C) = C := by
  simp [dual]

private theorem card_dual (C : Finset Row) : (dual C).card = C.card := by
  apply card_image_of_injective
  intro S T equal
  simpa only [compl_compl] using congrArg (fun U : Row => Uᶜ) equal

private theorem dual_antichain (C : Finset Row) (anti : IsAntichain (· ⊆ ·) (↑C : Set Row)) :
    IsAntichain (· ⊆ ·) (↑(dual C) : Set Row) := by
  intro A hA B hB different included
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hA
  obtain ⟨T, hT, rfl⟩ := mem_image.mp hB
  exact anti hT hS (fun equal => different (congrArg (fun U : Row => Uᶜ) equal.symm))
    (compl_subset_compl.mp included)

private theorem complementary_pair_of_middle_layer (C : Finset Row) (large : 4 ≤ C.card)
    (ranks : ∀ S ∈ C, (S : Row).card = 2) : ∃ S ∈ C, ∃ T ∈ C, Disjoint S T := by
  classical
  by_contra noPair
  have separate : Disjoint C (dual C) := by
    apply disjoint_left.mpr
    intro T hT hDual
    obtain ⟨S, hS, eq⟩ := mem_image.mp hDual
    subst T
    exact noPair ⟨S, hS, Sᶜ, hT, disjoint_compl_right⟩
  have within : C ∪ dual C ⊆ (univ : Row).powersetCard 2 := by
    intro S member
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _, ?_⟩
    rcases mem_union.mp member with inside | opposite
    · exact ranks S inside
    · obtain ⟨T, hT, rfl⟩ := mem_image.mp opposite
      simp [card_compl, ranks T hT]
  have bound := card_le_card within
  rw [card_union_of_disjoint separate, card_dual, card_powersetCard, card_univ, Fintype.card_fin] at bound
  change C.card + C.card ≤ 6 at bound
  omega

/-- Structural classification on four axes using rank, complement, and antichain size. -/
private theorem four_axis_antichain_structural (C : Finset Row)
    (anti : IsAntichain (· ⊆ ·) (↑C : Set Row)) : patternForm C := by
  classical
  by_cases small : C.card ≤ 3
  · exact Or.inl small
  have large : 4 ≤ C.card := by omega
  by_cases hasSingleton : ∃ pivot, ({pivot} : Row) ∈ C
  · obtain ⟨pivot, center⟩ := hasSingleton
    rcases singleton_case C anti large pivot center with ranks | star
    · exact Or.inr (Or.inl ranks)
    · right; right; right; right; left
      exact ⟨pivot, star⟩
  by_cases hasTriple : ∃ S ∈ C, (S : Row).card = 3
  · obtain ⟨T, hT, triple⟩ := hasTriple
    have one : (Tᶜ : Row).card = 1 := by simp [card_compl, triple]
    obtain ⟨pivot, complement⟩ := card_eq_one.mp one
    have center : ({pivot} : Row) ∈ dual C := mem_image.mpr ⟨T, hT, complement⟩
    have largeDual : 4 ≤ (dual C).card := by rwa [card_dual]
    rcases singleton_case (dual C) (dual_antichain C anti) largeDual pivot center with ranks | star
    · right; right; left
      intro S member
      have h := ranks Sᶜ (mem_image_of_mem (fun T : Row => Tᶜ) member)
      rw [card_compl, Fintype.card_fin] at h
      omega
    · right; right; right; right; right
      refine ⟨pivot, ?_⟩
      calc
        C = dual (dual C) := (dual_twice C).symm
        _ = dual (singletonStar pivot) := congrArg dual star
        _ = tripleStar pivot := by simp [dual, tripleStar, compl_eq_univ_sdiff]
  have ranks (S : Row) (member : S ∈ C) : S.card = 2 := by
    have cap : S.card ≤ 4 := by simpa using card_le_univ S
    have nonzero : S.card ≠ 0 := by
      intro zero
      have empty := card_eq_zero.mp zero
      subst S
      have atMost := card_le_one_of_bottom C anti member (fun _ _ => empty_subset _)
      omega
    have notFour : S.card ≠ 4 := by
      intro four
      have all : S = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [four])
      subst S
      have atMost := card_le_one_of_top C anti member (fun _ _ => subset_univ _)
      omega
    have notOne : S.card ≠ 1 := by
      intro one
      obtain ⟨i, rfl⟩ := card_eq_one.mp one
      exact hasSingleton ⟨i, member⟩
    have notThree : S.card ≠ 3 := fun h => hasTriple ⟨S, member, h⟩
    omega
  right; right; right; left
  exact ⟨ranks, complementary_pair_of_middle_layer C large ranks⟩

/-- Moving from the upper end of a parity grid by an even distance reaches a point
at or above half the radius, less than two away. -/
private theorem half_radius_on_grid (r : ℕ) :
    let z := r - 2 * (r / 4)
    r % 2 ≤ z ∧ z ≤ r ∧ (z - r % 2) % 2 = 0 ∧
      (r : ℝ) / 2 ≤ (z : ℝ) ∧ (z : ℝ) ≤ (r : ℝ) / 2 + 3 / 2 := by
  intro z
  have good : r % 2 ≤ z ∧ z ≤ r ∧ (z - r % 2) % 2 = 0 ∧
      r ≤ 2 * z ∧ 2 * z ≤ r + 3 := by dsimp [z]; omega
  have lower : (r : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast good.2.2.2.1
  have upper : 2 * (z : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast good.2.2.2.2
  exact ⟨good.1, good.2.1, good.2.2.1, by linarith, by linarith⟩

private theorem singleton_star_score_gap_le_one (r : ℕ) (a b s : ℝ)
    (lowerLeaf : ((r % 2 : ℕ) : ℝ) ≤ a) (single : s ≤ b - 3 * a) (pairs : s ≤ a - b) :
    s ≤ -2 * ((r % 2 : ℕ) : ℝ) + 1 ∧ s ≤ 1 := by
  have modBound : ((r % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show r % 2 ≤ 1 by omega)
  constructor <;> linarith

private theorem triple_star_score_gap_le_three_halves (r : ℕ) (a b s : ℝ)
    (upperCenter : b ≤ (r : ℝ)) (triple : s ≤ 3 * a - b) (pairs : s ≤ b - a) :
    ∃ z : ℕ, r % 2 ≤ z ∧ z ≤ r ∧ (z - r % 2) % 2 = 0 ∧
      s ≤ 3 * (z : ℝ) - (r : ℝ) + 3 / 2 ∧ s ≤ (r : ℝ) - (z : ℝ) + 3 / 2 := by
  let z := r - 2 * (r / 4)
  obtain ⟨low, high, parity, zLower, zUpper⟩ := half_radius_on_grid r
  have realUpper : s ≤ (r : ℝ) / 2 := by
    have first : s ≤ a := by linarith
    have second : s ≤ (r : ℝ) - a := by linarith
    linarith
  exact ⟨z, low, high, parity, by linarith, by linarith⟩

private theorem score_twice {R : Type*} [CommRing R] (S : Row) (x : Fin 4 → R) :
    signedAxisScore S x = 2 * (∑ i ∈ S, x i) - ∑ i, x i := by
  unfold signedAxisScore
  calc
    _ = ∑ i : Fin 4, (2 * (if i ∈ S then x i else 0) - x i) := by
      apply sum_congr rfl
      intro i _
      by_cases member : i ∈ S <;> simp [member, two_mul]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp

private theorem cast_score (S : Row) (x : Fin 4 → ℤ) :
    ((signedAxisScore S x : ℤ) : ℝ) = signedAxisScore S (fun i => (x i : ℝ)) := by
  rw [score_twice, score_twice]
  push_cast
  rfl

private theorem constant_score {R : Type*} [CommRing R] (S : Row) (z : R) :
    signedAxisScore S (fun _ => z) = (2 * (S.card : R) - 4) * z := by
  rw [score_twice]
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat]
  ring

private theorem full_layer (C : Finset Row) (d : ℕ) (size : 4 ≤ C.card)
    (ranks : ∀ S ∈ C, S.card = d) (chooseFour : Nat.choose 4 d = 4) :
    C = (univ : Row).powersetCard d := by
  apply eq_of_subset_of_card_le (fun S member => mem_powersetCard.mpr ⟨subset_univ _, ranks S member⟩)
  simpa [card_powersetCard, card_univ, Fintype.card_fin, chooseFour] using size

private theorem singleton_rows_upper (C : Finset Row) (smallest : ℝ) (x : Fin 4 → ℝ) (s : ℝ)
    (size : 4 ≤ C.card) (ranks : ∀ S ∈ C, S.card = 1)
    (lower : ∀ i, smallest ≤ x i) (rows : ∀ S ∈ C, s ≤ signedAxisScore S x) :
    s ≤ -2 * smallest := by
  have layer := full_layer C 1 size ranks (by decide)
  have one (i : Fin 4) : s ≤ 2 * x i - ∑ j, x j := by
    have member : ({i} : Row) ∈ C := by rw [layer]; simp
    simpa [score_twice] using rows {i} member
  have sumBounds := sum_le_sum (s := (univ : Row)) fun i _ => one i
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat,
    sum_sub_distrib, ← mul_sum] at sumBounds
  have sumLower := sum_le_sum (s := (univ : Row)) fun i _ => lower i
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat] at sumLower
  linarith

private theorem triple_rows_upper (C : Finset Row) (highest : ℝ) (x : Fin 4 → ℝ) (s : ℝ)
    (size : 4 ≤ C.card) (ranks : ∀ S ∈ C, S.card = 3)
    (upper : ∀ i, x i ≤ highest) (rows : ∀ S ∈ C, s ≤ signedAxisScore S x) :
    s ≤ 2 * highest := by
  have layer := full_layer C 3 size ranks (by decide)
  have one (i : Fin 4) : s ≤ (∑ j, x j) - 2 * x i := by
    have member : (univ : Row).erase i ∈ C := by
      rw [layer]
      exact mem_powersetCard.mpr ⟨subset_univ _, by simp [card_erase_of_mem]⟩
    have bound := rows _ member
    rw [score_twice, sum_erase_eq_sub (mem_univ i)] at bound
    linarith
  have sumBounds := sum_le_sum (s := (univ : Row)) fun i _ => one i
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat,
    sum_sub_distrib, ← mul_sum] at sumBounds
  have sumUpper := sum_le_sum (s := (univ : Row)) fun i _ => upper i
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_ofNat] at sumUpper
  linarith

private theorem complementary_pairs_upper (C : Finset Row) (x : Fin 4 → ℝ) (s : ℝ)
    (ranks : ∀ S ∈ C, S.card = 2) (pair : ∃ S ∈ C, ∃ T ∈ C, Disjoint S T)
    (rows : ∀ S ∈ C, s ≤ signedAxisScore S x) : s ≤ 0 := by
  obtain ⟨S, hS, T, hT, distinct⟩ := pair
  have cover : S ∪ T = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint distinct, ranks S hS, ranks T hT, card_univ, Fintype.card_fin]
  have sums : (∑ i, x i) = (∑ i ∈ S, x i) + (∑ i ∈ T, x i) := by rw [← sum_union distinct, cover]
  have first := rows S hS
  have second := rows T hT
  rw [score_twice] at first second
  linarith

private def leaves (pivot : Fin 4) : Row := univ.erase pivot

@[simp] private theorem leaves_card (pivot : Fin 4) : (leaves pivot).card = 3 := by
  simp [leaves, card_erase_of_mem]

private theorem star_total {R : Type*} [CommRing R] (pivot : Fin 4) (x : Fin 4 → R) :
    (∑ j, x j) = x pivot + ∑ i ∈ leaves pivot, x i := by
  simp [leaves]

private theorem pair_of_singleton_star (pivot i : Fin 4) (member : i ∈ leaves pivot) :
    (leaves pivot).erase i ∈ singletonStar pivot := by
  apply mem_insert_of_mem
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_, ?_⟩
  · simp [card_erase_of_mem member]
  · intro bad
    simpa [leaves] using mem_of_mem_erase bad

private theorem leaves_of_triple_star (pivot : Fin 4) : leaves pivot ∈ tripleStar pivot := by
  apply mem_image.mpr
  refine ⟨{pivot}, by simp [singletonStar], ?_⟩
  ext i
  simp [leaves]

private theorem pair_of_triple_star (pivot i : Fin 4) (member : i ∈ leaves pivot) :
    insert pivot {i} ∈ tripleStar pivot := by
  apply mem_image.mpr
  refine ⟨(leaves pivot).erase i, pair_of_singleton_star pivot i member, ?_⟩
  ext j
  by_cases eq : j = i <;> simp [leaves, eq]

private theorem singleton_star_bounds (pivot : Fin 4) (x : Fin 4 → ℝ) (s : ℝ)
    (rows : ∀ S ∈ singletonStar pivot, s ≤ signedAxisScore S x) :
    let a := (∑ i ∈ leaves pivot, x i) / 3
    s ≤ x pivot - 3 * a ∧ s ≤ a - x pivot := by
  intro a
  have center := rows {pivot} (by simp [singletonStar])
  rw [score_twice, sum_singleton, star_total pivot] at center
  have pair (i : Fin 4) (member : i ∈ leaves pivot) :
      s ≤ (∑ j ∈ leaves pivot, x j) - 2 * x i - x pivot := by
    have bound := rows _ (pair_of_singleton_star pivot i member)
    rw [score_twice, sum_erase_eq_sub member, star_total pivot] at bound
    linarith
  have pairs := sum_le_sum (s := leaves pivot) pair
  simp only [sum_const, nsmul_eq_mul, leaves_card, Nat.cast_ofNat, sum_sub_distrib,
    ← mul_sum] at pairs
  dsimp [a]
  constructor <;> linarith

private theorem triple_star_bounds (pivot : Fin 4) (x : Fin 4 → ℝ) (s : ℝ)
    (rows : ∀ S ∈ tripleStar pivot, s ≤ signedAxisScore S x) :
    let a := (∑ i ∈ leaves pivot, x i) / 3
    s ≤ 3 * a - x pivot ∧ s ≤ x pivot - a := by
  intro a
  have outer := rows _ (leaves_of_triple_star pivot)
  rw [score_twice, star_total pivot] at outer
  have pair (i : Fin 4) (member : i ∈ leaves pivot) :
      s ≤ x pivot + 2 * x i - (∑ j ∈ leaves pivot, x j) := by
    have bound := rows _ (pair_of_triple_star pivot i member)
    have different : pivot ∉ ({i} : Row) := by
      have ne : i ≠ pivot := (mem_erase.mp member).1
      simp [ne.symm]
    rw [score_twice, sum_insert different, sum_singleton, star_total pivot] at bound
    linarith
  have pairs := sum_le_sum (s := leaves pivot) pair
  simp only [sum_const, nsmul_eq_mul, leaves_card, Nat.cast_ofNat, sum_sub_distrib, sum_add_distrib,
    ← mul_sum] at pairs
  dsimp [a]
  constructor <;> linarith

private theorem min_grid_label (r : ℕ) : parityOK (r % 2 : ℕ) r (r % 2 : ℕ) := by
  unfold parityOK
  omega

private theorem max_grid_label (r : ℕ) : parityOK (r % 2 : ℕ) r r := by
  unfold parityOK
  omega

private theorem int_radius_parity (r : ℕ) : (r : ℤ) % 2 = (↑(r % 2) : ℤ) := by omega

private theorem few_rows_score_rounding (r : ℕ) (C : Finset Row) (nonempty : C.Nonempty)
    (small : C.card ≤ 3) (x : Fin 4 → ℝ) (s : ℝ)
    (box : ∀ i, (↑(r % 2) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ))
    (rows : ∀ S ∈ C, s ≤ signedAxisScore S x) :
    ∃ y : Fin 4 → ℤ, (∀ i, parityOK (r % 2 : ℕ) r (y i)) ∧
      ∀ S ∈ C, s ≤ ((signedAxisScore S y : ℤ) : ℝ) + 1 := by
  let _ : Nonempty ↥C := ⟨⟨nonempty.choose, nonempty.choose_spec⟩⟩
  let a (S : ↥C) (i : Fin 4) : ℝ := if i ∈ S.val then 1 else -1
  have signs (S : ↥C) (i : Fin 4) : a S i = 1 ∨ a S i = -1 := by
    by_cases inside : i ∈ S.val <;> simp [a, inside]
  obtain ⟨v, _, optimum, y, grid, rounded⟩ := signed_parity_approximation
    (fun _ : Fin 4 => (r % 2 : ℕ)) (fun _ => (r : ℤ)) a (fun _ => 0)
    (fun _ => by omega) (fun _ => by omega) signs
  let candidate (i : Option (Fin 4)) := i.elim s x
  have valid : candidate ∈ boundedScore (fun _ => ((r % 2 : ℕ) : ℤ))
      (fun _ => (r : ℤ)) a (fun _ => 0) := by
    refine ⟨fun i => ?_, fun S => ?_⟩
    · change (((r % 2 : ℕ) : ℤ) : ℝ) ≤ x i ∧ x i ≤ ((r : ℤ) : ℝ)
      simpa only [Int.cast_natCast] using box i
    · simpa [candidate, a, signedAxisScore] using rows S.val S.property
  have realBound : s ≤ v none := optimum candidate valid
  have cardC : Fintype.card ↥C ≤ 3 := by simpa using small
  let loss := min (Fintype.card (Fin 4)) (if Fintype.card ↥C = 3 then 1 else Fintype.card ↥C - 1)
  have lossBound : (loss : ℝ) ≤ 1 := by
    exact_mod_cast (show loss ≤ 1 by apply (min_le_right _ _).trans; split_ifs <;> omega)
  refine ⟨y, grid, fun S hS => ?_⟩
  have near := rounded ⟨S, hS⟩
  change v none - (loss : ℝ) ≤ 0 + signedAxisScore S (fun i => (y i : ℝ)) at near
  rw [cast_score]
  linarith

/-- Each four-axis antichain admits common grid labels with at most a 3/2 score loss. -/
private theorem four_axis_antichain_rounding (r : ℕ) (C : Finset Row) (nonempty : C.Nonempty)
    (shape : patternForm C) (x : Fin 4 → ℝ) (s : ℝ)
    (box : ∀ i, (↑(r % 2) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ))
    (rows : ∀ S ∈ C, s ≤ signedAxisScore S x) :
    ∃ y : Fin 4 → ℤ, (∀ i, parityOK (r % 2 : ℕ) r (y i)) ∧
      ∀ S ∈ C, s ≤ ((signedAxisScore S y : ℤ) : ℝ) + 3 / 2 := by
  by_cases few : C.card ≤ 3
  · obtain ⟨y, grid, close⟩ := few_rows_score_rounding r C nonempty few x s box rows
    exact ⟨y, grid, fun S member => by linarith [close S member]⟩
  have size : 4 ≤ C.card := by omega
  rcases shape with small | singles | triples | pairs | singleStar | tripleStarCase
  · exact (few small).elim
  · have upper := singleton_rows_upper C (↑(r % 2)) x s size singles (fun i => (box i).1) rows
    refine ⟨fun _ => (r % 2 : ℕ), fun _ => min_grid_label r, fun S member => ?_⟩
    rw [cast_score, constant_score, singles S member]
    norm_num
    rw [int_radius_parity, Int.cast_natCast]
    linarith
  · have upper := triple_rows_upper C r x s size triples (fun i => (box i).2) rows
    refine ⟨fun _ => r, fun _ => max_grid_label r, fun S member => ?_⟩
    rw [cast_score, constant_score, triples S member]
    norm_num
    linarith
  · have upper := complementary_pairs_upper C x s pairs.1 pairs.2 rows
    refine ⟨fun _ => (r % 2 : ℕ), fun _ => min_grid_label r, fun S member => ?_⟩
    rw [cast_score, constant_score, pairs.1 S member]
    norm_num
    linarith
  · obtain ⟨pivot, hC⟩ := singleStar
    subst C
    obtain ⟨single, pairs⟩ := singleton_star_bounds pivot x s rows
    have lower := sum_le_sum (s := leaves pivot) (fun i _ => (box i).1)
    simp only [sum_const, nsmul_eq_mul, leaves_card, Nat.cast_ofNat] at lower
    have close := singleton_star_score_gap_le_one r ((∑ i ∈ leaves pivot, x i) / 3)
      (x pivot) s (by linarith) single pairs
    refine ⟨fun _ => (r % 2 : ℕ), fun _ => min_grid_label r, fun S member => ?_⟩
    rcases mem_insert.mp member with rfl | rest
    · rw [cast_score, constant_score, card_singleton]
      norm_num
      rw [int_radius_parity, Int.cast_natCast]
      linarith [close.1]
    · rw [cast_score, constant_score, (mem_filter.mp rest).2.1]
      norm_num
      linarith [close.2]
  · obtain ⟨pivot, hC⟩ := tripleStarCase
    subst C
    obtain ⟨triple, pairs⟩ := triple_star_bounds pivot x s rows
    obtain ⟨z, zLow, zHigh, zParity, closeTriple, closePair⟩ :=
      triple_star_score_gap_le_three_halves r ((∑ i ∈ leaves pivot, x i) / 3)
        (x pivot) s (box pivot).2 triple pairs
    let y (i : Fin 4) : ℤ := if i = pivot then r else z
    have yLeaf (i : Fin 4) (different : i ≠ pivot) : (y i : ℝ) = (z : ℝ) := by
      simp [y, different]
    have yPivot : (y pivot : ℝ) = (r : ℝ) := by simp [y]
    have sumY : (∑ i, (y i : ℝ)) = (r : ℝ) + 3 * (z : ℝ) := by
      rw [star_total pivot, yPivot]
      congr 1
      have sumConst : (∑ i ∈ leaves pivot, (y i : ℝ)) = ∑ _ ∈ leaves pivot, (z : ℝ) := by
        exact sum_congr rfl (fun i member => yLeaf i (mem_erase.mp member).1)
      simp [sumConst, nsmul_eq_mul]
    refine ⟨y, ?_, ?_⟩
    · intro i
      by_cases same : i = pivot
      · simpa [y, same] using max_grid_label r
      · simp only [y, ite_eq_right same]
        unfold parityOK
        omega
    · intro S member
      obtain ⟨T, hT, rfl⟩ := mem_image.mp member
      have sumSplit : (∑ i ∈ (univ : Row) \ T, (y i : ℝ)) + (∑ i ∈ T, (y i : ℝ)) =
          ∑ i, (y i : ℝ) := sum_sdiff (subset_univ T)
      rw [cast_score, score_twice]
      rcases mem_insert.mp hT with rfl | rest
      · simp only [sum_singleton, yPivot, sumY] at sumSplit ⊢
        linarith
      · have shape := (mem_filter.mp rest).2
        have sumT : (∑ i ∈ T, (y i : ℝ)) = 2 * (z : ℝ) := by
          have sumConst : (∑ i ∈ T, (y i : ℝ)) = ∑ _ ∈ T, (z : ℝ) := by
            apply sum_congr rfl
            intro i member
            exact yLeaf i (fun eq => shape.2 (eq ▸ member))
          simp [sumConst, shape.1, nsmul_eq_mul]
        rw [sumT, sumY] at sumSplit
        rw [sumY]
        linarith

private noncomputable def essential (M : Finset Row) : Finset Row := by
  classical
  exact M.filter (Minimal (· ∈ M))

private theorem mem_essential (M : Finset Row) {S : Row} :
    S ∈ essential M ↔ Minimal (· ∈ M) S := by
  classical
  exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨h.prop,h⟩⟩

private theorem essential_below (M : Finset Row) {S : Row} (member : S ∈ M) :
    ∃ T ∈ essential M, T ⊆ S := by
  obtain ⟨T, below, smallest⟩ := M.isPWO.exists_le_minimal member
  exact ⟨T, (mem_essential M).mpr smallest, below⟩

private theorem essential_antichain (M : Finset Row) : IsAntichain (· ⊆ ·) (↑(essential M) : Set Row) := by
  intro S hS T hT different sub
  exact different (((mem_essential M).mp hT).eq_of_le ((mem_essential M).mp hS).prop sub)

private theorem score_mono {S T : Row} (sub : S ⊆ T) (x : Fin 4 → ℤ) (nonneg : ∀ i, 0 ≤ x i) :
    signedAxisScore S x ≤ signedAxisScore T x := by
  apply sum_le_sum
  intro i _
  by_cases inside : i ∈ S
  · simp [inside, sub inside]
  · by_cases member : i ∈ T
    · simp [inside, member, nonneg i]
    · simp [inside, member]

private theorem four_axis_achieves_ceiling {m : ℕ} (M : Finset (Finset (Fin 4))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (s : ℝ)
    (feasible : s ∈ realScores M r rows) :
    achieves (groupedBest M r rows) ⌈s - 3 / 2⌉ := by
  obtain ⟨S, hS, _⟩ := essential_below M (rows 0).property
  obtain ⟨x, box, score⟩ := axis_labels_of_real_score M r rows complete s feasible
  have minimalScore (T : Row) (hT : T ∈ essential M) : s ≤ signedAxisScore T x :=
    score T ((mem_essential M).mp hT).prop
  obtain ⟨y, grid, close⟩ := four_axis_antichain_rounding r (essential M) ⟨S, hS⟩
    (four_axis_antichain_structural _ (essential_antichain M)) x s box minimalScore
  have nonneg (i : Fin 4) : 0 ≤ y i := (Int.natCast_nonneg _).trans (grid i).1
  apply grouped_grid_score_of_axis_labels M r rows complete _ y grid
  intro U hU
  obtain ⟨T, hT, sub⟩ := essential_below M hU
  have larger : ((signedAxisScore T y : ℤ) : ℝ) ≤ (signedAxisScore U y : ℤ) := by
    exact_mod_cast score_mono sub y nonneg
  apply Int.ceil_le.mpr
  linarith [close T hT]

/-- At any radius, a complete four-axis cover has zero grouped floor discrepancy. -/
theorem four_axis_floorGap_eq_zero {m : ℕ} (M : Finset (Finset (Fin 4))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) : floorGap M rows r = 0 := by
  let lo : ℤ := (r % 2 : ℕ)
  have loNonneg : 0 ≤ lo := Int.natCast_nonneg _
  have first : achieves (groupedBest M r rows) (-4 * lo) := by
    apply grouped_grid_score_of_axis_labels M r rows complete _ (fun _ => lo)
    · intro i
      dsimp [lo, parityOK]
      omega
    · intro S _
      calc
        _ = ∑ _ : Fin 4, -lo := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          by_cases h : i ∈ S <;> simp [h, neg_le_self loNonneg]
  obtain ⟨p, present, _⟩ := first
  have upper (s : ℝ) (feasible : s ∈ realScores M r rows) : s ≤ (p : ℝ) + 3 / 2 := by
    obtain ⟨q, qVal, close⟩ := four_axis_achieves_ceiling M r rows complete s feasible
    rw [present, Option.some.injEq] at qVal
    subst q
    linarith [Int.ceil_le.mp close]
  have grid : (p : ℝ) ∈ realScores M r rows :=
    grid_threshold_real M rows r complete p ⟨p, present, le_rfl⟩
  have lowerSup := le_csSup (show BddAbove (realScores M r rows) from ⟨(p : ℝ) + 3 / 2, upper⟩) grid
  have upperSup := csSup_le ⟨(p : ℝ), grid⟩ upper
  unfold floorGap
  rw [present]
  change ⌊(_ - (p : ℝ)) / 2⌋ = 0
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;> linarith

/-- For at most four bilateral axes the least physical odd-radius cutoff is zero. -/
theorem physical_cutoff_through_four_axes (k c : ℕ) (small : k ≤ 4) :
    IsLeast {t | PhysicalCutoff k t} c ↔ c = 0 := by
  by_cases four : k = 4
  · subst k
    have zero : IsLeast {t | PhysicalCutoff 4 t} 0 := by
      refine ⟨(uniform_physical_cutoff_iff_finite_window 4 0).mpr ?_, fun t _ => Nat.zero_le t⟩
      intro M m rows exception threshold length rowBound bij regular varies r low high odd
      rw [four_axis_floorGap_eq_zero M (r + 4) rows bij.surjective,
        four_axis_floorGap_eq_zero M r rows bij.surjective]
    exact ⟨fun least => least.unique zero, fun eq => eq ▸ zero⟩
  · exact physical_cutoff_isLeast_iff_eq_zero k c (by omega)

end D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset
