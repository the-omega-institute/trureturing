/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At most three bilateral axes give a zero least uniform odd-radius cutoff. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
import D5.S3.Combinatorics.Polycubes.ParityScoreRounding
import Mathlib.Combinatorics.SetFamily.LYM

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SmallOddRadiusOnset

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset
open GroupedRounding.OddRadiusOneExceptionEventual

set_option autoImplicit false

private def bit (positive : Bool) (value : ℝ) : ℝ := if positive then value else -value

/-- Real counts give signed labels on the original groups of a cover row. -/
theorem real_row_labels {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m+1) → ↥M) (x : ↥(groups M) → ℝ) (i : Fin (m+1)) :
    originalRows (groupMember rows) (rowOffset M r fun j => (rows j).val) x i =
      ∑ g : ↥(groups M), bit (groupMember rows i g) ((low M r g : ℝ) + 2 * x g) := by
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
  · simp [rowSign, coeff, bit, groupMember, member]
  · simp [rowSign, coeff, bit, groupMember, member]; ring


private theorem label_span {k : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (g : ↥(groups M)) : (low M r g : ℝ) + 2 * (groupCapacity r g : ℝ) = (high M r g : ℝ) := by
  exact_mod_cast (show low M r g + 2 * groupCapacity r g = high M r g by
    simpa [low, high, groupCapacity, Nat.cast_mul] using
      (span (axesAt M g.val).card r).symm)


open ParityScoreRounding
/-- The inclusion-minimal rows of a finite cover. -/
noncomputable def essentialRows {k : ℕ} (M : Finset (Finset (Fin k))) : Finset (Finset (Fin k)) := by
  classical
  exact M.filter (Minimal (· ∈ M))

/-- Membership in the essential rows is minimal membership in the original cover. -/
theorem mem_essentialRows {k : ℕ} (M : Finset (Finset (Fin k))) (S : Finset (Fin k)) :
    S ∈ essentialRows M ↔ Minimal (· ∈ M) S := by
  classical
  exact (mem_filter.trans ⟨fun h => h.2, fun h => ⟨h.prop, h⟩⟩)

/-- Every row in a finite cover contains an inclusion-minimal row. -/
theorem essentialRows_cover {k : ℕ} (M : Finset (Finset (Fin k))) {S : Finset (Fin k)}
    (hS : S ∈ M) : ∃ T ∈ essentialRows M, T ⊆ S := by
  classical
  obtain ⟨T, hTS, hT⟩ := M.isPWO.exists_le_minimal hS
  exact ⟨T, (mem_essentialRows M T).mpr hT, hTS⟩

private theorem essentialRows_card {k : ℕ} (M : Finset (Finset (Fin k))) (small : k ≤ 3) :
    (essentialRows M).card ≤ 3 := by
  classical
  have anti : IsAntichain (· ⊆ ·) (↑(essentialRows M) : Set (Finset (Fin k))) := by
    intro A hA B hB different incl
    have a := ((mem_essentialRows M A).mp hA).prop
    have b := (mem_essentialRows M B).mp hB
    exact different (b.eq_of_le a incl)
  have bound := anti.sperner
  simp only [Fintype.card_fin] at bound
  apply bound.trans
  interval_cases k <;> decide

private def signedCoefficient {k : ℕ} (S : Finset (Fin k)) (g : Finset (Finset (Fin k))) : ℝ :=
  if S ∈ g then 1 else -1

private theorem score_mono_on_cover {k : ℕ} (M : Finset (Finset (Fin k)))
    {T S : Finset (Fin k)} (hS : S ∈ M) (incl : T ⊆ S)
    (x : ↥(groups M) → ℝ) (nonneg : ∀ g, 0 ≤ x g) :
    ∑ g : ↥(groups M), signedCoefficient T g.val * x g ≤
      ∑ g : ↥(groups M), signedCoefficient S g.val * x g := by
  apply sum_le_sum
  intro g _
  obtain ⟨i, _, hi⟩ := mem_image.mp g.property
  have memberMono (hT : T ∈ g.val) : S ∈ g.val := by
    rw [← hi] at hT ⊢
    exact mem_filter.mpr ⟨hS, incl (mem_filter.mp hT).2⟩
  by_cases hT : T ∈ g.val
  · simp [signedCoefficient, hT, memberMono hT]
  · by_cases inS : S ∈ g.val
    · simp [signedCoefficient, hT, inS, nonneg g]
    · simp [signedCoefficient, hT, inS]

/-- At most three axes give zero floor gap for every complete cover order. -/
private theorem floorGap_eq_zero_of_le_three_axes {k m : ℕ} (small : k ≤ 3)
    (M : Finset (Finset (Fin k))) (r : ℕ) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) : floorGap M rows r = 0 := by
  classical
  let G := ↥(groups M)
  let K := ↥(essentialRows M)
  let l (g : G) := low M r g.val
  let u (g : G) := high M r g.val
  let a (S : K) (g : G) := signedCoefficient S.val g.val
  obtain ⟨T, hT, _⟩ := essentialRows_cover M (rows 0).property
  let _ : Nonempty K := ⟨⟨T, hT⟩⟩
  have cardK : Fintype.card K ≤ 3 := by
    simpa [K] using essentialRows_card M small
  have spanG (g : G) : (u g : ℝ) = (l g : ℝ) + 2 * (groupCapacity r g : ℝ) :=
    (label_span M r g).symm
  have lowLe (g : G) : l g ≤ u g := by
    exact_mod_cast (show (l g : ℝ) ≤ u g by
      rw [spanG]
      have h : (0 : ℝ) ≤ groupCapacity r g := Nat.cast_nonneg _
      linarith)
  have parity (g : G) : (u g - l g) % 2 = 0 := by
    have hs := span (axesAt M g.val).card r
    dsimp [u, l]; unfold high low
    omega
  have signs (S : K) (g : G) : a S g = 1 ∨ a S g = -1 := by
    by_cases h : S.val ∈ g.val <;> simp [a, signedCoefficient, h]
  obtain ⟨v, hV, optimal, z, grid, rounded⟩ :=
    signed_parity_approximation l u a (fun _ => 0) lowLe parity signs
  let loss := min (Fintype.card G) (if Fintype.card K = 3 then 1 else Fintype.card K - 1)
  have lossBoundNat : loss ≤ 1 := by
    apply (min_le_right _ _).trans
    split_ifs <;> omega
  have lossBound : (loss : ℝ) ≤ 1 := by exact_mod_cast lossBoundNat
  change ∀ S : K, v none - (loss : ℝ) ≤ 0 + ∑ g : G, a S g * (z g : ℝ) at rounded
  have gridNonneg (g : G) : (0 : ℝ) ≤ z g := by
    have h : 0 ≤ l g := by
      change 0 ≤ low M r g.val
      unfold low
      positivity
    exact_mod_cast h.trans (grid g).1
  let y (w : Finset (Finset (Fin k))) : ℤ := if h : w ∈ groups M then z ⟨w,h⟩ else 0
  have readY (g : G) : y g.val = z g := by simp [y, g.property]
  have attain : achieves (groupedBest M r rows) ⌈v none - 1⌉ := by
    apply (groupedBest_correct M r rows complete _).mpr
    refine ⟨y, fun w hw => ?_, fun S hS => ?_⟩
    · simpa only [readY (⟨w, hw⟩ : G), parityOK, l, u] using grid (⟨w, hw⟩ : G)
    · obtain ⟨T, hT, incl⟩ := essentialRows_cover M hS
      have near := rounded (⟨T,hT⟩ : K)
      change v none - (loss : ℝ) ≤ 0 + ∑ g : G, signedCoefficient T g.val * (z g : ℝ) at near
      have larger := score_mono_on_cover M hS incl (fun g => (z g : ℝ)) gridNonneg
      apply Int.ceil_le.mpr
      push_cast
      rw [← Finset.sum_attach, Finset.attach_eq_univ]
      change v none - 1 ≤ ∑ g : G, signedCoefficient S g.val * (y g.val : ℝ)
      simp only [readY]
      linarith
  obtain ⟨p, best, hp⟩ := attain
  have upper (s : ℝ) (feasible : s ∈ realScores M r rows) : s ≤ (p : ℝ) + 1 := by
    obtain ⟨x, box, hrows⟩ := feasible
    let lab (g : G) := (l g : ℝ) + 2 * x g
    let q (i : Option G) := i.elim s lab
    have hQ : q ∈ boundedScore (fun g => (l g : ℝ)) (fun g => (u g : ℝ)) a (fun _ => 0) := by
      refine ⟨fun g => ?_, fun S => ?_⟩
      · change (l g : ℝ) ≤ lab g ∧ lab g ≤ (u g : ℝ)
        rw [spanG]; dsimp [lab]
        constructor <;> linarith [(box g).1, (box g).2]
      · have memS := ((mem_essentialRows M S.val).mp S.property).prop
        obtain ⟨i, hi⟩ := complete ⟨S.val, memS⟩
        have rowEq : (rows i).val = S.val := congrArg Subtype.val hi
        have bound := hrows i
        rw [real_row_labels] at bound
        change s ≤ 0 + ∑ g : G, signedCoefficient S.val g.val * lab g
        rw [zero_add]
        convert bound using 1
        apply sum_congr rfl
        intro g _
        rw [show groupMember rows i g = decide (S.val ∈ g.val) by simp [groupMember, rowEq]]
        by_cases pos : S.val ∈ g.val <;> simp [signedCoefficient, bit, lab, l, pos]
    have realLe : s ≤ v none := optimal q hQ
    linarith [Int.ceil_le.mp hp]
  have feasibleP := grid_threshold_real M rows r complete p ⟨p, best, le_rfl⟩
  have supremumLower := le_csSup (show BddAbove (realScores M r rows) from ⟨(p : ℝ) + 1, upper⟩) feasibleP
  have supremumUpper := csSup_le ⟨(p : ℝ), feasibleP⟩ upper
  unfold floorGap
  rw [best]
  change ⌊(_ - (p : ℝ)) / 2⌋ = 0
  rw [Int.floor_eq_iff]
  constructor <;> norm_num <;> linarith

/-- With at most three bilateral axes the least natural uniform cutoff is zero. -/
theorem physical_cutoff_isLeast_iff_eq_zero (k c : ℕ) (small : k ≤ 3) :
    IsLeast {t | PhysicalCutoff k t} c ↔ c = 0 := by
  have zeroLeast : IsLeast {t | PhysicalCutoff k t} 0 := by
    refine ⟨(uniform_physical_cutoff_iff_finite_window k 0).mpr ?_, fun t _ => Nat.zero_le t⟩
    intro M m rows exception threshold length rowBound bij regular varies r lower upper odd
    rw [floorGap_eq_zero_of_le_three_axes small M (r + 4) rows bij.surjective,
      floorGap_eq_zero_of_le_three_axes small M r rows bij.surjective]
  exact ⟨fun least => least.unique zeroLeast, fun eq => eq ▸ zeroLeast⟩

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SmallOddRadiusOnset
