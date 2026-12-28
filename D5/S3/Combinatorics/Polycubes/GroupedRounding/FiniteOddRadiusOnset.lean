/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite cover-and-radius window characterizes the uniform physical odd-radius cutoff. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionCutoffLowerBound
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionEventual

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset

open Finset
open CooperativeFillTime ConvexFillRate FillTimePeriodicity GroupedFillTick IntervalGroupedScore
open IntervalRowFiber IntervalThresholdObstruction MembershipParityFill OddBoundaryCapacity OrderedFillProbe
open OddRadiusOneExceptionCutoffLowerBound OddRadiusOneExceptionEventual

/-! First-occurrence order preserves the optima and cannot add membership changes. -/

private theorem equal_of_no_flip (f : ℕ → Bool) (a b : ℕ) (hab : a ≤ b)
    (constant : ∀ i, a ≤ i → i < b → f i = f (i + 1)) : f a = f b := by
  induction b with
  | zero =>
    have h : a = 0 := by omega
    rw [h]
  | succ b ih =>
    by_cases h : a = b+1
    · rw [h]
    · have ha : a ≤ b := by omega
      exact (ih ha (fun i hai hib => constant i hai (by omega))).trans
        (constant b ha (by omega))

private theorem flip_between (f : ℕ → Bool) (a b : ℕ) (hab : a ≤ b) (different : f a ≠ f b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≠ f (i+1) := by
  by_contra! noFlip
  exact different (equal_of_no_flip f a b hab noFlip)

private theorem changes_card_subsequence_le {m n : ℕ} {G : Type*}
    (member : Fin (n+1) → G → Bool) (sub : Fin (m+1) → Fin (n+1))
    (order : StrictMono sub) (group : G) :
    (changes (fun i g => member (sub i) g) group).card ≤ (changes member group).card := by
  classical
  let sampled := changes (fun i g => member (sub i) g) group
  let original := changes member group
  let bits (t : ℕ) : Bool := if ht : t < n+1 then member ⟨t, ht⟩ group else false
  have chooseFlip (i : ↥sampled) : ∃ j : ↥original,
      (sub i.val.castSucc).val ≤ j.val.val ∧ j.val.val < (sub i.val.succ).val := by
    have before : sub i.val.castSucc < sub i.val.succ := order Fin.castSucc_lt_succ
    have changesHere : member (sub i.val.castSucc) group ≠ member (sub i.val.succ) group :=
      (Finset.mem_filter.mp i.property).2
    have varied : bits (sub i.val.castSucc).val ≠ bits (sub i.val.succ).val := by
      simpa only [bits, Fin.isLt, dite_eq_left, Fin.eta] using changesHere
    obtain ⟨j, lower, upper, flip⟩ := flip_between bits _ _ before.le varied
    have jlt : j < n := by
      have limit := (sub i.val.succ).isLt
      omega
    have hj : (⟨j, jlt⟩ : Fin n) ∈ original := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have j0 : j < n+1 := by omega
      have j1 : j+1 < n+1 := by omega
      rw [show bits j = member (Fin.castSucc ⟨j, jlt⟩) group by simp only [bits, dite_eq_left j0]; rfl,
          show bits (j+1) = member (Fin.succ ⟨j, jlt⟩) group by simp only [bits, dite_eq_left j1]; rfl] at flip
      exact flip
    exact ⟨⟨⟨j, jlt⟩, hj⟩, lower, upper⟩
  choose select bound using chooseFlip
  have separates (i j : ↥sampled) (early : i.val < j.val) : select i ≠ select j := by
    have gap : i.val.succ ≤ j.val.castSucc := by
      have lt : i.val.val < j.val.val := early
      apply Fin.mk_le_mk.mpr
      change i.val.val + 1 ≤ j.val.val
      omega
    have ordered : sub i.val.succ ≤ sub j.val.castSucc := order.monotone gap
    intro same
    have right := (bound i).2
    have left := (bound j).1
    have step : (sub i.val.succ).val ≤ (sub j.val.castSucc).val := ordered
    rw [same] at right
    omega
  have injective : Function.Injective select := by
    intro i j same
    apply Subtype.ext
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with early | late
    · exact separates i j early same
    · exact separates j i late same.symm
  change sampled.card ≤ original.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective select injective

/-- Retaining only first occurrences gives a bijective row listing with the same root. -/
private theorem first_occurrence_order {n : ℕ} {Row : Type*} (rows : Fin (n+1) → Row)
    (complete : Function.Surjective rows) :
    ∃ (m : ℕ) (sub : Fin (m+1) → Fin (n+1)),
      StrictMono sub ∧ sub 0 = 0 ∧ Function.Bijective (rows ∘ sub) := by
  classical
  let first := univ.filter fun i : Fin (n+1) => ∀ j < i, rows j ≠ rows i
  have root : (0 : Fin (n+1)) ∈ first := by simp [first]
  have hn : 0 < first.card := Finset.card_pos.mpr ⟨0, root⟩
  let m := first.card - 1
  have size : first.card = m+1 := by dsimp [m]; omega
  let sorted := first.orderIsoOfFin size
  let sub (i : Fin (m+1)) : Fin (n+1) := (sorted i).val
  have mono : StrictMono sub := fun _ _ h => sorted.strictMono h
  have noEarlier (i : Fin (m+1)) : ∀ j < sub i, rows j ≠ rows (sub i) :=
    (mem_filter.mp (sorted i).property).2
  obtain ⟨atZero, eqZero⟩ := sorted.surjective ⟨0, root⟩
  have zeroValue : sub atZero = 0 := congrArg Subtype.val eqZero
  have rootValue : sub 0 = 0 := le_antisymm (zeroValue ▸ mono.monotone (Fin.zero_le _)) (Fin.zero_le _)
  refine ⟨m, sub, mono, rootValue, ⟨?_, ?_⟩⟩
  · intro i j eq
    by_contra unequal
    rcases lt_or_gt_of_ne unequal with h | h
    · exact noEarlier j (sub i) (mono h) eq
    · exact noEarlier i (sub j) (mono h) eq.symm
  · intro value
    obtain ⟨i, hi⟩ := complete value
    let matching := univ.filter fun j : Fin (n+1) => rows j = value
    have hm : matching.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let j := matching.min' hm
    have hMatching : j ∈ matching := min'_mem matching hm
    have hj : rows j = value := (mem_filter.mp hMatching).2
    have hjFirst : j ∈ first := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro k hk eq
      have member : k ∈ matching := mem_filter.mpr ⟨mem_univ _, eq.trans hj⟩
      exact (not_lt_of_ge (min'_le matching k member)) hk
    obtain ⟨q, hq⟩ := sorted.surjective ⟨j, hjFirst⟩
    have values : sub q = j := congrArg Subtype.val hq
    exact ⟨q, congrArg rows values |>.trans hj⟩

/-- The one-exception hypotheses survive the removal of repeated rows. -/
private theorem one_exception_order_compression {n : ℕ} {Row G : Type*}
    (rows : Fin (n+1) → Row) (complete : Function.Surjective rows)
    (member : Row → G → Bool) (exception : G)
    (regular : ∀ g, g ≠ exception → (changes (fun i => member (rows i)) g).card ≤ 2)
    (varies : ∃ i, member (rows i) exception ≠ member (rows 0) exception) :
    ∃ (m : ℕ) (sub : Fin (m+1) → Fin (n+1)), StrictMono sub ∧ sub 0 = 0 ∧
      Function.Bijective (rows ∘ sub) ∧
      (∀ g, g ≠ exception → (changes (fun i => member (rows (sub i))) g).card ≤ 2) ∧
      (∃ j, member (rows (sub j)) exception ≠ member (rows (sub 0)) exception) := by
  obtain ⟨m, sub, order, root, bijective⟩ := first_occurrence_order rows complete
  refine ⟨m, sub, order, root, bijective, ?_, ?_⟩
  · intro g ordinary
    exact (changes_card_subsequence_le (fun i => member (rows i)) sub order g).trans
      (regular g ordinary)
  · obtain ⟨i, hi⟩ := varies
    obtain ⟨j, eq⟩ := bijective.surjective (rows i)
    refine ⟨j, ?_⟩
    change member ((rows ∘ sub) j) exception ≠ member (rows (sub 0)) exception
    rwa [eq, root]


private theorem grid_invariant {k m n : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m+1) → ↥M) (other : Fin (n+1) → ↥M)
    (complete : Function.Surjective rows) (completeOther : Function.Surjective other) :
    groupedBest M r rows = groupedBest M r other := by
  have same (q : ℤ) : achieves (groupedBest M r rows) q ↔ achieves (groupedBest M r other) q :=
    (groupedBest_correct M r rows complete q).trans (groupedBest_correct M r other completeOther q).symm
  cases left : groupedBest M r rows with
  | none =>
    cases right : groupedBest M r other with
    | none => rfl
    | some b =>
      have impossible := (same b).mpr (by simp [right, achieves])
      simp [left, achieves] at impossible
  | some a =>
    cases right : groupedBest M r other with
    | none =>
      have impossible := (same a).mp (by simp [left, achieves])
      simp [right, achieves] at impossible
    | some b =>
      have ab := (same a).mp (by simp [left, achieves])
      have ba := (same b).mpr (by simp [right, achieves])
      simp [left, right, achieves] at ab ba
      exact congrArg some (le_antisymm ab ba)

private theorem real_invariant {k m n : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m+1) → ↥M) (other : Fin (n+1) → ↥M)
    (complete : Function.Surjective rows) (completeOther : Function.Surjective other) :
    realScores M r rows = realScores M r other := by
  have row_eq (x : ↥(groups M) → ℝ) (i : Fin (m+1)) (j : Fin (n+1)) (eq : rows i = other j) :
      originalRows (groupMember rows) (rowOffset M r (fun b => (rows b).val)) x i =
      originalRows (groupMember other) (rowOffset M r (fun b => (other b).val)) x j := by
    have same := congrArg Subtype.val eq
    simp [originalRows, groupMember, rowOffset, rowSign, same]
  ext q
  change (∃ x, _ ∧ _) ↔ (∃ x, _ ∧ _)
  constructor
  · rintro ⟨x, cap, bound⟩
    refine ⟨x, cap, fun j => ?_⟩
    obtain ⟨i, hi⟩ := complete (other j)
    exact (row_eq x i j hi) ▸ bound i
  · rintro ⟨x, cap, bound⟩
    refine ⟨x, cap, fun i => ?_⟩
    obtain ⟨j, hj⟩ := completeOther (rows i)
    exact (row_eq x i j hj.symm).symm ▸ bound j

/-- A complete one-exception listing can be taken bijective without changing either score. -/
private theorem finite_order_representative {k n : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (n+1) → ↥M) (complete : Function.Surjective rows)
    (exception : ↥(groups M))
    (regular : ∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) :
    ∃ (m : ℕ) (short : Fin (m+1) → ↥M),
      m+1 = M.card ∧ Function.Bijective short ∧
      (∀ g, g ≠ exception → (changes (groupMember short) g).card ≤ 2) ∧
      (∃ i, groupMember short i exception ≠ groupMember short 0 exception) ∧
      ∀ r, sSup (realScores M r short) = sSup (realScores M r rows) ∧
        groupedBest M r short = groupedBest M r rows := by
  obtain ⟨m, sub, _, _, completeShort, regularShort, variesShort⟩ :=
    one_exception_order_compression rows complete
      (fun row (g : ↥(groups M)) => decide (row.val ∈ g.val)) exception regular varies
  refine ⟨m, rows ∘ sub, ?_, completeShort, regularShort, variesShort, fun r => ⟨?_, ?_⟩⟩
  · simpa only [Fintype.card_fin, Fintype.card_coe] using
      Fintype.card_congr (Equiv.ofBijective _ completeShort)
  · rw [real_invariant M r _ rows completeShort.surjective complete]
  · exact grid_invariant M r _ rows completeShort.surjective complete

private theorem range_card_le_of_step_cover {n : ℕ} {A : Type*} [DecidableEq A]
    (f : Fin (n+1) → A) (edges : Finset (Fin n))
    (hit : ∀ i, f i.castSucc ≠ f i.succ → i ∈ edges) :
    (univ.image f).card ≤ edges.card + 1 := by
  let starts : Finset (Fin (n+1)) := insert 0 (edges.image Fin.succ)
  have covered (i : Fin (n+1)) : f i ∈ starts.image f := by
    induction i using Fin.induction with
    | zero => exact mem_image_of_mem f (mem_insert_self _ _)
    | succ i ih =>
      by_cases same : f i.castSucc = f i.succ
      · exact same ▸ ih
      · exact mem_image_of_mem f
          (mem_insert_of_mem (mem_image_of_mem Fin.succ (hit i same)))
  calc
    (univ.image f).card ≤ (starts.image f).card := by
      apply card_le_card
      rintro _ hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact covered i
    _ ≤ starts.card := card_image_le
    _ ≤ edges.card + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

private theorem one_exception_pattern_range_le {n : ℕ} {G : Type*}
    [Fintype G] [DecidableEq G] (bits : Fin (n+1) → G → Bool) (e : G)
    (regular : ∀ g ≠ e, (changes bits g).card ≤ 2) :
    (univ.image bits).card ≤ 2 * (2 * (Fintype.card G - 1) + 1) := by
  let ordinary := (univ : Finset G).erase e
  let proj (i : Fin (n+1)) (g : ↥ordinary) := bits i g
  let edges := ordinary.biUnion (changes bits)
  have hit (i : Fin n) (diff : proj i.castSucc ≠ proj i.succ) : i ∈ edges := by
    by_contra missing
    apply diff
    funext g
    by_contra changed
    exact missing (mem_biUnion.mpr ⟨g.val, g.property, mem_filter.mpr ⟨mem_univ _, changed⟩⟩)
  have edgeBound : edges.card ≤ 2 * (Fintype.card G - 1) := by
    calc
      edges.card ≤ ∑ g ∈ ordinary, (changes bits g).card := card_biUnion_le
      _ ≤ ∑ _g ∈ ordinary, 2 :=
        sum_le_sum fun g hg => regular g (mem_erase.mp hg).1
      _ = 2 * (Fintype.card G - 1) := by
        simp [ordinary, card_erase_of_mem (mem_univ e), Nat.mul_comm]
  have projBound := (range_card_le_of_step_cover proj edges hit).trans
    (Nat.add_le_add_right edgeBound 1)
  let encode (row : ↥(univ.image bits)) : ↥(univ.image proj) × Bool :=
    (⟨fun g => row.val g, by
        obtain ⟨i, _, eq⟩ := mem_image.mp row.property
        exact mem_image.mpr ⟨i, mem_univ _, by
          funext g
          exact congrFun eq g.val⟩⟩, row.val e)
  have injective : Function.Injective encode := by
    intro a b eq
    apply Subtype.ext
    funext g
    by_cases same : g = e
    · subst g
      exact congrArg Prod.snd eq
    · let col : ↥ordinary := ⟨g, mem_erase.mpr ⟨same, mem_univ _⟩⟩
      exact congrFun (congrArg (fun x => (x.1).val) eq) col
  have count := Fintype.card_le_of_injective encode injective
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_bool] at count
  simpa only [Nat.mul_comm] using count.trans (Nat.mul_le_mul_right 2 projBound)

/-- The one-exception change budget bounds how many different rows can occur. -/
private theorem one_exception_cover_card_bound {k n : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (n+1) → ↥M) (complete : Function.Surjective rows)
    (e : ↥(groups M))
    (regular : ∀ g ≠ e, (changes (groupMember rows) g).card ≤ 2) :
    M.card ≤ 2 * (2 * ((groups M).card - 1) + 1) := by
  classical
  let pattern (row : ↥M) (g : ↥(groups M)) := decide (row.val ∈ g.val)
  have cardLe : M.card ≤ (univ.image (groupMember rows)).card := by
    let encode (row : ↥M) : ↥(univ.image (groupMember rows)) :=
      ⟨pattern row, by
        obtain ⟨i, hi⟩ := complete row
        exact mem_image.mpr ⟨i, mem_univ _, by
          funext g
          change decide ((rows i).val ∈ g.val) = decide (row.val ∈ g.val)
          rw [hi]⟩⟩
    have injective : Function.Injective encode := by
      intro a b eq
      apply Subtype.ext
      ext j
      let g : ↥(groups M) := ⟨mask M j, mem_image_of_mem (mask M) (mem_univ j)⟩
      have same := congrFun (congrArg Subtype.val eq) g
      change decide (a.val ∈ mask M j) = decide (b.val ∈ mask M j) at same
      simpa [mask, a.property, b.property] using same
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encode injective
  exact cardLe.trans (by simpa only [Fintype.card_coe] using
    one_exception_pattern_range_le (groupMember rows) e regular)

/-- The upward closure of the cover is given by natural weights and quota. -/
def NaturalThreshold {k : ℕ} (M : Finset (Finset (Fin k))) : Prop :=
  ∃ (w : Fin k → ℕ) (q : ℕ), ∀ S, (∃ U ∈ M, U ⊆ S) ↔ winning w q S

/-- The floor of half the real-minus-grid grouped score. -/
noncomputable def floorGap {k m : ℕ}
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M) (r : ℕ) : ℤ :=
  ⌊(sSup (realScores M r rows) - ((groupedBest M r rows).getD 0 : ℤ)) / 2⌋

/-- The uniform cutoff condition can be checked on bounded-size bijective listings at
odd radii below the established uniform bound. -/
private theorem uniform_threshold_cutoff_iff_finite_window (k cut : ℕ) :
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)),
      NaturalThreshold M →
      Function.Surjective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, cut ≤ r → r % 2 = 1 → floorGap M rows (r + 4) = floorGap M rows r) ↔
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)),
      NaturalThreshold M →
      m + 1 = M.card → M.card ≤ 4 * k - 2 →
      Function.Bijective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, cut ≤ r → r < 32 * k + 48 → r % 2 = 1 →
        floorGap M rows (r + 4) = floorGap M rows r) := by
  constructor
  · intro full M m rows exception threshold _ _ bij regular varies r lower _ odd
    exact full M m rows exception threshold bij.surjective regular varies r lower odd
  · intro finite M m rows exception threshold complete regular varies r lower odd
    by_cases far : 32 * k + 48 ≤ r
    · exact congrArg (fun gap : ℝ => ⌊gap / 2⌋)
        (grouped_gap_mod_four_above M rows exception complete regular varies r far odd)
    · obtain ⟨n, short, length, bij, shortRegular, shortVaries, scores⟩ :=
        finite_order_representative M rows complete exception regular varies
      have groupsLe : (groups M).card ≤ k := by
        calc
          (groups M).card ≤ (univ : Finset (Fin k)).card := card_image_le
          _ = k := by simp
      have groupsPositive : 0 < (groups M).card :=
        Finset.card_pos.mpr ⟨exception.val, exception.property⟩
      have rowBound := one_exception_cover_card_bound M short bij.surjective exception shortRegular
      have small : M.card ≤ 4 * k - 2 := by omega
      have same (t : ℕ) : floorGap M short t = floorGap M rows t := by
        unfold floorGap
        rw [(scores t).1, (scores t).2]
      rw [← same (r + 4), ← same r]
      exact finite M n short exception threshold length small bij shortRegular shortVaries
        r lower (lt_of_not_ge far) odd


/-- The upward closure equals the positive sets of the rectangle threshold. -/
def ExactCover {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) : Prop :=
  ∀ S, (∃ U ∈ M, U ⊆ S) ↔
    S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet

/-- Floored relaxed time minus a given physical tick. -/
noncomputable def physicalGap {k m : ℕ} (D : ℕ) (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (r tick : ℕ) : ℤ :=
  ⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + sSup (realScores M r rows)) / 2⌋ - (tick : ℤ)

private theorem physicalGap_eq_floorGap {d k m : ℕ}
    (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (reachable : (feasibleVectors L R D).Nonempty) (distanceBound : k ≤ D)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (complete : Function.Surjective rows) (cover : ExactCover L R D e M)
    (r tick : ℕ) (least : IsLeast {n | AttainableBy L R (r + 1) D n} tick) :
    physicalGap D M rows r tick = floorGap M rows r := by
  have cardinal : (bilateralAxes L R).card = k := by
    simpa [Axis] using (Fintype.card_congr e).symm
  have axesBound : (bilateralAxes L R).card ≤ D := cardinal ▸ distanceBound
  have signs := signFamily_nonempty L R D reachable
  exact physical_gap_eq_grouped_gap L R D e signs axesBound M rows complete
    (fun U hu => (cover U).mp ⟨U, hu, Subset.rfl⟩) (fun S hs => (cover S).mpr hs) r tick least

/-- The physical floor gap repeats at step four on all eligible odd radii. -/
def PhysicalCutoff (k cut : ℕ) : Prop :=
  ∀ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
    (exception : ↥(groups M)),
    (feasibleVectors L R D).Nonempty → k ≤ D → ExactCover L R D e M →
    Function.Surjective rows →
    (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
    (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
    ∀ r, cut ≤ r → r % 2 = 1 →
    ∀ first next, IsLeast {n | AttainableBy L R (r + 1) D n} first →
      IsLeast {n | AttainableBy L R (r + 4 + 1) D n} next →
      physicalGap D M rows (r + 4) next = physicalGap D M rows r first

/-- An exact finite-window criterion for the uniform physical cutoff. -/
theorem uniform_physical_cutoff_iff_finite_window (k cut : ℕ) :
    PhysicalCutoff k cut ↔
    (∀ (M : Finset (Finset (Fin k))) (m : ℕ) (rows : Fin (m + 1) → ↥M)
      (exception : ↥(groups M)),
      NaturalThreshold M →
      m + 1 = M.card → M.card ≤ 4 * k - 2 →
      Function.Bijective rows →
      (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      (∃ i, groupMember rows i exception ≠ groupMember rows 0 exception) →
      ∀ r, cut ≤ r → r < 32 * k + 48 → r % 2 = 1 →
        floorGap M rows (r + 4) = floorGap M rows r) := by
  rw [← uniform_threshold_cutoff_iff_finite_window]
  constructor
  · intro physical M m rows exception threshold complete regular varies r lower odd
    have nonempty : M.Nonempty := ⟨(rows 0).val, (rows 0).property⟩
    obtain ⟨d, L, R, D, e, reachable, distanceBound, cover⟩ :=
      (natural_threshold_iff_reachable_cover M nonempty).mp threshold
    have cardinal : (bilateralAxes L R).card = k := by
      simpa [Axis] using (Fintype.card_congr e).symm
    have axesBound : (bilateralAxes L R).card ≤ D := cardinal ▸ distanceBound
    obtain ⟨_, _, _, N, hN, _⟩ := eventual_optimal_fill_period L R D axesBound reachable
    have first := hN (r + 1) (by omega)
    have next := hN (r + 4 + 1) (by omega)
    have compare := physical d L R D e M m rows exception reachable distanceBound cover
      complete regular varies r lower odd _ _ first next
    rw [physicalGap_eq_floorGap L R D e reachable distanceBound M rows complete cover _ _ next,
      physicalGap_eq_floorGap L R D e reachable distanceBound M rows complete cover _ _ first]
      at compare
    exact compare
  · intro grouped d L R D e M m rows exception reachable distanceBound cover complete regular varies
      r lower odd first next firstLeast nextLeast
    have nonempty : M.Nonempty := ⟨(rows 0).val, (rows 0).property⟩
    have threshold : NaturalThreshold M :=
      (natural_threshold_iff_reachable_cover M nonempty).mpr
        ⟨d, L, R, D, e, reachable, distanceBound, cover⟩
    rw [physicalGap_eq_floorGap L R D e reachable distanceBound M rows complete cover _ _ nextLeast,
      physicalGap_eq_floorGap L R D e reachable distanceBound M rows complete cover _ _ firstLeast]
    exact grouped M m rows exception threshold complete regular varies r lower odd

end D5.S3.Combinatorics.Polycubes.GroupedRounding.FiniteOddRadiusOnset
