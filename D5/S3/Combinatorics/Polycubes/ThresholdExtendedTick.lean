/- GID: D5/S3/Combinatorics/Polycubes/ThresholdExtendedTick
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/ThresholdExtendedTick
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Card]
   utility: none
   digest: Two-change threshold listings preserve floored ticks through radius plus six axes. -/

import D5.S3.Combinatorics.Polycubes.ThresholdBoundaryTick
import D5.S3.Combinatorics.Polycubes.ThresholdCommonAxisRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.ThresholdExtendedTick

open Finset
open IntervalRowFiber IntervalThresholdObstruction MembershipParityFill
open IntervalGroupedScore GroupedFillTick ThresholdPairCarriers ThresholdPairOptima
open ThresholdBoundaryTick ThresholdCommonAxisRows ThresholdRelaxedTick

private theorem next_nested_carrier_sizes {k r : ℕ} {w : Fin k → ℕ} {q : ℕ}
    {A B C D : Finset (Fin k)} (radius : 3 ≤ r) (width : k = r + 6)
    (acNe : A ≠ C) (mA : minimalWinner w q A) (mC : minimalWinner w q C)
    (parity : A.card % 2 = C.card % 2) (cost : carrierCost r A C = carrierCost r B D)
    (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) :
    ((A ∩ C) \ (B ∩ D)).card = 1 ∧
      (((A \ C).card + (C \ A).card = 2) ∨
       ((A \ C).card + (C \ A).card = 4 ∧ (B ∩ D).card + (B ∪ D)ᶜ.card = 1)) := by
  classical
  let K := B ∩ D
  let I := (A ∩ C) \ K
  let L := A \ C
  let R := C \ A
  have iPos : 0 < I.card := by
    rw [card_pos]
    by_contra! none
    exact (Finset.ssubset_iff_subset_ne.mp intersections).2
      (subset_antisymm intersections.subset (sdiff_eq_empty_iff_subset.mp none))
  have lPos : 0 < L.card := by
    rw [card_pos]
    by_contra! none
    exact mC.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_eq_empty_iff_subset.mp none,acNe⟩) mA.1
  have rPos : 0 < R.card := by
    rw [card_pos]
    by_contra! none
    exact mA.2 C (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_eq_empty_iff_subset.mp none,acNe.symm⟩) mC.1
  have coreCard : I.card + K.card = (A ∩ C).card := card_sdiff_add_card_eq_card intersections.subset
  have aCard : L.card + (A ∩ C).card = A.card := card_sdiff_add_card_inter A C
  have cCard : R.card + (A ∩ C).card = C.card := by
    simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
  have pairCount := card_union_add_card_inter A C
  have bdCard := card_sdiff_add_card_eq_card unions
  rw [card_pair_optima_of_nested_carriers unions intersections.subset cost] at bdCard
  change r * I.card + (A ∪ C).card = (B ∪ D).card at bdCard
  have covers : (B ∪ D).card + (B ∪ D)ᶜ.card = k := by
    simpa using card_add_card_compl (B ∪ D)
  have iOne : I.card = 1 := by
    by_contra h
    have more : 2 ≤ I.card := by omega
    have mul := Nat.mul_le_mul_left r more
    omega
  rw [iOne, Nat.mul_one] at bdCard
  have split : L.card + R.card = 2 ∨ L.card + R.card = 4 := by omega
  refine ⟨iOne, split.imp id ?_⟩
  intro wide
  change L.card + R.card = 4 at wide
  refine ⟨wide, ?_⟩
  change K.card + (B ∪ D)ᶜ.card = 1
  omega

private theorem exists_preimage_of_subset_map {k h : ℕ}
    (e : Fin h ↪ Fin k) {S : Finset (Fin h)} {T : Finset (Fin k)}
    (sub : T ⊆ S.map e) :
    ∃ W : Finset (Fin h), W.map e = T := by
  classical
  refine ⟨S.filter (fun i => e i ∈ T), ?_⟩
  ext j
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hi).2
  · intro h
    obtain ⟨i, hi, rfl⟩ := mem_map.mp (sub h)
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩

private theorem minimal_winner_map_iff {k h : ℕ}
    (w : Fin k → ℕ) (q : ℕ) (e : Fin h ↪ Fin k) (S : Finset (Fin h)) :
    minimalWinner (w ∘ e) q S ↔ minimalWinner w q (S.map e) := by
  have win (U : Finset (Fin h)) :
      winning (w ∘ e) q U ↔ winning w q (U.map e) := by
    simp [winning, sum_map]
  constructor
  · intro h
    refine ⟨(win S).mp h.1, ?_⟩
    intro T proper hT
    obtain ⟨W, rfl⟩ := exists_preimage_of_subset_map e proper.subset
    exact h.2 W (map_ssubset_map.mp proper) ((win W).mpr hT)
  · intro h
    refine ⟨(win S).mpr h.1, ?_⟩
    intro T proper hT
    exact h.2 (T.map e) (map_ssubset_map.mpr proper) ((win T).mp hT)

private theorem carrier_cost_map_eq {k h r : ℕ}
    (e : Fin h ↪ Fin k) (S T : Finset (Fin h)) :
    carrierCost r (S.map e) (T.map e) = carrierCost r S T := by
  simp [carrierCost, ← map_union, ← map_inter]

private theorem complete_restriction_has_two_changes {k h n : ℕ}
    {w : Fin k → ℕ} {q : ℕ} (e : Fin h ↪ Fin k)
    (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ x, (changes (fun i j => decide (j ∈ rows i)) x).card ≤ 2)
    (nonempty : ∃ S, minimalWinner (w ∘ e) q S) :
    ∃ (m : ℕ) (selected : Fin (m + 1) → Finset (Fin h)),
      (∀ S, minimalWinner (w ∘ e) q S ↔ ∃ i, selected i = S) ∧
      (∀ x, (changes (fun i j => decide (j ∈ selected i)) x).card ≤ 2) := by
  classical
  let chosen := univ.filter fun i => ∃ W : Finset (Fin h), W.map e = rows i
  have chosen_nonempty : chosen.Nonempty := by
    obtain ⟨S,hS⟩ := nonempty
    obtain ⟨i, hi⟩ := (complete (S.map e)).mp ((minimal_winner_map_iff w q e S).mp hS)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _,S,hi.symm⟩⟩
  let m := chosen.card - 1
  have card_chosen : chosen.card = m + 1 := by
    have h := card_pos.mpr chosen_nonempty
    dsimp [m]
    omega
  let ordered := chosen.orderIsoOfFin card_chosen
  let positions := chosen.orderEmbOfFin card_chosen
  have membership (i : Fin (m + 1)) :
      ∃ W : Finset (Fin h), W.map e = rows (positions i) :=
    (mem_filter.mp (ordered i).property).2
  choose restricted map_rows using membership
  refine ⟨m, restricted, ?_, ?_⟩
  · intro S
    constructor
    · intro win
      obtain ⟨i, hi⟩ := (complete (S.map e)).mp ((minimal_winner_map_iff w q e S).mp win)
      have ic : i ∈ chosen := mem_filter.mpr ⟨mem_univ _,S,hi.symm⟩
      obtain ⟨j,jEq⟩ := ordered.surjective ⟨i,ic⟩
      have posEq : positions j = i := congrArg Subtype.val jEq
      exact ⟨j, map_injective e ((map_rows j).trans (posEq ▸ hi))⟩
    · rintro ⟨i,rfl⟩
      refine (minimal_winner_map_iff w q e _).mpr ?_
      rw [map_rows]
      exact (complete _).mpr ⟨positions i,rfl⟩
  · intro x
    have relation (i : Fin (m + 1)) :
        decide (x ∈ restricted i) = decide (e x ∈ rows (positions i)) := by
      rw [← map_rows]
      simp
    have change_restrict :
        (changes (fun i (_ : Unit) => decide (x ∈ restricted i)) ()).card ≤
          (changes (fun i (_ : Unit) => decide (e x ∈ rows i)) ()).card := by
      simp only [relation]
      exact restrict_changes (fun i => decide (e x ∈ rows i)) positions
    change (changes (fun i j => decide (j ∈ restricted i)) x).card ≤ 2
    exact change_restrict.trans (bound (e x))

/-- Removing an axis unused by the four witnesses preserves the tie and its minimality. -/
theorem no_opposite_optima_with_missing_axis {k n r limit : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ x, (changes (fun i j => decide (j ∈ rows i)) x).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (width : k ≤ limit + 1)
    (exclude : ∀ h m : ℕ, h ≤ limit → ∀ (w' : Fin h → ℕ)
      (rows' : Fin (m + 1) → Finset (Fin h)),
      (∀ S, minimalWinner w' q S ↔ ∃ i, rows' i = S) →
      (∀ i, (changes (fun j u => decide (u ∈ rows' j)) i).card ≤ 2) →
      (∀ S T, minimalWinner w' q S → minimalWinner w' q T → target ≤ carrierCost r S T) →
      ¬ (∃ A B C D, oppositeParityPairsAtCost (r := r) w' q target A B C D))
    {A B C D : Finset (Fin k)} {x : Fin k}
    (missing : x ∉ (A ∪ C) ∪ (B ∪ D))
    (opt : oppositeParityPairsAtCost (r := r) w q target A B C D) : False := by
  classical
  let keep := (univ : Finset (Fin k)).erase x
  let e : Fin keep.card ↪ Fin k := (keep.orderEmbOfFin rfl).toEmbedding
  have onto (S : Finset (Fin k)) (not_x : x ∉ S) :
      ∃ T : Finset (Fin keep.card), T.map e = S := by
    have all : univ.map e = keep := by
      ext i
      constructor
      · intro h
        obtain ⟨j, _, rfl⟩ := mem_map.mp h
        exact (keep.orderIsoOfFin rfl j).property
      · intro h
        obtain ⟨j, hj⟩ := (keep.orderIsoOfFin rfl).surjective ⟨i,h⟩
        exact mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
    apply exists_preimage_of_subset_map e (S := univ)
    rw [all]
    exact fun i hi => mem_erase.mpr ⟨fun eq => not_x (eq ▸ hi),mem_univ _⟩
  have keep_card : keep.card + 1 = k := by
    have pos : 0 < k := Nat.zero_lt_of_lt x.isLt
    have eq := card_erase_of_mem (mem_univ x)
    change keep.card = (univ : Finset (Fin k)).card - 1 at eq
    simp at eq
    omega
  obtain ⟨A', aEq⟩ := onto A (fun h => missing (mem_union_left _ (mem_union_left _ h)))
  obtain ⟨B', bEq⟩ := onto B (fun h => missing (mem_union_right _ (mem_union_left _ h)))
  obtain ⟨C', cEq⟩ := onto C (fun h => missing (mem_union_left _ (mem_union_right _ h)))
  obtain ⟨D', dEq⟩ := onto D (fun h => missing (mem_union_right _ (mem_union_right _ h)))
  obtain ⟨mA,mB,mC,mD,ac,bd,acPar,bdPar,abPar⟩ := opt
  have aMin := (minimal_winner_map_iff w q e A').mpr (aEq.symm ▸ mA)
  have bMin := (minimal_winner_map_iff w q e B').mpr (bEq.symm ▸ mB)
  have cMin := (minimal_winner_map_iff w q e C').mpr (cEq.symm ▸ mC)
  have dMin := (minimal_winner_map_iff w q e D').mpr (dEq.symm ▸ mD)
  obtain ⟨m, selected, complete', bound'⟩ :=
    complete_restriction_has_two_changes e rows complete bound ⟨A',aMin⟩
  have min' (S T : Finset (Fin keep.card))
      (sMin : minimalWinner (w ∘ e) q S) (tMin : minimalWinner (w ∘ e) q T) :
      target ≤ carrierCost r S T := by
    rw [← carrier_cost_map_eq e S T]
    exact minimum _ _ ((minimal_winner_map_iff w q e S).mp sMin)
      ((minimal_winner_map_iff w q e T).mp tMin)
  have nestedNone (P Q R S : Finset (Fin keep.card))
      (p : oppositeParityPairsAtCost (r := r) (w ∘ e) q target P Q R S) :
      False := by
    exact exclude _ _ (by omega) (w ∘ e) selected complete' bound' min' ⟨P,Q,R,S,p⟩
  exact nestedNone A' B' C' D' ⟨aMin,bMin,cMin,dMin,
    by rwa [← carrier_cost_map_eq e, aEq, cEq],
    by rwa [← carrier_cost_map_eq e, bEq, dEq],
    by simpa only [← card_map e, aEq, cEq] using acPar,
    by simpa only [← card_map e, bEq, dEq] using bdPar,
    by simpa only [← card_map e, aEq, bEq] using abPar⟩

private theorem unused_axis_rules_out_opposite_optima {k n r : ℕ}
    (w : Fin k → ℕ) (q target : ℕ) (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ x, (changes (fun i j => decide (j ∈ rows i)) x).card ≤ 2)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    (width : k ≤ r + 6) (rge : 3 ≤ r) (odd : r % 2 = 1)
    {A B C D : Finset (Fin k)} {x : Fin k}
    (missing : x ∉ (A ∪ C) ∪ (B ∪ D))
    (opt : oppositeParityPairsAtCost (r := r) w q target A B C D) : False :=
  no_opposite_optima_with_missing_axis (limit := r + 5) w q target rows complete bound minimum width
    (fun _ _ size weights listed every two least =>
      boundary_threshold_excludes_opposite_pairs weights q target listed every two least size rge odd) missing opt

/-- The nested-carrier comparison at the radius-plus-six boundary. -/
theorem next_width_nested_obstruction {k n r : ℕ}
    {w : Fin k → ℕ} {q target : ℕ} (rows : Fin (n + 1) → Finset (Fin k))
    (complete : ∀ S, minimalWinner w q S ↔ ∃ i, rows i = S)
    (bound : ∀ j, (changes (fun i c => decide (c ∈ rows i)) j).card ≤ 2)
    (width : k = r + 6) (rge : 3 ≤ r) (odd : r % 2 = 1)
    (minimum : ∀ S T, minimalWinner w q S → minimalWinner w q T → target ≤ carrierCost r S T)
    {A B C D : Finset (Fin k)} (opt : oppositeParityPairsAtCost (r := r) w q target A B C D)
    (acNe : A ≠ C) (unions : A ∪ C ⊆ B ∪ D) (intersections : B ∩ D ⊂ A ∩ C) : False := by
  classical
  obtain ⟨minA,minB,minC,minD,costAC,costBD,acParity,bdParity,opposite⟩ := opt
  have bPar : B.card % 2 ≠ A.card % 2 := opposite.symm
  have dPar : D.card % 2 ≠ A.card % 2 := by simpa only [← bdParity] using bPar
  obtain ⟨iOne, kinds⟩ := next_nested_carrier_sizes rge width acNe minA minC acParity
    (costAC.trans costBD.symm) unions intersections
  have leftPos : 0 < (A \ C).card := by
    rw [card_pos]
    by_contra! none
    exact minC.2 A (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_eq_empty_iff_subset.mp none,acNe⟩) minA.1
  have rightPos : 0 < (C \ A).card := by
    rw [card_pos]
    by_contra! none
    exact minA.2 C (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_eq_empty_iff_subset.mp none,acNe.symm⟩) minC.1
  rcases kinds with small | ⟨privateFour, remainder⟩
  · exact singleton_carriers_impossible w q rows complete bound A B C D unions intersections.subset
      iOne (by omega) (by omega) bPar dPar minA minB minC minD
  by_cases cover : B ∪ D = univ
  · have coreSize : (B ∩ D).card = 1 := by simpa [cover] using remainder
    obtain ⟨z,core⟩ := card_eq_one.mp coreSize
    obtain ⟨t,extra⟩ := card_eq_one.mp iOne
    have tExtra : t ∈ (A ∩ C) \ (B ∩ D) := by rw [extra]; simp
    have zt : z ≠ t := by
      intro e
      exact (mem_sdiff.mp tExtra).2 (by rw [core]; simp [e])
    have meet : A ∩ C = {z,t} := by
      ext j
      constructor
      · intro hj
        by_cases inCore : j ∈ B ∩ D
        · rw [core] at inCore
          exact mem_insert.mpr (Or.inl (mem_singleton.mp inCore))
        · have only := mem_sdiff.mpr ⟨hj,inCore⟩
          rw [extra] at only
          exact mem_insert_of_mem only
      · intro hj
        rcases mem_insert.mp hj with rfl | eq
        · exact intersections.subset (by rw [core]; simp)
        · rw [mem_singleton.mp eq]
          exact (mem_sdiff.mp tExtra).1
    have sizeMeet : (A ∩ C).card = 2 := by rw [meet,card_pair zt]
    have sizeA := card_sdiff_add_card_inter A C
    have sizeC : (C \ A).card + (A ∩ C).card = C.card := by
      simpa only [inter_comm C A] using card_sdiff_add_card_inter C A
    have qMinimum : ∀ S T, minimalWinner w q S → minimalWinner w q T →
        k + r ≤ carrierCost r S T := by
      have value : carrierCost r B D = k + r := by simp [carrierCost,cover,core]
      rw [costBD] at value
      simpa only [← value] using minimum
    exact common_axis_boundary_obstruction rows complete bound width (by omega) qMinimum core cover
      zt meet (by omega) minA minB minC minD bPar dPar
  · have notFull : ¬ univ ⊆ B ∪ D := fun all => cover (subset_antisymm (subset_univ _) all)
    obtain ⟨x,missing⟩ : ∃ x, x ∉ B ∪ D := by
      by_contra! all
      exact notFull (fun j _ => all j)
    have missAll : x ∉ (A ∪ C) ∪ (B ∪ D) := fun hx =>
      missing ((mem_union.mp hx).elim (fun hx => unions hx) id)
    exact unused_axis_rules_out_opposite_optima w q target rows complete bound minimum
      (by omega) rge odd missAll ⟨minA,minB,minC,minD,costAC,costBD,acParity,bdParity,opposite⟩

/-- The real grouped score gives the floored tick through radius plus six axes. -/
theorem extended_threshold_equal_floored_tick {k m r : ℕ}
    (w : Fin k → ℕ) (q D : ℕ)
    {M : Finset (Finset (Fin k))} (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (threshold : ∀ S, S ∈ M ↔ minimalWinner w q S)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2)
    (rge : 3 ≤ r) (odd : r % 2 = 1) (rlarge : k ≤ r + 6) :
    ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
      rectangleTick D r M rows = some (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat) := by
  apply threshold_equal_floored_tick_of_pair_exclusion w q D rows onto threshold bound odd
  intro target minimum opt
  let R i := (rows i).val
  have complete (S : Finset (Fin k)) : minimalWinner w q S ↔ ∃ i, R i = S := by
    rw [← threshold]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := onto ⟨S, h⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (rows i).property
  have order := axis_changes_of_group_changes rows bound
  by_cases previous : k ≤ r + 5
  · exact boundary_threshold_excludes_opposite_pairs w q target R complete order minimum previous rge odd opt
  have width : k = r + 6 := by omega
  have lower := lower_bound_for_opposite_parity_minimal_winner_pairs
    (lower := r + 7) w q target R complete order minimum opt rge odd
    (fun _ _ _ _ witness distinct unions intersections =>
      (next_width_nested_obstruction R complete order width rge odd minimum witness
        distinct unions intersections).elim)
  omega

end D5.S3.Combinatorics.Polycubes.ThresholdExtendedTick
