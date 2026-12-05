/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites.twoSites_minimum; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites.twoSites_minimum
   digest: The sparsest two-site ornament through order seven uses nine internal arcs. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

/-! The two-site case through order seven of the sparsest ornament question
in arXiv:2606.16001v3, Section 5. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites

open Finset
open scoped BigOperators
open AceskaLortRippergerSparsest14 DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment weightedJoin)

private def signedLists (length : ℕ) : List (List ℤ) :=
  match length with
  | 0 => [[]]
  | k + 1 => (signedLists k).flatMap fun tail => [0 :: tail, 1 :: tail, -1 :: tail]

private theorem map_mem_signedLists {α : Type} (f : α → ℤ) (xs : List α)
    (hf : ∀ x ∈ xs, f x = 0 ∨ f x = 1 ∨ f x = -1) :
    xs.map f ∈ signedLists xs.length := by
  induction xs with
  | nil => simp [signedLists]
  | cons x xs ih =>
    have htail := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    obtain h | h | h := hf x (by simp)
    all_goals
      apply List.mem_flatMap.mpr
      exact ⟨_, htail, by simp [h]⟩

private def dot (labels signs : List ℤ) : ℤ :=
  (labels.zipWith (· * ·) signs).sum

private def signPatterns (labels : List ℤ) : List (List ℤ) :=
  (signedLists labels.length).filter fun signs =>
    signs.contains 1 && dot labels signs == 0

private def compatiblePatterns (labels : List ℤ) : List (List ℤ × List ℤ) :=
  let patterns := signPatterns labels
  patterns.flatMap fun left =>
    (patterns.filter fun right => (left.zipWith (· * ·) right).all (· == 0)).map
      fun right => (left, right)

private def weightAssignments (labels : List ℤ) (a b : ℤ) : List (List ℤ) :=
  (compatiblePatterns labels).map fun pair =>
    pair.1.zipWith (fun s t => a * s + b * t) pair.2

private def rowCost (signs : List ℤ) : ℕ :=
  (signs.filter (· != 0)).length

/-- A row fixes the arcs to the first remaining vertex and subtracts their
contributions from the remaining target weights. -/
private def canOrient : List ℤ → List ℤ → ℕ → Bool
  | [], weights, _ => weights.isEmpty
  | _ :: _, [], _ => false
  | label :: labels, weight :: weights, budget =>
      (signedLists labels.length).any fun row =>
        rowCost row ≤ budget && dot labels row == weight &&
          canOrient labels (weights.zipWith (fun w s => w + label * s) row)
            (budget - rowCost row)

private def highLabels (n : ℕ) : List ℤ :=
  (List.range 7).map fun i => (n : ℤ) + i + 1

private theorem highLabels_eq {W : Type} (n : ℕ) (e : W ≃ Fin 7) :
    ((List.finRange 7).map e.symm).map (fun x => (label n e x : ℤ)) = highLabels n := by
  rw [List.map_map]
  have range : List.finRange 7 = [0,1,2,3,4,5,6] := by decide
  rw [range]
  simp [highLabels, label, Nat.cast_add, List.range_succ, add_assoc]

private def excludesEight (n a b : ℕ) : Bool :=
  (weightAssignments (highLabels n) a b).all fun weights =>
    !(canOrient (highLabels n) weights 8)

open DDMOGThreeNodeOrnaments.WeightedSum
  (AdmissibleWeights attachmentNodes joinLabels joined_consecutive
    ornament_weight_zero weightedJoin_asymm ite_classical)

private theorem baseWeight {V W : Type} [Fintype V] [Fintype W]
    (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) (v : V) :
    weight (weightedJoin G g H h) (joinLabels g h) (.inl v) =
      weight G g v + ((∑ x, if weight H h x = g v then h x else 0) -
        ∑ x, if weight H h x = -g v then h x else 0) := by
  classical
  rw [weight.eq_def (weightedJoin G g H h)]
  simp only [Fintype.sum_sum_type, Set.mem_ofPred_eq, weightedJoin, joinLabels,
    Sum.elim_inl, Sum.elim_inr, weight.eq_def G g v]
  calc
    _ = ((∑ x : V, if G.Adj x v then g x else 0) +
          (∑ x : W, if weight H h x = g v then h x else 0)) -
        ((∑ x : V, if G.Adj v x then g x else 0) +
          (∑ x : W, if weight H h x = -g v then h x else 0)) := by
      congr 2 <;> apply sum_congr rfl <;> intro x _ <;> exact ite_cond_congr rfl
    _ = _ := by
      simp only [ite_classical]
      omega

private theorem offsets {W : Type} [Fintype W] {n k : ℕ} {h : W → ℤ}
    (hcard : Fintype.card W = k)
    (hh : Set.BijOn h Set.univ (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + k))) :
    ∃ e : W ≃ Fin k, ∀ x, h x = (label n e x : ℤ) := by
  have b (x : W) := hh.mapsTo (Set.mem_univ x)
  simp only [Set.mem_Icc] at b
  let f (x : W) : Fin k := ⟨(h x - n - 1).toNat, by have := b x; omega⟩
  have hf (x : W) : (f x).val + (n : ℤ) + 1 = h x := by
    have := b x
    change ((h x - n - 1).toNat : ℤ) + n + 1 = h x
    omega
  have hinj : Function.Injective f := by
    intro x y e
    exact hh.injOn (Set.mem_univ x) (Set.mem_univ y)
      ((hf x).symm.trans ((congrArg (fun i : Fin k => (i.val : ℤ) + n + 1) e).trans (hf y)))
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simpa using hcard⟩ |>.2
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun x => ?_⟩
  change h x = ((n + (f x).val + 1 : ℕ) : ℤ)
  push_cast
  have := hf x
  omega

private theorem card_active {V W : Type} [Fintype V] [Fintype W]
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsConsecutiveLabeling g) (hadm : AdmissibleWeights g H h) :
    ((magnitudes (weight H h)).erase 0).card = (attachmentNodes G g H h).card := by
  classical
  have vpos (v : V) : 1 ≤ g v := (hg.mapsTo (Set.mem_univ v)).1
  let f (v : V) := (g v).toNat
  have hf (v : V) : (f v : ℤ) = g v := Int.toNat_of_nonneg (by have := vpos v; omega)
  have fi : Function.Injective f := by
    intro x y e
    exact hg.injOn (Set.mem_univ x) (Set.mem_univ y) ((hf x).symm.trans (by rw [e, hf]))
  have he : (attachmentNodes G g H h).image f = (magnitudes (weight H h)).erase 0 := by
    ext a
    simp only [mem_image, mem_erase, magnitudes, mem_univ, true_and]
    have active (v : V) : v ∈ attachmentNodes G g H h ↔
        ∃ x, weight H h x = -g v ∨ weight H h x = g v := by
      unfold attachmentNodes
      rw [Finset.mem_filter]
      simp only [mem_univ, true_and, weightedJoin]
    simp only [active]
    constructor
    · rintro ⟨v, ⟨x, hx⟩, rfl⟩
      have hpos := vpos v
      refine ⟨by have := hf v; omega, x, ?_⟩
      rw [Int.natAbs_eq_iff, hf]
      exact hx.symm
    · rintro ⟨hne, x, hx⟩
      rcases hadm x with hz | ⟨v, hv⟩
      · simp [hz] at hx
        exact (hne hx.symm).elim
      · have habs : (|weight H h x| : ℤ) = a := by
          rw [← Int.natCast_natAbs, hx]
        have e : f v = a := by have := hf v; omega
        refine ⟨v, ⟨x, ?_⟩, e⟩
        exact ((abs_eq (show 0 ≤ g v by have := vpos v; omega)).mp hv).symm
  rw [← he, card_image_of_injective _ fi]

private theorem balances {V W : Type} [Fintype V] [Fintype W] {k : ℕ}
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 2 G g H h)
    (e : W ≃ Fin k) (he : ∀ x, h x = (label (Fintype.card V) e x : ℤ)) :
    Balanced (Fintype.card V) e (weight H h) ∧
    ((magnitudes (weight H h)).erase 0).card = 2 ∧
    ∀ x, (weight H h x).natAbs ≤ Fintype.card V := by
  classical
  obtain ⟨_, hfit, _, hj, hc⟩ := ha
  have fit (x : W) : (weight H h x).natAbs ≤ Fintype.card V := by
    rcases hfit x with hz | ⟨v, hv⟩
    · simp [hz]
    · have hle := (hg.1.mapsTo (Set.mem_univ v)).2
      rw [← hv, ← Int.natCast_natAbs] at hle
      exact_mod_cast hle
  refine ⟨?_, (card_active hg.1 hfit).trans hc, fit⟩
  intro a ha
  by_cases hz : a = 0
  · subst a
    simp [positive, negative]
  obtain ⟨x, _, hxa⟩ := mem_image.mp ha
  have ah : a ≤ Fintype.card V := hxa ▸ fit x
  obtain ⟨v, _, hv⟩ := hg.1.surjOn
    (show (a : ℤ) ∈ Set.Icc 1 (Fintype.card V : ℤ) from ⟨by omega, by exact_mod_cast ah⟩)
  have hw := baseWeight G g H h v
  rw [DDMOGSparsest24.weight_eq_zero hg v, DDMOGSparsest24.weight_eq_zero hj (.inl v), hv] at hw
  have heq : (∑ x, if weight H h x = (a : ℤ) then h x else 0) =
      ∑ x, if weight H h x = -(a : ℤ) then h x else 0 := by omega
  simp_rw [he] at heq
  exact_mod_cast (show ((∑ x ∈ positive (weight H h) a, label (Fintype.card V) e x : ℕ) : ℤ) =
      ((∑ x ∈ negative (weight H h) a, label (Fintype.card V) e x : ℕ) : ℤ) by
    simpa [positive, negative, sum_filter] using heq)

private theorem order_bounds {W : Type} [Fintype W] {n k : ℕ}
    (e : W ≃ Fin k) (w : W → ℤ) (bal : Balanced n e w)
    (two : ((magnitudes w).erase 0).card = 2) (hm : k ≤ 7) :
    k = 7 ∧ n ≤ 4 := by
  classical
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp two
  have present (c : ℕ) (hc : c = a ∨ c = b) : c ∈ (magnitudes w).erase 0 := by simp [he, hc]
  have ha := mem_erase.mp (present a (Or.inl rfl))
  have hb := mem_erase.mp (present b (Or.inr rfl))
  have ga := group_card_ge_three e w bal ha.2 (by omega)
  have gb := group_card_ge_three e w bal hb.2 (by omega)
  have hd : Disjoint (group w a) (group w b) := by
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab ((mem_filter.mp hxa).2.symm.trans (mem_filter.mp hxb).2)
  have unionCard := card_union_of_disjoint hd
  have hu := card_le_card (subset_univ (group w a ∪ group w b))
  rw [card_univ, Fintype.card_congr e, Fintype.card_fin] at hu
  have hnot : k ≠ 6 := by
    intro hk
    subst k
    have hall : group w a ∪ group w b = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ, Fintype.card_congr e, Fintype.card_fin]; omega)
    have hs := sum_union (f := label n e) hd
    rw [hall, sum_label, show (∑ i : Fin 6, (i.val + 1)) = 21 by decide,
      sum_label_group e w bal ha.2 (by omega),
      sum_label_group e w bal hb.2 (by omega)] at hs
    omega
  have tripleSize : (group w a).card = 3 ∨ (group w b).card = 3 := by omega
  have hbound (c : ℕ) (hc : c ∈ magnitudes w) (hc0 : c ≠ 0)
      (hsize : (group w c).card = 3) : n ≤ 4 := by
    obtain ⟨x, y, z, _, _, _, hxy, hsum, _⟩ := triple e w bal hc (by omega) hsize
    have hexy : (e x).val ≠ (e y).val := fun h => hxy (e.injective (Fin.ext h))
    have hz := (e z).isLt
    unfold label at hsum
    omega
  refine ⟨by omega, ?_⟩
  exact tripleSize.elim (hbound a ha.2 ha.1) (hbound b hb.2 hb.1)

private theorem zip_map {α β γ δ : Type} (f : α → β) (g : α → γ) (op : β → γ → δ)
    (xs : List α) : (xs.map f).zipWith op (xs.map g) = xs.map (fun x => op (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private def onSite (w a : ℤ) : ℤ :=
  if w = a then 1 else if w = -a then -1 else 0

private theorem assignment_mem {W : Type} [Fintype W] {n a b : ℕ}
    (e : W ≃ Fin 7) (w : W → ℤ) (bal : Balanced n e w)
    (ha : a ∈ magnitudes w) (hb : b ∈ magnitudes w) (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a ≠ b) (cover : ∀ x, (w x).natAbs = 0 ∨ (w x).natAbs = a ∨ (w x).natAbs = b) :
    (List.finRange 7).map (w ∘ e.symm) ∈ weightAssignments (highLabels n) a b := by
  classical
  let xs := (List.finRange 7).map e.symm
  have hlabels := highLabels_eq n e
  change xs.map (fun x => (label n e x : ℤ)) = highLabels n at hlabels
  have hnodup : xs.Nodup := (List.nodup_finRange _).map (Equiv.injective _)
  have hall : xs.toFinset = univ := by
    ext x
    simp only [List.mem_toFinset, mem_univ, iff_true, xs, List.mem_map, List.mem_finRange, true_and]
    exact e.symm.surjective x
  let signs (c : ℤ) := xs.map (fun x => onSite (w x) c)
  have valid (c : ℕ) (hc : c ∈ magnitudes w) (hc0 : 0 < c) :
      signs c ∈ signPatterns (highLabels n) := by
    have ⟨p, _⟩ := sign_cards_pos e w bal hc
    obtain ⟨x, hx⟩ := card_pos.mp p
    have hxw := (mem_filter.mp hx).2
    have hxs : x ∈ xs := by simp [← List.mem_toFinset, hall]
    rw [← hlabels, signPatterns, List.mem_filter, Bool.and_eq_true]
    refine ⟨?_, ?_, beq_iff_eq.mpr ?_⟩
    · simp only [List.length_map]
      apply map_mem_signedLists
      intro x _
      unfold onSite
      split <;> [exact Or.inr (Or.inl rfl); skip]
      split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · apply List.contains_iff_mem.mpr
      exact List.mem_map.mpr ⟨x, hxs, by simp [onSite, hxw]⟩
    · unfold dot signs
      rw [zip_map, ← List.sum_toFinset _ hnodup, hall]
      have elt (v : W) : (label n e v : ℤ) * onSite (w v) c =
          (if w v = (c : ℤ) then (label n e v : ℤ) else 0) -
          (if w v = -(c : ℤ) then (label n e v : ℤ) else 0) := by
        have notBoth : (c : ℤ) ≠ -(c : ℤ) := by omega
        by_cases hp : w v = (c : ℤ)
        · simp [onSite, hp, notBoth]
        · by_cases hn : w v = -(c : ℤ) <;> simp [onSite, hp, hn, Nat.ne_of_gt hc0]
      simp_rw [elt]
      rw [sum_sub_distrib]
      have heq := bal c hc
      apply sub_eq_zero.mpr
      simpa [positive, negative, sum_filter] using congrArg (fun z : ℕ => (z : ℤ)) heq
  have separate (x : W) : onSite (w x) a * onSite (w x) b = 0 := by
    unfold onSite
    repeat' first | split | simp only [zero_mul, mul_zero]
    all_goals omega
  have represent (x : W) : (a : ℤ) * onSite (w x) a + b * onSite (w x) b = w x := by
    have cases : w x = 0 ∨ w x = a ∨ w x = -a ∨ w x = b ∨ w x = -b := by
      rcases cover x with h | h | h
      · exact Or.inl (Int.natAbs_eq_zero.mp h)
      · rcases Int.natAbs_eq_iff.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Int.natAbs_eq_iff.mp h)))
    unfold onSite
    rcases cases with h | h | h | h | h
    all_goals (repeat' split) <;> simp_all
  apply List.mem_map.mpr
  refine ⟨(signs a, signs b), ?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨signs a, valid a ha ha0, List.mem_map.mpr ⟨signs b, ?_, rfl⟩⟩
    refine List.mem_filter.mpr ⟨valid b hb hb0, ?_⟩
    unfold signs
    rw [zip_map]
    simp [separate]
  · unfold signs
    rw [zip_map]
    simp only [represent, xs, List.map_map]

private def listWeight {W : Type} (h : W → ℤ) (M : W → W → ℤ) (xs : List W) (v : W) : ℤ :=
  (xs.map (fun u => h u * M v u)).sum

private def listArcCount {W : Type} (M : W → W → ℤ) : List W → ℕ
  | [] => 0
  | v :: xs => rowCost (xs.map (M v)) + listArcCount M xs

private theorem canOrient_complete {W : Type} (h : W → ℤ) (M : W → W → ℤ)
    (hdiag : ∀ v, M v v = 0) (hop : ∀ v u, M v u = -M u v)
    (hs : ∀ v u, M v u = 0 ∨ M v u = 1 ∨ M v u = -1)
    (xs : List W) (budget : ℕ) (hbudget : listArcCount M xs ≤ budget) :
    canOrient (xs.map h) (xs.map (listWeight h M xs)) budget = true := by
  induction xs generalizing budget with
  | nil => rfl
  | cons v xs ih =>
    have row_mem := map_mem_signedLists (M v) xs (fun u _ => hs v u)
    simp only [List.map_cons, canOrient, List.length_map, List.any_eq_true]
    refine ⟨xs.map (M v), row_mem, ?_⟩
    have hrow : rowCost (xs.map (M v)) ≤ budget := by
      simp only [listArcCount] at hbudget
      omega
    have hw : dot (xs.map h) (xs.map (M v)) = listWeight h M (v :: xs) v := by
      rw [dot, zip_map]
      simp [listWeight, hdiag]
    have tail : (xs.map (listWeight h M (v :: xs))).zipWith
        (fun w s => w + h v * s) (xs.map (M v)) = xs.map (listWeight h M xs) := by
      rw [zip_map]
      apply List.map_congr_left
      intro u _
      simp only [listWeight, List.map_cons, List.sum_cons]
      rw [hop u v]
      simp [mul_neg]
    have hb : listArcCount M xs ≤ budget - rowCost (xs.map (M v)) := by
      simp only [listArcCount] at hbudget
      omega
    simp [hrow, hw, tail, ih _ hb]

private def arcIndicator (s : ℤ) : ℕ := if s = 0 then 0 else 1

private theorem rowCost_map {W : Type} (f : W → ℤ) (xs : List W) :
    rowCost (xs.map f) = (xs.map (fun v => arcIndicator (f v))).sum := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [rowCost] at ih ⊢
    by_cases hv : f v = 0 <;> simp [hv, ih, Nat.add_comm, arcIndicator]

private theorem twice_listArcCount {W : Type} (M : W → W → ℤ)
    (diag : ∀ v, M v v = 0) (opp : ∀ v u, M v u = -M u v) (xs : List W) :
    2 * listArcCount M xs =
      (xs.map fun v => (xs.map fun u => arcIndicator (M v u)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    have symmetry (u : W) : arcIndicator (M u v) = arcIndicator (M v u) := by
      rw [opp u v]
      simp [arcIndicator]
    simp only [listArcCount, List.map_cons, List.sum_cons, rowCost_map, diag,
      show arcIndicator 0 = 0 from rfl, zero_add, List.sum_map_add, symmetry]
    omega

open Classical in
private noncomputable def arcSign {W : Type} (H : Digraph W) (v u : W) : ℤ :=
  if H.Adj u v then 1 else if H.Adj v u then -1 else 0

private theorem arcSign_opposite {W : Type} {H : Digraph W} (hH : Std.Asymm H.Adj)
    (v u : W) : arcSign H v u = -arcSign H u v := by
  classical
  by_cases huv : H.Adj u v
  · simp [arcSign, huv, asymm_def.mp hH huv]
  · by_cases hvu : H.Adj v u <;> simp [arcSign, huv, hvu]

open Classical in
private theorem arcSign_weight {W : Type} [Fintype W] {H : Digraph W} (hH : Std.Asymm H.Adj)
    (h : W → ℤ) (xs : List W) (hnodup : xs.Nodup) (hall : xs.toFinset = univ) (v : W) :
    listWeight h (arcSign H) xs v = weight H h v := by
  classical
  rw [listWeight, ← List.sum_toFinset _ hnodup, hall, weight, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases huv : H.Adj u v
  · simp [arcSign, huv, asymm_def.mp hH huv]
  · by_cases hvu : H.Adj v u <;> simp [arcSign, huv, hvu]

open Classical in
private theorem arcSign_count {W : Type} [Fintype W] {H : Digraph W} (hH : Std.Asymm H.Adj)
    (xs : List W) (hnodup : xs.Nodup) (hall : xs.toFinset = univ) :
    listArcCount (arcSign H) xs = edgeCount H := by
  classical
  have hdiag (v : W) : arcSign H v v = 0 := by
    have hv : ¬ H.Adj v v := fun h => asymm_def.mp hH h h
    simp [arcSign, hv]
  have twice := twice_listArcCount (arcSign H) hdiag (arcSign_opposite hH) xs
  have deg (v : W) : (xs.map fun u => arcIndicator (arcSign H v u)).sum =
      H.toSimpleGraphInclusive.degree v := by
    rw [← List.sum_toFinset _ hnodup, hall, SimpleGraph.degree, card_eq_sum_ones]
    have hfilter : H.toSimpleGraphInclusive.neighborFinset v =
        univ.filter (fun u => arcSign H v u ≠ 0) := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and,
        DDMOGSparsest24.underlying_adj_iff hH]
      by_cases huv : H.Adj u v <;> by_cases hvu : H.Adj v u <;>
        simp [arcSign, huv, hvu]
    rw [hfilter, sum_filter]
    apply sum_congr rfl
    intro u _
    unfold arcIndicator
    split <;> simp_all
  simp_rw [deg] at twice
  rw [← List.sum_toFinset _ hnodup, hall, SimpleGraph.sum_degrees_eq_twice_card_edges,
    ← DDMOGSparsest24.edgeCount_eq_card_edgeFinset H hH] at twice
  omega

private def witnessArcs : Finset (Fin 7 × Fin 7) :=
  {(0,6), (1,6), (2,3), (2,5), (3,4), (4,2), (5,0), (5,1), (6,2)}

private def witness : Digraph (Fin 7) := ⟨fun v u => (v, u) ∈ witnessArcs⟩

private def witnessLabel (v : Fin 7) : ℤ := v.val + 3

private def witnessWeights : Fin 7 → ℤ := ![-1, -1, 2, -2, 1, -2, 2]

private instance : DecidableRel witness.Adj :=
  inferInstanceAs (DecidableRel (fun v u : Fin 7 => (v, u) ∈ witnessArcs))

private theorem witness_oriented : Std.Asymm witness.Adj := asymm_def.mpr (by decide +kernel)

private theorem witness_weight (v : Fin 7) : weight witness witnessLabel v = witnessWeights v := by
  fin_cases v <;>
    norm_num [weight, witness, witnessArcs, witnessLabel, witnessWeights, Fin.sum_univ_succ]

private theorem witness_count : edgeCount witness = 9 := by
  classical
  unfold edgeCount
  rw [Fintype.card_subtype]
  decide +kernel

private theorem witness_attaches :
    let G : Digraph (Fin 2) := ⊥
    let g : Fin 2 → ℤ := fun v => v.val + 1
    UnshiftedAttachment 2 G g witness witnessLabel := by
  classical
  dsimp only
  let G : Digraph (Fin 2) := ⊥
  let g : Fin 2 → ℤ := fun v => v.val + 1
  change UnshiftedAttachment 2 G g witness witnessLabel
  have hg : IsDDMLabeling G g := edgeless_ddm 2
  have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
  have hh : Set.BijOn witnessLabel Set.univ
      (Set.Icc ((Fintype.card (Fin 2) : ℤ) + 1)
        ((Fintype.card (Fin 2) : ℤ) + Fintype.card (Fin 7))) := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      have := x.isLt
      simp only [Set.mem_Icc, witnessLabel]
      omega
    · intro x _ y _ he
      apply Fin.ext
      simp only [witnessLabel] at he
      omega
    · intro y hy
      simp only [Set.mem_Icc] at hy
      refine ⟨⟨(y - 3).toNat, by omega⟩, Set.mem_univ _, ?_⟩
      simp only [witnessLabel]
      omega
  have hadm : AdmissibleWeights g witness witnessLabel := by
    intro v
    rw [witness_weight]
    exact (show ∀ x : Fin 7, witnessWeights x = 0 ∨ ∃ y : Fin 2,
        |witnessWeights x| = g y from by decide +kernel) v
  refine ⟨hh, hadm, weightedJoin_asymm hG witness_oriented hg.1,
    ⟨joined_consecutive hg.1 hh, 0, ?_⟩, ?_⟩
  · intro v
    cases v with
    | inr v => exact ornament_weight_zero hg.1 hadm v
    | inl v =>
      rw [baseWeight, DDMOGSparsest24.weight_eq_zero hg v]
      simp only [witness_weight, zero_add, Nat.cast_zero]
      have check : ∀ v : Fin 2,
          (∑ x, if witnessWeights x = g v then witnessLabel x else 0) -
          (∑ x, if witnessWeights x = -g v then witnessLabel x else 0) = 0 := by decide +kernel
      exact check v
  · have nodes : attachmentNodes G g witness witnessLabel = univ := by
      ext v
      simp only [attachmentNodes, mem_filter, mem_univ, true_and, iff_true, weightedJoin,
        witness_weight]
      exact (show ∀ v : Fin 2, ∃ x : Fin 7, witnessWeights x = -g v ∨
        witnessWeights x = g v from by decide +kernel) v
    simp [nodes]

private theorem realizes_assignment {W : Type} [Fintype W]
    {H : Digraph W} {h : W → ℤ} (hH : Std.Asymm H.Adj)
    {n : ℕ} (e : W ≃ Fin 7) (hh : ∀ x, h x = (label n e x : ℤ))
    (hb : edgeCount H ≤ 8) :
    canOrient (highLabels n) ((List.finRange 7).map (weight H h ∘ e.symm)) 8 = true := by
  classical
  let xs := (List.finRange 7).map e.symm
  have hnodup : xs.Nodup := (List.nodup_finRange _).map (Equiv.injective _)
  have hall : xs.toFinset = univ := by
    ext x
    simp only [List.mem_toFinset, mem_univ, iff_true, xs, List.mem_map, List.mem_finRange, true_and]
    exact e.symm.surjective x
  have diag (v : W) : arcSign H v v = 0 := by
    have hv : ¬ H.Adj v v := fun h => asymm_def.mp hH h h
    simp [arcSign, hv]
  have signs (v u : W) : arcSign H v u = 0 ∨ arcSign H v u = 1 ∨ arcSign H v u = -1 := by
    unfold arcSign
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  have bound : listArcCount (arcSign H) xs ≤ 8 := by
    rwa [arcSign_count hH xs hnodup hall]
  have check := canOrient_complete h (arcSign H) diag (arcSign_opposite hH) signs xs 8 bound
  have hlabels : xs.map h = highLabels n := by
    rw [show h = fun x => (label n e x : ℤ) from funext hh]
    exact highLabels_eq n e
  have hweights : listWeight h (arcSign H) xs = weight H h :=
    funext (arcSign_weight hH h xs hnodup hall)
  rw [hlabels, hweights] at check
  simpa only [xs, List.map_map] using check

/-- The compatible ordered pairs of signed classes for each possible base order. -/
private def order2Patterns : List (List ℤ × List ℤ) := [
  ([-1, -1, 0, 0, 1, 0, 0], [0, 0, 1, -1, 0, -1, 1]),
  ([-1, -1, 0, 0, 1, 0, 0], [0, 0, -1, 1, 0, 1, -1]),
  ([1, 1, 0, 0, -1, 0, 0], [0, 0, 1, -1, 0, -1, 1]),
  ([1, 1, 0, 0, -1, 0, 0], [0, 0, -1, 1, 0, 1, -1]),
  ([-1, 0, -1, 0, 0, 1, 0], [0, 1, 0, -1, -1, 0, 1]),
  ([-1, 0, -1, 0, 0, 1, 0], [0, -1, 0, 1, 1, 0, -1]),
  ([0, 1, -1, 0, -1, 1, 0], [-1, 0, 0, -1, 0, 0, 1]),
  ([0, 1, -1, 0, -1, 1, 0], [1, 0, 0, 1, 0, 0, -1]),
  ([1, 0, 1, 0, 0, -1, 0], [0, 1, 0, -1, -1, 0, 1]),
  ([1, 0, 1, 0, 0, -1, 0], [0, -1, 0, 1, 1, 0, -1]),
  ([0, -1, 1, 0, 1, -1, 0], [-1, 0, 0, -1, 0, 0, 1]),
  ([0, -1, 1, 0, 1, -1, 0], [1, 0, 0, 1, 0, 0, -1]),
  ([-1, 0, 0, -1, 0, 0, 1], [0, 1, -1, 0, -1, 1, 0]),
  ([-1, 0, 0, -1, 0, 0, 1], [0, -1, 1, 0, 1, -1, 0]),
  ([0, 1, 0, -1, -1, 0, 1], [-1, 0, -1, 0, 0, 1, 0]),
  ([0, 1, 0, -1, -1, 0, 1], [1, 0, 1, 0, 0, -1, 0]),
  ([0, 0, 1, -1, 0, -1, 1], [-1, -1, 0, 0, 1, 0, 0]),
  ([0, 0, 1, -1, 0, -1, 1], [1, 1, 0, 0, -1, 0, 0]),
  ([1, 0, 0, 1, 0, 0, -1], [0, 1, -1, 0, -1, 1, 0]),
  ([1, 0, 0, 1, 0, 0, -1], [0, -1, 1, 0, 1, -1, 0]),
  ([0, -1, 0, 1, 1, 0, -1], [-1, 0, -1, 0, 0, 1, 0]),
  ([0, -1, 0, 1, 1, 0, -1], [1, 0, 1, 0, 0, -1, 0]),
  ([0, 0, -1, 1, 0, 1, -1], [-1, -1, 0, 0, 1, 0, 0]),
  ([0, 0, -1, 1, 0, 1, -1], [1, 1, 0, 0, -1, 0, 0])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- The kernel filters all signed classes on seven labels.
private theorem order2_patterns : compatiblePatterns (highLabels 2) = order2Patterns := by
  decide +kernel

private def order3Patterns : List (List ℤ × List ℤ) := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- The kernel filters all signed classes on seven labels.
private theorem order3_patterns : compatiblePatterns (highLabels 3) = order3Patterns := by
  decide +kernel

private def order4Patterns : List (List ℤ × List ℤ) := [
  ([0, 0, 1, -1, -1, 1, 0], [-1, -1, 0, 0, 0, 0, 1]),
  ([0, 0, 1, -1, -1, 1, 0], [1, 1, 0, 0, 0, 0, -1]),
  ([0, 0, -1, 1, 1, -1, 0], [-1, -1, 0, 0, 0, 0, 1]),
  ([0, 0, -1, 1, 1, -1, 0], [1, 1, 0, 0, 0, 0, -1]),
  ([-1, -1, 0, 0, 0, 0, 1], [0, 0, 1, -1, -1, 1, 0]),
  ([-1, -1, 0, 0, 0, 0, 1], [0, 0, -1, 1, 1, -1, 0]),
  ([1, 1, 0, 0, 0, 0, -1], [0, 0, 1, -1, -1, 1, 0]),
  ([1, 1, 0, 0, 0, 0, -1], [0, 0, -1, 1, 1, -1, 0])
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
-- The kernel filters all signed classes on seven labels.
private theorem order4_patterns : compatiblePatterns (highLabels 4) = order4Patterns := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- Each balanced assignment has a separate finite orientation search.
private theorem two_excludes : excludesEight 2 1 2 = true := by
  unfold excludesEight weightAssignments
  rw [order2_patterns]
  simp only [order2Patterns, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem three_excludes (a b : ℕ) : excludesEight 3 a b = true := by
  simp [excludesEight, weightAssignments, order3_patterns, order3Patterns]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
-- The searches cover every pair of active labels at base order four.
private theorem four_excludes (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ 4) :
    excludesEight 4 a b = true := by
  unfold excludesEight weightAssignments
  rw [order4_patterns]
  have haUpper : a ≤ 3 := by omega
  have hbLower : 2 ≤ b := by omega
  interval_cases a <;> interval_cases b <;> try omega
  all_goals simp only [order4Patterns, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_eq_true]
  all_goals (repeat' apply And.intro)
  all_goals decide +kernel

private theorem finite_certificate (n a b : ℕ) (hn : n ≤ 4) (ha : 0 < a)
    (hab : a < b) (hb : b ≤ n) : excludesEight n a b = true := by
  have hlow : 2 ≤ n := by omega
  interval_cases n
  · have : a = 1 ∧ b = 2 := by omega
    obtain ⟨rfl, rfl⟩ := this
    exact two_excludes
  · exact three_excludes a b
  · exact four_excludes a b ha hab hb

private theorem lower_bound
    (finite : ∀ n a b : ℕ, n ≤ 4 → 0 < a → a < b → b ≤ n → excludesEight n a b = true)
    {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
    (H : Digraph W) (h : W → ℤ) (hg : IsDDMLabeling G g)
    (hk : Fintype.card W ≤ 7) (ha : UnshiftedAttachment 2 G g H h) :
    Fintype.card W = 7 ∧ 9 ≤ edgeCount H := by
  classical
  obtain ⟨e, he⟩ := offsets rfl ha.1
  obtain ⟨bal, two, fit⟩ := balances hg ha e he
  obtain ⟨hseven, hn⟩ := order_bounds e (weight H h) bal two hk
  refine ⟨hseven, ?_⟩
  generalize hw : Fintype.card W = k at e he bal
  rw [hw] at hseven
  subst k
  by_contra! hcount
  let w := weight H h
  obtain ⟨a, b, hab, hset⟩ := card_eq_two.mp two
  have ordered : ∃ a b : ℕ, a < b ∧ (magnitudes w).erase 0 = {a, b} := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, hset⟩
    · exact ⟨b, a, h, hset.trans (pair_comm a b)⟩
  obtain ⟨a, b, hab, hset⟩ := ordered
  have ha' := mem_erase.mp (show a ∈ (magnitudes w).erase 0 by simp [hset])
  have hb' := mem_erase.mp (show b ∈ (magnitudes w).erase 0 by simp [hset])
  have hfit : b ≤ Fintype.card V := by
    obtain ⟨v, _, hv⟩ := mem_image.mp hb'.2
    exact hv ▸ fit v
  have cover (v : W) : (w v).natAbs = 0 ∨ (w v).natAbs = a ∨ (w v).natAbs = b := by
    by_cases hz : (w v).natAbs = 0
    · exact Or.inl hz
    · have hm : (w v).natAbs ∈ (magnitudes w).erase 0 :=
        mem_erase.mpr ⟨hz, mem_image.mpr ⟨v, mem_univ _, rfl⟩⟩
      exact Or.inr (by simpa [hset] using hm)
  have horiented : Std.Asymm H.Adj := by
    apply asymm_def.mpr
    intro v u hvu huv
    exact asymm_def.mp ha.2.2.1
      (show (weightedJoin G g H h).Adj (.inr v) (.inr u) from hvu)
      (show (weightedJoin G g H h).Adj (.inr u) (.inr v) from huv)
  have hp := assignment_mem e w bal ha'.2 hb'.2 (by omega) (by omega) hab.ne cover
  have hc := realizes_assignment horiented e he (show edgeCount H ≤ 8 by omega)
  have hx := List.all_eq_true.mp (finite _ _ _ hn (by omega) hab hfit) _ hp
  simp [w, hc] at hx

/-- For finite oriented DDM bases with their specified labelings, an unshifted
two-site weighted ornament through order seven has order seven and at least nine
internal arcs. The edgeless base of order two attains both bounds. -/
theorem twoSites_minimum :
    (∀ {V W : Type} [Fintype V] [Fintype W] (G : Digraph V) (g : V → ℤ)
      (H : Digraph W) (h : W → ℤ),
      Std.Asymm G.Adj → IsDDMLabeling G g → Fintype.card W ≤ 7 →
      UnshiftedAttachment 2 G g H h → Fintype.card W = 7 ∧ 9 ≤ edgeCount H) ∧
    (∃ (G : Digraph (Fin 2)) (g : Fin 2 → ℤ) (H : Digraph (Fin 7)) (h : Fin 7 → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
      UnshiftedAttachment 2 G g H h ∧ edgeCount H = 9) := by
  refine ⟨fun G g H h _ hg hk ha => lower_bound finite_certificate G g H h hg hk ha, ?_⟩
  exact ⟨⊥, fun v => v.val + 1, witness, witnessLabel,
    asymm_def.mpr (by simp), edgeless_ddm 2, witness_attaches, witness_count⟩

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedTwoSites
