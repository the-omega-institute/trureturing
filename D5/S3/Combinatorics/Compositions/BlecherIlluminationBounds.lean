/- GID: D5/S3/Combinatorics/Compositions/BlecherIlluminationBounds
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/BlecherIlluminationBounds
   mirror-E: none(waiver:symbolic-composition-proof)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.BlecherIlluminationCounts]
   utility: none
   digest: Uniform bounds for the average lit-node count at positive weight. -/

import D5.S3.Combinatorics.Compositions.BlecherIlluminationCounts
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! Quantitative bounds on the total northwest-illuminated nodes. -/

namespace BlecherIllumination

open Finset
open scoped BigOperators

private theorem length_of_cuts {n : ℕ} (hn : 0 < n) (s : Finset (Fin (n - 1))) :
    ((compositionAsSetEquiv n).symm s).length = s.card + 1 := by
  let interior : Fin (n - 1) ↪ Fin (n + 1) :=
    { toFun := fun j => ⟨(j : ℕ) + 1, by
        have hj := j.isLt
        omega⟩
      inj' := by
        intro j k h
        apply Fin.ext
        have hv := congrArg Fin.val h
        change (j : ℕ) + 1 = (k : ℕ) + 1 at hv
        omega }
  have hboundaries :
      ((compositionAsSetEquiv n).symm s).boundaries =
        insert 0 (insert (Fin.last n) (s.map interior)) := by
    ext i
    change i ∈ ({a : Fin (n + 1) | a = 0 ∨ a = Fin.last n ∨
      ∃ (j : Fin (n - 1)) (_hj : j ∈ s), (a : ℕ) = (j : ℕ) + 1} : Set _).toFinset ↔ _
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, exists_prop, mem_insert, mem_map]
    constructor
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, Fin.ext h.symm⟩)
    · rintro (h | h | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, (congrArg Fin.val h).symm⟩)
  have hlast : Fin.last n ∉ s.map interior := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_map.mp h
    have hv := congrArg Fin.val hj
    change (j : ℕ) + 1 = n at hv
    have hlt := j.isLt
    omega
  have hzero : (0 : Fin (n + 1)) ∉ insert (Fin.last n) (s.map interior) := by
    intro h
    rcases mem_insert.mp h with h | h
    · have hv := congrArg Fin.val h
      change 0 = n at hv
      omega
    · obtain ⟨j, _, hj⟩ := mem_map.mp h
      have hv := congrArg Fin.val hj
      change (j : ℕ) + 1 = 0 at hv
      omega
  have hcard := ((compositionAsSetEquiv n).symm s).card_boundaries_eq_succ_length
  rw [hboundaries, card_insert_of_notMem hzero, card_insert_of_notMem hlast, card_map] at hcard
  omega

private theorem twice_sum_cut_card (m : ℕ) :
    2 * (∑ s : Finset (Fin m), s.card) = m * 2 ^ m := by
  let complement : Equiv.Perm (Finset (Fin m)) :=
    ⟨fun s => sᶜ, fun s => sᶜ, compl_compl, compl_compl⟩
  have hcompl : (∑ s : Finset (Fin m), (sᶜ).card) = ∑ s : Finset (Fin m), s.card :=
    Equiv.sum_comp complement Finset.card
  calc
    _ = (∑ s : Finset (Fin m), s.card) + (∑ s : Finset (Fin m), (sᶜ).card) := by
      rw [hcompl, two_mul]
    _ = ∑ _ : Finset (Fin m), m := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by
        simpa only [Fintype.card_fin] using s.card_add_card_compl
    _ = _ := by simp [Nat.mul_comm]

/-- Each interior cut is present in half the cut subsets, by complementation. -/
private theorem twice_sum_composition_length (n : ℕ) (hn : 0 < n) :
    2 * (∑ c : Composition n, c.length) = (n + 1) * 2 ^ (n - 1) := by
  let cuts := (compositionEquiv n).trans (compositionAsSetEquiv n)
  have hsum : (∑ s : Finset (Fin (n - 1)), (cuts.symm s).length) =
      ∑ c : Composition n, c.length :=
    cuts.symm.sum_comp (fun c => c.length)
  have hlen (s : Finset (Fin (n - 1))) : (cuts.symm s).length = s.card + 1 := by
    change (((compositionAsSetEquiv n).symm s).toComposition).length = _
    rw [CompositionAsSet.toComposition_length]
    exact length_of_cuts hn s
  rw [← hsum]
  simp_rw [hlen]
  rw [Finset.sum_add_distrib, Nat.mul_add, twice_sum_cut_card]
  have hcard : (∑ _ : Finset (Fin (n - 1)), (1 : ℕ)) = 2 ^ (n - 1) := by simp
  rw [hcard, ← Nat.add_mul, show n - 1 + 2 = n + 1 by omega]

/-- The zero-based column index of the part at distance `r` from the right. -/
private abbrev rightIndex {n : ℕ} (c : Composition n) (r : ℕ) : ℕ :=
  c.length - (r + 1)

private abbrev TallPart {n : ℕ} (r d : ℕ) (c : Composition n) : Prop :=
  r < c.length ∧ d + 1 ≤ height c (rightIndex c r)

/-- Shortening the indicated part by `d` injects this event into weight `n - d`. -/
private theorem card_tallPart_le (n r d : ℕ) :
    ((univ : Finset (Composition n)).filter (TallPart r d)).card ≤ 2 ^ (n - d - 1) := by
  let shorten : {c : Composition n // TallPart r d c} → Composition (n - d) := fun c => by
    have hj : rightIndex c.val r < c.val.length := by
      have hr := c.property.1
      change c.val.length - (r + 1) < c.val.length
      omega
    have ht := c.property.2
    have hn := height_le c.val hj
    exact replacePart c.val (rightIndex c.val r) (height c.val (rightIndex c.val r) - d)
      hj (by omega) (by omega)
  have hblocks (c : {c : Composition n // TallPart r d c}) :
      (shorten c).blocks = c.val.blocks.set (rightIndex c.val r)
        (height c.val (rightIndex c.val r) - d) := rfl
  have hlength (c : {c : Composition n // TallPart r d c}) :
      (shorten c).length = c.val.length := by
    change (shorten c).blocks.length = c.val.blocks.length
    rw [hblocks, List.length_set]
  have hinj : Function.Injective shorten := by
    intro c e h
    have hlen : c.val.length = e.val.length := by
      rw [← hlength c, ← hlength e, h]
    let j := rightIndex c.val r
    have hindex : j = rightIndex e.val r := congrArg (fun k => k - (r + 1)) hlen
    have hjc : j < c.val.length := by
      have hr := c.property.1
      change c.val.length - (r + 1) < c.val.length
      omega
    have hje : j < e.val.length := hlen ▸ hjc
    have hchanged := congrArg Composition.blocks h
    rw [hblocks c, hblocks e, ← hindex] at hchanged
    change c.val.blocks.set j (height c.val j - d) =
      e.val.blocks.set j (height e.val j - d) at hchanged
    have hget := congrArg (fun parts : List ℕ => parts[j]?.getD 0) hchanged
    have hshort : height c.val j - d = height e.val j - d := by
      simpa only [List.getElem?_set_self hjc, List.getElem?_set_self hje, Option.getD_some]
        using hget
    have hc : d + 1 ≤ height c.val j := c.property.2
    have he : d + 1 ≤ height e.val j := by
      rw [hindex]
      exact e.property.2
    have hheight : height c.val j = height e.val j := by omega
    apply Subtype.ext
    apply Composition.ext
    calc
      c.val.blocks = (c.val.blocks.set j (height c.val j - d)).set j (height c.val j) := by
        rw [List.set_set, height_eq_getElem c.val hjc, List.set_getElem_self hjc]
      _ = (e.val.blocks.set j (height e.val j - d)).set j (height e.val j) :=
        congrArg₂ (fun parts a => List.set parts j a) hchanged hheight
      _ = e.val.blocks := by
        rw [List.set_set, height_eq_getElem e.val hje, List.set_getElem_self hje]
  calc
    _ = Fintype.card {c : Composition n // TallPart r d c} :=
      (Fintype.card_subtype (TallPart r d)).symm
    _ ≤ Fintype.card (Composition (n - d)) := Fintype.card_le_of_injective shorten hinj
    _ = _ := composition_card (n - d)

private abbrev nodeExcess {n : ℕ} (c : Composition n) : ℕ :=
  nodeCount c - c.length

private theorem nodeExcess_le_weight {n : ℕ} (c : Composition n) : nodeExcess c ≤ n := by
  have hmax : nodeCount c ≤ c.length + n := by
    rw [nodeCount_eq_prefixMax, prefixMax]
    apply Finset.sup_le
    intro j hj
    have hj' := mem_range.mp hj
    have hheight := height_le c hj'
    unfold skewHeight
    omega
  change nodeCount c - c.length ≤ n
  omega

private theorem exists_tallPart_of_tail {n t : ℕ} (c : Composition n)
    (ht : t < nodeExcess c) :
    ∃ r ∈ range (n - (t + 1)), TallPart r (r + t + 1) c := by
  change t < nodeCount c - c.length at ht
  have hwitness : ∃ j < c.length, c.length + t < skewHeight c j := by
    by_contra h
    have hmax : nodeCount c ≤ c.length + t := by
      rw [nodeCount_eq_prefixMax, prefixMax]
      apply Finset.sup_le
      intro j hj
      exact le_of_not_gt fun hgt => h ⟨j, mem_range.mp hj, hgt⟩
    omega
  obtain ⟨j, hj, htall⟩ := hwitness
  let r := c.length - (j + 1)
  have hindex : rightIndex c r = j := by
    change c.length - (c.length - (j + 1) + 1) = j
    omega
  have hheight := height_le c hj
  unfold skewHeight at htall
  have hr : r < c.length := by
    dsimp only [r]
    omega
  have hpart : r + t + 1 + 1 ≤ height c j := by
    dsimp only [r]
    omega
  refine ⟨r, mem_range.mpr (by omega), hr, ?_⟩
  rw [hindex]
  exact hpart

private theorem sum_pow_two_reverse (k : ℕ) :
    (∑ i ∈ range k, 2 ^ (k - (i + 1))) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hshift (i : ℕ) : k + 1 - (i + 1 + 1) = k - (i + 1) := by omega
    rw [Finset.sum_range_succ']
    simp_rw [hshift, zero_add, Nat.add_sub_cancel]
    rw [add_right_comm, ih, pow_succ, mul_two]

/-- The union bound at excess threshold `t + 1`, summed over feasible right indices. -/
private theorem card_nodeExcess_tail (n t : ℕ) :
    ((univ : Finset (Composition n)).filter (fun c => t < nodeExcess c)).card + 1 ≤
      2 ^ (n - (t + 1)) := by
  rw [Finset.card_filter]
  calc
    _ ≤ (∑ c : Composition n, ∑ r ∈ range (n - (t + 1)),
        if TallPart r (r + t + 1) c then (1 : ℕ) else 0) + 1 := by
      apply Nat.add_le_add_right
      apply Finset.sum_le_sum
      intro c _
      by_cases ht : t < nodeExcess c
      · obtain ⟨r, hr, hpart⟩ := exists_tallPart_of_tail c ht
        rw [ite_eq_left ht]
        have hsingle := Finset.single_le_sum
          (f := fun r => if TallPart r (r + t + 1) c then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hr
        simpa only [ite_eq_left hpart] using hsingle
      · rw [ite_eq_right ht]
        exact Nat.zero_le _
    _ = (∑ r ∈ range (n - (t + 1)),
        ((univ : Finset (Composition n)).filter (TallPart r (r + t + 1))).card) + 1 := by
      rw [Finset.sum_comm]
      simp only [Finset.card_filter]
    _ ≤ (∑ r ∈ range (n - (t + 1)), 2 ^ (n - (t + 1) - (r + 1))) + 1 := by
      apply Nat.add_le_add_right
      apply Finset.sum_le_sum
      intro r _
      have hexp : n - (r + t + 1) - 1 = n - (t + 1) - (r + 1) := by omega
      simpa only [hexp] using card_tallPart_le n r (r + t + 1)
    _ = _ := sum_pow_two_reverse (n - (t + 1))

/-- Summing the finite tails gives the excess bound in additive natural-number form. -/
private theorem sum_nodeExcess_bound (n : ℕ) :
    (∑ c : Composition n, nodeExcess c) + n + 1 ≤ 2 ^ n := by
  have htail (c : Composition n) :
      (∑ t ∈ range n, if t < nodeExcess c then (1 : ℕ) else 0) = nodeExcess c := by
    have hfilter : (range n).filter (fun t => t < nodeExcess c) = range (nodeExcess c) := by
      ext t
      simp only [mem_filter, mem_range]
      have hbound := nodeExcess_le_weight c
      omega
    rw [← Finset.card_filter, hfilter, card_range]
  have hsum : (∑ c : Composition n, nodeExcess c) =
      ∑ t ∈ range n, ((univ : Finset (Composition n)).filter (fun c => t < nodeExcess c)).card := by
    calc
      _ = ∑ c : Composition n, ∑ t ∈ range n, if t < nodeExcess c then (1 : ℕ) else 0 :=
        Finset.sum_congr rfl fun c _ => (htail c).symm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.card_filter]
  rw [hsum]
  calc
    _ = (∑ t ∈ range n,
        (((univ : Finset (Composition n)).filter (fun c => t < nodeExcess c)).card + 1)) + 1 := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ (∑ t ∈ range n, 2 ^ (n - (t + 1))) + 1 := by
      exact Nat.add_le_add_right (Finset.sum_le_sum fun t _ => card_nodeExcess_tail n t) 1
    _ = _ := sum_pow_two_reverse n

private theorem totalNodes_nat_bounds (n : ℕ) :
    (∑ c : Composition n, c.length) ≤ totalNodes n ∧
      totalNodes n + n + 1 ≤ (∑ c : Composition n, c.length) + 2 ^ n := by
  have hsplit : (∑ c : Composition n, c.length) + (∑ c : Composition n, nodeExcess c) =
      totalNodes n := by
    rw [← Finset.sum_add_distrib, totalNodes]
    exact Finset.sum_congr rfl fun c _ => by
      have hle := length_le_nodeCount c
      change c.length + (nodeCount c - c.length) = nodeCount c
      omega
  have hbound := sum_nodeExcess_bound n
  omega

/-- The normalized node count lies between the mean length and that mean plus two. -/
theorem totalNodes_normalized_bounds (n : ℕ) (hn : 0 < n) :
    0 ≤ (totalNodes n : ℝ) / 2 ^ (n - 1) - ((n : ℝ) + 1) / 2 ∧
      (totalNodes n : ℝ) / 2 ^ (n - 1) - ((n : ℝ) + 1) / 2 ≤ 2 := by
  let lengthSum : ℕ := ∑ c : Composition n, c.length
  let scale : ℝ := 2 ^ (n - 1)
  have hscale : 0 < scale := pow_pos (by norm_num) _
  have hlength : 2 * (lengthSum : ℝ) = ((n : ℝ) + 1) * scale := by
    dsimp only [lengthSum, scale]
    exact_mod_cast twice_sum_composition_length n hn
  have hmean : (lengthSum : ℝ) / scale = ((n : ℝ) + 1) / 2 := by
    apply (div_eq_iff hscale.ne').2
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    simpa only [mul_comm (lengthSum : ℝ) 2] using hlength
  have hpower : (2 : ℝ) ^ n = 2 * scale := by
    calc
      _ = (2 : ℝ) ^ (n - 1 + 1) := congrArg (fun k : ℕ => (2 : ℝ) ^ k) (by omega)
      _ = _ := pow_succ' _ _
  obtain ⟨hlower, hupper⟩ := totalNodes_nat_bounds n
  change lengthSum ≤ totalNodes n at hlower
  have hupper' : totalNodes n ≤ lengthSum + 2 ^ n := by
    change totalNodes n + n + 1 ≤ lengthSum + 2 ^ n at hupper
    omega
  have hlowerReal : (lengthSum : ℝ) ≤ (totalNodes n : ℝ) := by exact_mod_cast hlower
  have hupperReal : (totalNodes n : ℝ) ≤ (lengthSum : ℝ) + (2 : ℝ) ^ n := by
    exact_mod_cast hupper'
  change 0 ≤ (totalNodes n : ℝ) / scale - ((n : ℝ) + 1) / 2 ∧
    (totalNodes n : ℝ) / scale - ((n : ℝ) + 1) / 2 ≤ 2
  rw [← hmean]
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right hlowerReal hscale.le)
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hscale).2
    rw [add_mul, div_mul_cancel₀ _ hscale.ne', ← hpower, add_comm]
    exact hupperReal

end BlecherIllumination
