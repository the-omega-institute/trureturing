/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/FiveTriangleExclusion
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/Classification.threeNode_minimum_lengths_ge_four; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/FiveTriangleExclusion.no_five_triangle_ornament
   digest: A kernel-checked exclusion of five directed triangles at every base order. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Five directed triangles with three or four attachment nodes

For each candidate set of magnitudes in `1, …, 14`, the checker partitions
the offsets into triangles using their adjacent gaps. At each step the least
unused offset determines the first vertex of the next sorted triangle.
Both cyclic directions are included. For each magnitude the base balance
equation is affine in the base order, with coefficients given by the signed
count and the signed sum of one-based offsets.

The exclusion theorem transports the signed entries of an arbitrary labeling
equivalence to a partition examined by this checker.
-/

set_option autoImplicit false

open scoped List

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangles

private structure Triangle where
  low : ℕ
  mid : ℕ
  high : ℕ
  forward : Bool

private def Triangle.vertices (t : Triangle) : List ℕ :=
  [t.low, t.mid, t.high]

private def orient (forward : Bool) (w : ℤ) : ℤ :=
  if forward then w else -w

private def Triangle.entries (t : Triangle) : List (ℕ × ℤ) :=
  [(t.low, orient t.forward ((t.high : ℤ) - t.mid)),
   (t.mid, orient t.forward ((t.low : ℤ) - t.high)),
   (t.high, orient t.forward ((t.mid : ℤ) - t.low))]

private def Triangle.Valid (support : List ℕ) (t : Triangle) : Prop :=
  t.low < t.mid ∧ t.mid < t.high ∧
  t.mid - t.low ∈ support ∧ t.high - t.mid ∈ support ∧ t.high - t.low ∈ support

private def cyclicEntries (x y z : ℕ) : List (ℕ × ℤ) :=
  [(x, (z : ℤ) - y), (y, (x : ℤ) - z), (z, (y : ℤ) - x)]

/-- Sorting a row's offsets leaves precisely the two orientations of its
directed cycle. The permutation keeps each weight with its own vertex. -/
private theorem normalize (x y z : ℕ) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ t : Triangle, t.low < t.mid ∧ t.mid < t.high ∧ t.entries ~ cyclicEntries x y z := by
  let a : ℕ × ℤ := (x, (z : ℤ) - y)
  let b : ℕ × ℤ := (y, (x : ℤ) - z)
  let c : ℕ × ℤ := (z, (y : ℤ) - x)
  have h₁ : [a, c, b] ~ [a, b, c] := (List.Perm.swap b c []).cons a
  have h₂ : [b, a, c] ~ [a, b, c] := List.Perm.swap a b [c]
  have h₃ : [b, c, a] ~ [a, b, c] := List.perm_middle (l₁ := [b, c]) (l₂ := [])
  have h₄ : [c, a, b] ~ [a, b, c] := (List.perm_middle (l₁ := [a, b]) (l₂ := [])).symm
  have h₅ : [c, b, a] ~ [a, b, c] := (List.Perm.swap b c [a]).trans h₃
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · rcases lt_or_gt_of_ne hyz with hyz | hzy
    · exact ⟨⟨x, y, z, true⟩, hxy, hyz, List.Perm.refl _⟩
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · refine ⟨⟨x, z, y, false⟩, hxz, hzy, ?_⟩
        simpa [cyclicEntries, Triangle.entries, orient, neg_sub, a, b, c] using h₁
      · exact ⟨⟨z, x, y, true⟩, hzx, hxy, h₄⟩
  · rcases lt_or_gt_of_ne hxz with hxz | hzx
    · refine ⟨⟨y, x, z, false⟩, hyx, hxz, ?_⟩
      simpa [cyclicEntries, Triangle.entries, orient, neg_sub, a, b, c] using h₂
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · exact ⟨⟨y, z, x, true⟩, hyz, hzx, h₃⟩
      · refine ⟨⟨z, y, x, false⟩, hzy, hyx, ?_⟩
        simpa [cyclicEntries, Triangle.entries, orient, neg_sub, a, b, c] using h₅

private def labeledEntry (offset : Fin 5 × Fin 3 ≃ Fin 15) (v : Fin 5 × Fin 3) :
    ℕ × ℤ :=
  ((offset v).val, rowWeight offset v)

private def rowEntries (offset : Fin 5 × Fin 3 ≃ Fin 15) (r : Fin 5) : List (ℕ × ℤ) :=
  List.ofFn fun i : Fin 3 => labeledEntry offset (r, i)

private theorem rowEntries_eq (offset : Fin 5 × Fin 3 ≃ Fin 15) (r : Fin 5) :
    rowEntries offset r =
      cyclicEntries (offset (r, 0)).val (offset (r, 1)).val (offset (r, 2)).val := by
  have hprev : ((finRotate 3).symm 0 = 2) ∧ ((finRotate 3).symm 1 = 0) ∧
      ((finRotate 3).symm 2 = 1) := by decide
  have hnext : (finRotate 3 0 = 1) ∧ (finRotate 3 1 = 2) ∧ (finRotate 3 2 = 0) := by decide
  have hs₀ : (0 : Fin 1).succ.succ = (2 : Fin 3) := rfl
  have hs₁ : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  simp only [rowEntries, List.ofFn_succ, List.ofFn_zero, hs₀, hs₁, labeledEntry, rowWeight, cycleWeight, cyclicEntries,
    hprev.1, hprev.2.1, hprev.2.2, hnext.1, hnext.2.1, hnext.2.2]

private theorem normalize_row (offset : Fin 5 × Fin 3 ≃ Fin 15) (r : Fin 5) :
    ∃ t : Triangle, t.low < t.mid ∧ t.mid < t.high ∧ t.entries ~ rowEntries offset r := by
  have distinct (i j : Fin 3) (h : i ≠ j) :
      (offset (r, i)).val ≠ (offset (r, j)).val := by
    intro heq
    exact h (congrArg Prod.snd (offset.injective (Fin.ext heq)))
  rw [rowEntries_eq]
  exact normalize _ _ _ (distinct 0 1 (by decide)) (distinct 1 2 (by decide))
    (distinct 0 2 (by decide))

private def gaps (support : List ℕ) : List (ℕ × ℕ) :=
  support.flatMap fun u => (support.filter fun v => support.contains (u + v)).map (u, ·)

/-- Branch on the triangle containing the smallest unused offset. -/
private def covers (allowed : List (ℕ × ℕ)) : ℕ → List ℕ → List (List Triangle)
  | 0, unused => if unused.isEmpty then [[]] else []
  | _ + 1, [] => []
  | depth + 1, a :: rest =>
    allowed.flatMap fun (u, v) =>
      let b := a + u
      let c := b + v
      if rest.contains b && rest.contains c then
        (covers allowed depth ((rest.erase b).erase c)).flatMap fun ts =>
          [⟨a, b, c, true⟩ :: ts, ⟨a, b, c, false⟩ :: ts]
      else []

/-- Every partition of the unused offsets into admissible oriented triangles
occurs up to a permutation of its rows. -/
private theorem covers_complete (support : List ℕ) (depth : ℕ) (unused : List ℕ)
    (ts : List Triangle) (hlen : ts.length = depth)
    (hsorted : unused.Pairwise (· < ·))
    (hcover : (ts.flatMap Triangle.vertices).Perm unused)
    (hvalid : ∀ t ∈ ts, Triangle.Valid support t) :
    ∃ us ∈ covers (gaps support) depth unused, us.Perm ts := by
  induction depth generalizing unused ts with
  | zero =>
    have hnil : ts = [] := List.length_eq_zero_iff.mp hlen
    subst ts
    cases unused with
    | nil => exact ⟨[], by simp [covers], List.Perm.nil⟩
    | cons a rest =>
      have := hcover.length_eq
      simp at this
  | succ depth ih =>
    cases unused with
    | nil =>
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
        have := hcover.length_eq
        simp [Triangle.vertices] at this
    | cons a rest =>
      have ha : a ∈ ts.flatMap Triangle.vertices :=
        hcover.mem_iff.mpr (by simp)
      obtain ⟨t, ht, hat⟩ := List.mem_flatMap.mp ha
      obtain ⟨hlt, hgt, hu, hv, huv⟩ := hvalid t ht
      have ht_mem (x : ℕ) (hx : x ∈ t.vertices) : x ∈ a :: rest :=
        hcover.mem_iff.mp (List.mem_flatMap.mpr ⟨t, ht, hx⟩)
      have low_mem := ht_mem t.low (by simp [Triangle.vertices])
      have hlow : t.low = a := by
        rcases List.mem_cons.mp low_mem with heq | hrest
        · exact heq
        · have hmin := (List.pairwise_cons.mp hsorted).1 _ hrest
          simp only [Triangle.vertices, List.mem_cons, List.not_mem_nil, or_false] at hat
          omega
      have hmid : t.mid ∈ rest := by
        have := ht_mem t.mid (by simp [Triangle.vertices])
        exact (List.mem_cons.mp this).resolve_left (by omega)
      have hhigh : t.high ∈ rest := by
        have := ht_mem t.high (by simp [Triangle.vertices])
        exact (List.mem_cons.mp this).resolve_left (by omega)
      obtain ⟨before, after, rfl⟩ := List.append_of_mem ht
      have hfirst : List.Perm (before ++ t :: after) (t :: (before ++ after)) :=
        List.perm_middle
      have hlen' : (before ++ after).length = depth := by
        have hp := hfirst.length_eq
        simp only [List.length_cons] at hp
        omega
      have hcover' : (t :: (before ++ after)).flatMap Triangle.vertices ~ a :: rest :=
        (hfirst.flatMap_right Triangle.vertices).symm.trans hcover
      have htail : (before ++ after).flatMap Triangle.vertices ~
          (rest.erase t.mid).erase t.high := by
        -- Cancel the three vertices of the leading triangle on both sides.
        have hp : t.mid :: t.high :: (before ++ after).flatMap Triangle.vertices ~ rest := by
          apply List.Perm.cons_inv (a := a)
          simpa [List.flatMap_cons, Triangle.vertices, hlow] using hcover'
        simpa using (hp.erase t.mid).erase t.high
      have hsorted' : ((rest.erase t.mid).erase t.high).Pairwise (· < ·) :=
        List.Pairwise.sublist (List.erase_sublist.trans List.erase_sublist)
          (List.pairwise_cons.mp hsorted).2
      have hvalid' : ∀ s ∈ before ++ after, Triangle.Valid support s := by
        intro s hs
        apply hvalid s
        rw [List.mem_append] at hs ⊢
        exact hs.imp id (fun hm => List.mem_cons_of_mem _ hm)
      obtain ⟨us, hus, hperm⟩ := ih _ _ hlen' hsorted' htail hvalid'
      refine ⟨t :: us, ?_, (hperm.cons t).trans hfirst.symm⟩
      let u := t.mid - t.low
      let v := t.high - t.mid
      have hb : a + u = t.mid := by dsimp [u]; omega
      have hc : t.mid + v = t.high := by dsimp [v]; omega
      have hsum : u + v = t.high - t.low := by dsimp [u, v]; omega
      have hg : (u, v) ∈ gaps support := by
        apply List.mem_flatMap.mpr
        refine ⟨u, hu, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, ?_⟩, rfl⟩⟩
        exact List.contains_iff_mem.mpr (hsum ▸ huv)
      rw [covers]
      apply List.mem_flatMap.mpr
      refine ⟨(u, v), hg, ?_⟩
      simp only [hb, hc, List.contains_iff_mem.mpr hmid, List.contains_iff_mem.mpr hhigh,
        Bool.true_and, ite_true]
      apply List.mem_flatMap.mpr
      refine ⟨us, hus, ?_⟩
      cases t with
      | mk low mid high forward =>
        cases forward <;> simp_all

private def signed (k : ℕ) (w x : ℤ) : ℤ :=
  (if w = (k : ℤ) then x else 0) - (if w = -(k : ℤ) then x else 0)

private def contribution (ts : List Triangle) (k : ℕ) (label : ℕ → ℤ) : ℤ :=
  ((ts.flatMap Triangle.entries).map fun (a, w) => signed k w (label a)).sum

private def affine (ts : List Triangle) (k : ℕ) : ℤ × ℤ :=
  (contribution ts k (fun _ => 1), contribution ts k (fun a => (a : ℤ) + 1))

/-- Each pair holds the coefficient of the base order and the constant term.
A nonzero coefficient determines the only possible base order. -/
private def feasible (support : List ℕ) (ts : List Triangle) : Bool :=
  support.all (fun k => (ts.flatMap Triangle.entries).any fun p => p.2.natAbs == k) &&
  let equations := support.map (affine ts)
  match equations.find? (fun p => p.1 != 0) with
  | none => equations.all fun p => p.2 == 0
  | some (coefficient, constant) =>
    let n := -constant / coefficient
    (support.all fun k => decide ((k : ℤ) ≤ n)) &&
      equations.all fun p => p.1 * n + p.2 == 0

private def supports (size : ℕ) : List (List ℕ) :=
  (List.range' 1 14).sublistsLen size

-- Consume each cover as soon as it is found. The search keeps a predicate
-- for the triangles still missing from the cover.
private def coversAny (allowed : List (ℕ × ℕ)) :
    ℕ → List ℕ → (List Triangle → Bool) → Bool
  | 0, unused, accept => unused.isEmpty && accept []
  | _ + 1, [], _ => false
  | depth + 1, a :: rest, accept =>
    allowed.any fun (u, v) =>
      let b := a + u
      let c := b + v
      if rest.contains b && rest.contains c then
        coversAny allowed depth ((rest.erase b).erase c) fun ts =>
          accept (⟨a, b, c, true⟩ :: ts) || accept (⟨a, b, c, false⟩ :: ts)
      else false

private theorem coversAny_eq (allowed : List (ℕ × ℕ)) (depth : ℕ) (unused : List ℕ)
    (accept : List Triangle → Bool) :
    coversAny allowed depth unused accept = (covers allowed depth unused).any accept := by
  induction depth generalizing unused accept with
  | zero => by_cases h : unused.isEmpty <;> simp [coversAny, covers, h]
  | succ depth ih =>
    cases unused with
    | nil => rfl
    | cons a rest =>
      simp only [coversAny, covers, List.any_flatMap]
      apply List.any_congr rfl
      rintro ⟨u, v⟩
      split <;> simp [ih]

private def hasPlacementIn (candidates : List (List ℕ)) : Bool :=
  candidates.any fun support =>
    coversAny (gaps support) 5 (List.range 15) (feasible support)

private def hasPlacement (size : ℕ) : Bool :=
  hasPlacementIn (supports size)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem hasPlacement_three_eq_false : hasPlacement 3 = false := by decide +kernel

private theorem hasPlacementIn_split (candidates : List (List ℕ)) (n : ℕ) :
    hasPlacementIn candidates =
      (hasPlacementIn (candidates.take n) || hasPlacementIn (candidates.drop n)) := by
  unfold hasPlacementIn
  conv_lhs => rw [← List.take_append_drop n candidates, List.any_append]

-- Later supports produce more complete covers. Use shorter slices there
-- so each closed theorem bounds the work of one kernel reduction.
section
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem noPlacementFour0To715 : hasPlacementIn ((supports 4).take 715) = false := by
  decide +kernel

private theorem noPlacementFour715To890 :
    hasPlacementIn (((supports 4).drop 715).take 175) = false := by
  decide +kernel

private theorem noPlacementFour890To975 :
    hasPlacementIn (((supports 4).drop 890).take 85) = false := by
  decide +kernel

private theorem noPlacementFour975To989 :
    hasPlacementIn (((supports 4).drop 975).take 14) = false := by
  decide +kernel

private theorem noPlacementFour989To999 :
    hasPlacementIn (((supports 4).drop 989).take 10) = false := by
  decide +kernel

private theorem noPlacementFour999To1000 :
    hasPlacementIn (((supports 4).drop 999).take 1) = false := by
  decide +kernel

private theorem noPlacementFourFrom1000 : hasPlacementIn ((supports 4).drop 1000) = false := by
  decide +kernel

end

private theorem hasPlacement_four_eq_false : hasPlacement 4 = false := by
  simp only [hasPlacement, hasPlacementIn_split (supports 4) 715, noPlacementFour0To715,
    hasPlacementIn_split ((supports 4).drop 715) 175, noPlacementFour715To890,
    hasPlacementIn_split ((supports 4).drop 890) 85, noPlacementFour890To975,
    hasPlacementIn_split ((supports 4).drop 975) 14, noPlacementFour975To989,
    hasPlacementIn_split ((supports 4).drop 989) 10, noPlacementFour989To999,
    hasPlacementIn_split ((supports 4).drop 999) 1, noPlacementFour999To1000,
    List.drop_drop, Nat.reduceAdd, Bool.false_or, noPlacementFourFrom1000]

private def allEntries (offset : Fin 5 × Fin 3 ≃ Fin 15) : List (ℕ × ℤ) :=
  List.ofFn fun i : Fin 15 => labeledEntry offset (finProdFinEquiv.symm i)

private theorem allEntries_eq_rows (offset : Fin 5 × Fin 3 ≃ Fin 15) :
    allEntries offset = (List.ofFn (id : Fin 5 → Fin 5)).flatMap (rowEntries offset) := by
  unfold allEntries
  rw [List.flatMap_def, List.map_ofFn, List.ofFn_mul (m := 5) (n := 3)]
  congr 1

private theorem mem_magnitudes_iff (offset : Fin 5 × Fin 3 ≃ Fin 15) (k : ℕ) :
    k ∈ magnitudes (rowWeight offset) ↔ ∃ p ∈ allEntries offset, p.2.natAbs = k := by
  simp only [magnitudes, Finset.mem_image, Finset.mem_univ, true_and, allEntries]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨labeledEntry offset v, List.mem_ofFn.mpr ⟨finProdFinEquiv v, by simp⟩, hv⟩
  · rintro ⟨p, hp, hk⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨finProdFinEquiv.symm i, hk⟩

private theorem weight_bounds (offset : Fin 5 × Fin 3 ≃ Fin 15) (v : Fin 5 × Fin 3) :
    1 ≤ (rowWeight offset v).natAbs ∧ (rowWeight offset v).natAbs ≤ 14 := by
  have hne : ∀ i : Fin 3, (finRotate 3).symm i ≠ finRotate 3 i := by decide
  let a := offset (v.1, (finRotate 3).symm v.2)
  let b := offset (v.1, finRotate 3 v.2)
  have hab : a.val ≠ b.val := fun h =>
    hne v.2 (congrArg Prod.snd (offset.injective (Fin.ext h)))
  have ha := a.isLt
  have hb := b.isLt
  change 1 ≤ ((a.val : ℤ) - b.val).natAbs ∧ ((a.val : ℤ) - b.val).natAbs ≤ 14
  omega

private theorem support_complete (offset : Fin 5 × Fin 3 ≃ Fin 15) {size : ℕ}
    (hsize : (magnitudes (rowWeight offset)).card = size) :
    ∃ support ∈ supports size, ∀ k, k ∈ support ↔ k ∈ magnitudes (rowWeight offset) := by
  let candidates := List.range' 1 14
  let support := candidates.filter (fun k => decide (k ∈ magnitudes (rowWeight offset)))
  have hmem (k : ℕ) : k ∈ support ↔ k ∈ magnitudes (rowWeight offset) := by
    simp only [support, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun hk => ⟨?_, hk⟩⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hk
    have hv := weight_bounds offset v
    apply List.mem_range'.mpr
    exact ⟨(rowWeight offset v).natAbs - 1, by omega, by simp; omega⟩
  have hset : support.toFinset = magnitudes (rowWeight offset) := by
    ext k
    exact List.mem_toFinset.trans (hmem k)
  have hnodup : support.Nodup := by
    apply List.Nodup.filter
    decide
  exact ⟨support, List.mem_sublistsLen.mpr ⟨List.filter_sublist, by
    rw [← List.toFinset_card_of_nodup hnodup, hset, hsize]⟩, hmem⟩

private theorem vertices_perm (offset : Fin 5 × Fin 3 ≃ Fin 15) (ts : List Triangle)
    (hentries : ts.flatMap Triangle.entries ~ allEntries offset) :
    ts.flatMap Triangle.vertices ~ List.range 15 := by
  have h := hentries.map Prod.fst
  rw [List.map_flatMap] at h
  change ts.flatMap Triangle.vertices ~ (allEntries offset).map Prod.fst at h
  apply h.trans
  unfold allEntries
  rw [List.map_ofFn]
  let e : Fin 15 ≃ Fin 15 := finProdFinEquiv.symm.trans offset
  change (List.ofFn fun i => (e i).val) ~ List.range 15
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_ofFn.mpr (fun _ _ heq => e.injective (Fin.ext heq)))
    List.nodup_range).mpr
  intro a
  simp only [List.mem_ofFn, List.mem_range]
  refine ⟨fun ⟨i, hi⟩ => hi ▸ (e i).isLt, fun ha => ?_⟩
  exact ⟨e.symm ⟨a, ha⟩, congrArg Fin.val (e.apply_symm_apply ⟨a, ha⟩)⟩

private theorem triangle_valid (support : List ℕ) (t : Triangle)
    (hab : t.low < t.mid) (hbc : t.mid < t.high)
    (h : ∀ p ∈ t.entries, p.2.natAbs ∈ support) :
    t.Valid support := by
  have abs_orient (w : ℤ) : (orient t.forward w).natAbs = w.natAbs := by
    cases t.forward <;> simp [orient]
  have abs_gap (a b : ℕ) (h : a ≤ b) : ((b : ℤ) - a).natAbs = b - a := by
    rw [← Int.ofNat_sub h, Int.natAbs_natCast]
  have h₁ := h (t.low, orient t.forward ((t.high : ℤ) - t.mid)) (by simp [Triangle.entries])
  have h₂ := h (t.mid, orient t.forward ((t.low : ℤ) - t.high)) (by simp [Triangle.entries])
  have h₃ := h (t.high, orient t.forward ((t.mid : ℤ) - t.low)) (by simp [Triangle.entries])
  rw [abs_orient, abs_gap _ _ hbc.le] at h₁
  rw [abs_orient, ← neg_sub, Int.natAbs_neg, abs_gap _ _ (hab.trans hbc).le] at h₂
  rw [abs_orient, abs_gap _ _ hab.le] at h₃
  exact ⟨hab, hbc, h₃, h₁, h₂⟩

private theorem contribution_eq_zero (offset : Fin 5 × Fin 3 ≃ Fin 15) (n k : ℕ)
    (ts : List Triangle) (hentries : ts.flatMap Triangle.entries ~ allEntries offset)
    (hbal : Balanced n offset (rowWeight offset)) (hk : k ∈ magnitudes (rowWeight offset)) :
    contribution ts k (fun a => (n : ℤ) + (a + 1 : ℤ)) = 0 := by
  unfold contribution
  rw [(hentries.map (fun p : ℕ × ℤ => signed k p.2 ((n : ℤ) + (p.1 + 1 : ℤ)))).sum_eq]
  unfold allEntries
  rw [List.map_ofFn, List.sum_ofFn]
  let e : Fin 15 ≃ Fin 5 × Fin 3 := (finProdFinEquiv (m := 5) (n := 3)).symm
  change (∑ i, signed k (rowWeight offset (e i)) ((n : ℤ) + ((offset (e i)).val + 1 : ℤ))) = 0
  rw [e.sum_comp (fun v => signed k (rowWeight offset v) ((n : ℤ) + ((offset v).val + 1 : ℤ)))]
  have h := hbal k hk
  have h' := congrArg (fun s : ℕ => (s : ℤ)) h
  simp only [Nat.cast_sum, positive, negative, label, Finset.sum_filter,
    apply_ite, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_assoc] at h'
  simp only [signed, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h'

private theorem contribution_affine (ts : List Triangle) (k : ℕ) (n : ℤ) :
    contribution ts k (fun a => n + ((a : ℤ) + 1)) =
      (affine ts k).1 * n + (affine ts k).2 := by
  have pointwise (w x : ℤ) :
      signed k w (n + x) = signed k w 1 * n + signed k w x := by
    unfold signed
    split <;> split <;> simp
    omega
  unfold affine contribution
  simp only [pointwise, List.sum_map_add, List.sum_map_mul_right]

private theorem feasible_complete (support : List ℕ) (ts : List Triangle) (n : ℕ)
    (hused : ∀ k ∈ support, ∃ p ∈ ts.flatMap Triangle.entries, p.2.natAbs = k)
    (hfit : ∀ k ∈ support, k ≤ n)
    (hbalance : ∀ k ∈ support, contribution ts k (fun a => (n : ℤ) + ((a : ℤ) + 1)) = 0) :
    feasible support ts = true := by
  have ha (p : ℤ × ℤ) (hp : p ∈ support.map (affine ts)) : p.1 * (n : ℤ) + p.2 = 0 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [← contribution_affine]
    exact hbalance k hk
  unfold feasible
  rw [Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro k hk
    obtain ⟨p, hp, hpk⟩ := hused k hk
    exact List.any_eq_true.mpr ⟨p, hp, beq_iff_eq.mpr hpk⟩
  · dsimp only
    cases hf : (support.map (affine ts)).find? (fun p => p.1 != 0) with
    | none =>
      apply List.all_eq_true.mpr
      intro p hp
      have hp₀ := List.find?_eq_none.mp hf p hp
      simp at hp₀
      have hb := ha p hp
      simpa [hp₀] using hb
    | some p =>
      obtain ⟨c, s⟩ := p
      have hc : c ≠ 0 := by
        simpa using List.find?_some hf
      have hb := ha (c, s) (List.mem_of_find?_eq_some hf)
      have hn : -s / c = (n : ℤ) := by
        have he : -s = c * (n : ℤ) := by dsimp at hb; omega
        rw [he, Int.mul_ediv_cancel_left _ hc]
      dsimp only
      rw [hn, Bool.and_eq_true]
      exact ⟨List.all_eq_true.mpr (fun k hk => decide_eq_true (by exact_mod_cast hfit k hk)),
        List.all_eq_true.mpr (fun p hp => beq_iff_eq.mpr (ha p hp))⟩

private theorem no_placement {size : ℕ} (hcheck : hasPlacement size = false)
    (n : ℕ) (offset : Fin 5 × Fin 3 ≃ Fin 15)
    (fits : ∀ k ∈ magnitudes (rowWeight offset), k ≤ n)
    (hsize : (magnitudes (rowWeight offset)).card = size) :
    ¬ Balanced n offset (rowWeight offset) := by
  intro balance
  obtain ⟨support, hs, hsupport⟩ := support_complete offset hsize
  choose triangle hlow hhigh hrow using normalize_row offset
  let ts := List.ofFn triangle
  have hentries : ts.flatMap Triangle.entries ~ allEntries offset := by
    rw [allEntries_eq_rows, show ts = (List.ofFn (id : Fin 5 → Fin 5)).map triangle by
      rw [List.map_ofFn]; rfl, List.flatMap_map]
    exact List.Perm.flatMap_left _ (fun r _ => hrow r)
  have valid : ∀ t ∈ ts, t.Valid support := by
    intro t ht
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ht
    apply triangle_valid support _ (hlow r) (hhigh r)
    intro p hp
    apply (hsupport _).mpr
    apply (mem_magnitudes_iff offset _).mpr
    exact ⟨p, hentries.mem_iff.mp (List.mem_flatMap.mpr ⟨triangle r, ht, hp⟩), rfl⟩
  obtain ⟨us, hus, hu⟩ := covers_complete support 5 (List.range 15) ts List.length_ofFn
    List.pairwise_lt_range (vertices_perm offset ts hentries) valid
  have hentries' := (hu.flatMap_right Triangle.entries).trans hentries
  have hfeasible : feasible support us = true := by
    apply feasible_complete support us n
    · intro k hk
      obtain ⟨p, hp, heq⟩ := (mem_magnitudes_iff offset k).mp ((hsupport k).mp hk)
      exact ⟨p, hentries'.mem_iff.mpr hp, heq⟩
    · exact fun k hk => fits k ((hsupport k).mp hk)
    · exact fun k hk => contribution_eq_zero offset n k us hentries' balance ((hsupport k).mp hk)
  have hfound : hasPlacement size = true := by
    apply List.any_eq_true.mpr
    exact ⟨support, hs, (coversAny_eq _ _ _ _).trans
      (List.any_eq_true.mpr ⟨us, hus, hfeasible⟩)⟩
  exact Bool.noConfusion (hcheck.symm.trans hfound)

/-- Under the unshifted weighted sum of Definitions 1.4 and 1.5 of
arXiv:2611.10196v1, five directed triangles cannot be a three-node ornament.
The base labels are `1, …, n` and `offset` gives the ornament labels
`n + 1, …, n + 15` in cyclic row order. Since the base is already DDM,
its weights remain zero precisely when the attachment sums balance. -/
theorem no_five_triangle_ornament (n : ℕ) (offset : Fin 5 × Fin 3 ≃ Fin 15)
    (fits : ∀ k ∈ magnitudes (rowWeight offset), k ≤ n)
    (three : (magnitudes (rowWeight offset)).card = 3) : ¬ Balanced n offset (rowWeight offset) :=
  no_placement hasPlacement_three_eq_false n offset fits three

/-- No ordering of the fifteen consecutive ornament labels into five triangles
balances exactly four attachment magnitudes at any base order. -/
theorem no_five_triangle_ornament_four (n : ℕ) (offset : Fin 5 × Fin 3 ≃ Fin 15)
    (fits : ∀ k ∈ magnitudes (rowWeight offset), k ≤ n)
    (four : (magnitudes (rowWeight offset)).card = 4) :
    ¬ Balanced n offset (rowWeight offset) :=
  no_placement hasPlacement_four_eq_false n offset fits four

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiveTriangles
