/- GID: D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nearest points and ordered activity intervals for reciprocal unit exchanges. -/

module

public import D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
public import D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerTour
public import D5.S3.Combinatorics.TothmereszActivitySeries
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Nearest points and activity intervals for violet Jaeger trees -/

namespace D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals

open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange (transfer)

variable {L : Type*} [Fintype L] [DecidableEq L]

private def SymmetricExchange (H : Set (L → ℤ)) : Prop :=
  ∀ ⦃x y⦄, x ∈ H → y ∈ H → ∀ ⦃i⦄, y i < x i →
    ∃ j, x j < y j ∧ transfer x i j ∈ H ∧ transfer y j i ∈ H

private def distance (c x : L → ℤ) : ℤ :=
  ∑ i, |x i - c i|

private def IsNearest (H : Set (L → ℤ)) (c x : L → ℤ) : Prop :=
  x ∈ H ∧ ∀ y ∈ H, distance c x ≤ distance c y

omit [DecidableEq L] in
private theorem distance_nonneg (c x : L → ℤ) : 0 ≤ distance c x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem distance_transfer {i j : L} (hij : i ≠ j) (c x : L → ℤ) :
    distance c (transfer x i j) - distance c x =
      (|x i - 1 - c i| - |x i - c i|) + (|x j + 1 - c j| - |x j - c j|) := by
  have hi := Finset.mem_univ i
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  unfold distance
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ _ hi,
    ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, |transfer x i j k - c k| =
      ∑ k ∈ (Finset.univ.erase i).erase j, |x k - c k| := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [transfer, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
      (Finset.mem_erase.mp hk).1]
  rw [hrest]
  simp [transfer, hij, hij.symm]
  ring

private theorem abs_step_le {c u v : ℤ} (h : v < u) :
    |v + 1 - c| - |v - c| ≤ |u - c| - |u - 1 - c| := by
  simp only [abs_eq_max_neg]
  omega

private theorem reciprocal_distance_le (c : L → ℤ) {x y : L → ℤ} {i j : L}
    (hi : y i < x i) (hj : x j < y j) :
    (distance c (transfer x i j) - distance c x) +
      (distance c (transfer y j i) - distance c y) ≤ 0 := by
  have hij : i ≠ j := by rintro rfl; omega
  rw [distance_transfer hij, distance_transfer hij.symm]
  have h₁ := abs_step_le (c := c i) hi
  have h₂ := abs_step_le (c := c j) hj
  omega

private theorem distance_transfer_toward {x y : L → ℤ} {i j : L}
    (hi : y i < x i) (hj : x j < y j) :
    distance x (transfer y j i) = distance x y - 2 := by
  have hij : i ≠ j := by rintro rfl; omega
  have h := distance_transfer hij.symm x y
  rw [abs_of_nonneg (by omega : 0 ≤ y j - 1 - x j),
    abs_of_nonneg (by omega : 0 ≤ y j - x j),
    abs_of_nonpos (by omega : y i + 1 - x i ≤ 0),
    abs_of_nonpos (by omega : y i - x i ≤ 0)] at h
  omega

omit [Fintype L] in
private theorem exists_surplus {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {x y : L → ℤ} (hx : x ∈ H) (hy : y ∈ H) (hne : x ≠ y) :
    ∃ i, y i < x i := by
  by_contra! h
  apply hne
  funext i
  refine le_antisymm (h i) (le_of_not_gt fun hi => ?_)
  obtain ⟨j, hj, _, _⟩ := hex hy hx hi
  exact (not_lt_of_ge (h j)) hj

private theorem isNearest_iff_no_improving_transfer {H : Set (L → ℤ)}
    (hex : SymmetricExchange H) {c x : L → ℤ} (hx : x ∈ H) :
    IsNearest H c x ↔
      ∀ i j, transfer x i j ∈ H → distance c x ≤ distance c (transfer x i j) := by
  refine ⟨fun h i j hij => h.2 _ hij, fun hlocal => ⟨hx, ?_⟩⟩
  suffices h : ∀ n : ℕ, ∀ y ∈ H, (distance x y).toNat = n →
      distance c x ≤ distance c y by
    exact fun y hy => h _ y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy hn
    by_cases heq : x = y
    · subst y
      exact le_rfl
    obtain ⟨i, hi⟩ := exists_surplus hex hx hy heq
    obtain ⟨j, hj, hx', hy'⟩ := hex hx hy hi
    have hcost := reciprocal_distance_le c hi hj
    have hlocal' := hlocal i j hx'
    have htoward := distance_transfer_toward hi hj
    have hnonneg := distance_nonneg x (transfer y j i)
    have hlt : (distance x (transfer y j i)).toNat < n := by omega
    have hrec := ih _ hlt _ hy' rfl
    omega

private theorem transfer_improves_iff {c x : L → ℤ} {i j : L} (hij : i ≠ j) :
    distance c (transfer x i j) < distance c x ↔ c i < x i ∧ x j < c j := by
  have h := distance_transfer hij c x
  simp only [abs_eq_max_neg] at h
  omega

/-- An activity interval allows a downward (upward) deviation only when no earlier
label can receive from (transfer to) that coordinate. -/
@[expose] public def InInterval (H : Set (L → ℤ)) (order : L ↪ ℕ) (c x : L → ℤ) : Prop :=
  ∀ i, (c i < x i → ∀ j, order j < order i → transfer x i j ∉ H) ∧
    (x i < c i → ∀ j, order j < order i → transfer x j i ∉ H)

private theorem isNearest_of_mem_interval {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {order : L ↪ ℕ} {c x : L → ℤ} (hx : x ∈ H) (hc : InInterval H order c x) :
    IsNearest H c x := by
  apply (isNearest_iff_no_improving_transfer hex hx).2
  intro i j hmove
  by_cases heq : i = j
  · subst j
    have he : transfer x i i = x := by
      funext k
      by_cases hk : k = i <;> simp [transfer, hk]
    rw [he]
  · by_contra! himprove
    obtain ⟨hi, hj⟩ := (transfer_improves_iff heq).1 himprove
    rcases lt_or_gt_of_ne (fun h => heq (order.injective h)) with hlt | hgt
    · exact (hc j).2 hj i hlt hmove
    · exact (hc i).1 hi j hgt hmove

private def slice (H : Set (L → ℤ)) (fixed : Set L) (x : L → ℤ) : Set (L → ℤ) :=
  {y ∈ H | ∀ i ∈ fixed, y i = x i}

omit [Fintype L] in
private theorem symmetricExchange_slice {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    (fixed : Set L) (x : L → ℤ) : SymmetricExchange (slice H fixed x) := by
  intro y z hy hz i hi
  obtain ⟨j, hj, hy', hz'⟩ := hex hy.1 hz.1 hi
  have unchanged (a : L) (ha : a ∈ fixed) : a ≠ i ∧ a ≠ j := by
    have he := (hy.2 a ha).trans (hz.2 a ha).symm
    exact ⟨by rintro rfl; omega, by rintro rfl; omega⟩
  refine ⟨j, hj, ⟨hy', ?_⟩, ⟨hz', ?_⟩⟩
  · intro a ha
    obtain ⟨hai, haj⟩ := unchanged a ha
    simpa [transfer, hai, haj] using hy.2 a ha
  · intro a ha
    obtain ⟨hai, haj⟩ := unchanged a ha
    simpa [transfer, hai, haj] using hz.2 a ha

omit [Fintype L] in
private theorem mem_interval_slice_update {H : Set (L → ℤ)} {order : L ↪ ℕ}
    {c x z : L → ℤ} {fixed : Set L} {i : L} (t : ℤ)
    (hx : x ∈ slice H fixed z) (hc : InInterval H order c x)
    (hfixed : ∀ j, order j < order i → j ∈ fixed) :
    InInterval (slice H fixed z) order (Function.update c i t) x := by
  intro a
  by_cases ha : a = i
  · subst a
    constructor
    · intro _ j hj hmove
      have hne : j ≠ i := fun he => by subst j; exact (lt_irrefl _) hj
      have he := (hmove.2 j (hfixed j hj)).trans (hx.2 j (hfixed j hj)).symm
      simp [transfer, hne] at he
    · intro _ j hj hmove
      have hne : j ≠ i := fun he => by subst j; exact (lt_irrefl _) hj
      have he := (hmove.2 j (hfixed j hj)).trans (hx.2 j (hfixed j hj)).symm
      simp [transfer, hne] at he
  · constructor
    · intro hlt j hj hmove
      exact (hc a).1 (by simpa [Function.update_of_ne ha] using hlt) j hj hmove.1
    · intro hlt j hj hmove
      exact (hc a).2 (by simpa [Function.update_of_ne ha] using hlt) j hj hmove.1

private theorem eq_coordinate_of_distance_eq {c x y : L → ℤ} {i : L}
    (heq : ∀ t : ℤ, distance (Function.update c i t) x =
      distance (Function.update c i t) y) :
    x i = y i := by
  have split (z : L → ℤ) (t : ℤ) :
      distance (Function.update c i t) z =
        (∑ j ∈ Finset.univ.erase i, |z j - c j|) + |z i - t| := by
    unfold distance
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hlo := heq (min (x i) (y i))
  have hhi := heq (max (x i) (y i))
  rw [split, split, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)),
    abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))] at hlo
  rw [split, split, abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _)),
    abs_of_nonpos (sub_nonpos.mpr (le_max_right _ _))] at hhi
  omega

/-- A downward-closed set of labels with the same predecessors in both orders. -/
public structure CommonPrefix (orderX orderY : L ↪ ℕ) (labels : Set L) : Prop where
  closed : ∀ ⦃i j⦄, i ∈ labels → orderX j < orderX i → j ∈ labels
  agrees : ∀ ⦃i⦄, i ∈ labels → ∀ j, orderX j < orderX i ↔ orderY j < orderY i

private theorem eq_on_common_prefix {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {orderX orderY : L ↪ ℕ} {labels : Set L} (hp : CommonPrefix orderX orderY labels)
    {c x y : L → ℤ} (hx : x ∈ H) (hy : y ∈ H)
    (hcx : InInterval H orderX c x) (hcy : InInterval H orderY c y) :
    ∀ i ∈ labels, x i = y i := by
  suffices h : ∀ n : ℕ, ∀ i ∈ labels, orderX i = n → x i = y i by
    exact fun i hi => h _ i hi rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi hn
    let fixed : Set L := {j | orderX j < orderX i}
    have hx' : x ∈ slice H fixed x := ⟨hx, fun _ _ => rfl⟩
    have hy' : y ∈ slice H fixed x := ⟨hy, fun j hj =>
      (ih _ (hn ▸ hj) j (hp.closed hi hj) rfl).symm⟩
    apply eq_coordinate_of_distance_eq (c := c)
    intro t
    have hex' := symmetricExchange_slice hex fixed x
    have hminX := isNearest_of_mem_interval hex' hx'
      (mem_interval_slice_update t hx' hcx fun _ hj => hj)
    have hminY := isNearest_of_mem_interval hex' hy'
      (mem_interval_slice_update t hy' hcy fun j hj => (hp.agrees hi j).2 hj)
    exact le_antisymm (hminX.2 _ hy') (hminY.2 _ hx')

/-- Nearest points never lie on strictly opposite sides of the target in one coordinate. -/
private theorem nearest_no_opposite_sides {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {c x y : L → ℤ} (hx : IsNearest H c x) (hy : IsNearest H c y) {i : L}
    (hxi : x i < c i) (hyi : c i < y i) : False := by
  have hi := hxi.trans hyi
  obtain ⟨j, hj, hy', hx'⟩ := hex hy.1 hx.1 hi
  have hij : i ≠ j := by rintro rfl; omega
  have hcostY := hy.2 _ hy'
  have hcostX := hx.2 _ hx'
  have hstepY := distance_transfer hij c y
  have hstepX := distance_transfer hij.symm c x
  rw [abs_of_nonneg (by omega : 0 ≤ y i - 1 - c i),
    abs_of_nonneg (by omega : 0 ≤ y i - c i)] at hstepY
  rw [abs_of_nonpos (by omega : x i + 1 - c i ≤ 0),
    abs_of_nonpos (by omega : x i - c i ≤ 0)] at hstepX
  have hstepJ := abs_step_le (c := c j) hj
  omega

/-- Enumerate each label once by increasing rank, allowing gaps in the ranks. -/
@[expose] public def orderedLabels (order : L ↪ ℕ) : List L :=
  letI := LinearOrder.lift' order order.injective
  Finset.univ.sort

omit [DecidableEq L] in
private theorem mem_orderedLabels (order : L ↪ ℕ) (i : L) : i ∈ orderedLabels order := by
  unfold orderedLabels
  exact (Finset.mem_sort _).2 (Finset.mem_univ i)

omit [DecidableEq L] in
private theorem orderedLabels_pairwise (order : L ↪ ℕ) :
    (orderedLabels order).Pairwise (fun i j => order i < order j) := by
  let _ : LinearOrder L := LinearOrder.lift' order order.injective
  unfold orderedLabels
  exact (Finset.sortedLT_sort (Finset.univ : Finset L)).pairwise

omit [Fintype L] [DecidableEq L] in
private theorem mem_takeWhile_rank_iff {order : L ↪ ℕ} {n : ℕ} {l : List L}
    (hs : l.Pairwise (fun i j => order i < order j)) {g : L} :
    g ∈ l.takeWhile (fun i => decide (order i ≤ n)) ↔ g ∈ l ∧ order g ≤ n := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hlt, hs⟩ := List.pairwise_cons.mp hs
    by_cases hi : order i ≤ n
    · rw [List.takeWhile_cons_of_pos (p := fun j => decide (order j ≤ n))
        (decide_eq_true hi)]
      simp only [List.mem_cons, ih hs]
      constructor
      · rintro (rfl | ⟨hm, hg⟩)
        · exact ⟨Or.inl rfl, hi⟩
        · exact ⟨Or.inr hm, hg⟩
      · rintro ⟨rfl | hm, hg⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hg⟩
    · rw [List.takeWhile_cons_of_neg (by simpa using hi)]
      simp only [List.not_mem_nil, false_iff, List.mem_cons]
      rintro ⟨rfl | hm, hg⟩
      · exact hi hg
      · exact hi ((hlt _ hm).le.trans hg)

omit [DecidableEq L] in
private theorem orderedLabels_split_of_rank_agreement {orderX orderY : L ↪ ℕ} {n : ℕ}
    (hmem : ∀ g, orderX g ≤ n ↔ orderY g ≤ n)
    (hrank : ∀ g, orderX g ≤ n → orderX g = orderY g) :
    ∃ pre tailX tailY : List L,
      orderedLabels orderX = pre ++ tailX ∧ orderedLabels orderY = pre ++ tailY ∧
      ∀ g, g ∈ pre ↔ orderX g ≤ n := by
  let pX := fun g => decide (orderX g ≤ n)
  let pY := fun g => decide (orderY g ≤ n)
  let preX := (orderedLabels orderX).takeWhile pX
  let preY := (orderedLabels orderY).takeWhile pY
  have hX (g : L) : g ∈ preX ↔ orderX g ≤ n :=
    (mem_takeWhile_rank_iff (orderedLabels_pairwise orderX)).trans
      (and_iff_right (mem_orderedLabels orderX g))
  have hY (g : L) : g ∈ preY ↔ orderY g ≤ n :=
    (mem_takeWhile_rank_iff (orderedLabels_pairwise orderY)).trans
      (and_iff_right (mem_orderedLabels orderY g))
  have hpx := (orderedLabels_pairwise orderX).sublist (List.takeWhile_sublist pX)
  have hpy : preY.Pairwise (fun i j => orderX i < orderX j) := by
    refine ((orderedLabels_pairwise orderY).sublist (List.takeWhile_sublist pY)).imp_of_mem ?_
    intro i j hi hj hlt
    rwa [hrank i ((hmem i).mpr ((hY i).mp hi)), hrank j ((hmem j).mpr ((hY j).mp hj))]
  let _ : LinearOrder L := LinearOrder.lift' orderX orderX.injective
  have heq : preX = preY := List.Pairwise.eq_of_mem_iff (r := (· < ·))
    hpx hpy (fun g => (hX g).trans ((hmem g).trans (hY g).symm))
  refine ⟨preX, (orderedLabels orderX).dropWhile pX, (orderedLabels orderY).dropWhile pY,
    List.takeWhile_append_dropWhile.symm, ?_, hX⟩
  rw [heq]
  exact List.takeWhile_append_dropWhile.symm

omit [DecidableEq L] in
private theorem rank_lt_of_mem_prefix {order : L ↪ ℕ} {pre tail : List L}
    (hsplit : orderedLabels order = pre ++ tail) {i j : L}
    (hi : i ∈ pre) (hj : j ∈ tail) : order i < order j := by
  have hs := orderedLabels_pairwise order
  rw [hsplit, List.pairwise_append] at hs
  exact hs.2.2 i hi j hj

omit [DecidableEq L] in
private theorem rank_lt_of_mem_before {order : L ↪ ℕ} {pre tail : List L} {f a : L}
    (hsplit : orderedLabels order = pre ++ f :: tail) (ha : a ∈ pre) :
    order a < order f :=
  rank_lt_of_mem_prefix hsplit ha List.mem_cons_self

/-- At the first differing decision, the common list includes its label. If both
changed labels follow it, that label can replace either endpoint of the transfer. -/
private def PrefixTransfer (H : Set (L → ℤ)) (order : (L → ℤ) → L ↪ ℕ) : Prop :=
  ∀ ⦃x p q⦄, x ∈ H → p ≠ q → transfer x p q ∈ H →
    ∃ (pre tailX tailY : List L) (g : L),
      orderedLabels (order x) = pre ++ tailX ∧
      orderedLabels (order (transfer x p q)) = pre ++ tailY ∧ g ∈ pre ∧
      (p ∉ pre → q ∉ pre → transfer x p g ∈ H ∧ transfer x g q ∈ H)

private theorem nearest_transfer_toward {H : Set (L → ℤ)} {c x : L → ℤ} {p q : L}
    (hx : IsNearest H c x) (hne : p ≠ q) (hm : transfer x p q ∈ H)
    (ht : c p < x p ∨ x q < c q) : IsNearest H c (transfer x p q) := by
  have hcost := distance_transfer hne c x
  simp only [abs_eq_max_neg] at hcost
  have hle := hx.2 _ hm
  exact ⟨hm, fun y hy => by have := hx.2 y hy; omega⟩

private noncomputable def signedValue (H : Set (L → ℤ)) (c x : L → ℤ) (i : L) : ℤ :=
  open Classical in
  if ∃ y, IsNearest H c y ∧ y i < c i then -x i else x i

private noncomputable def signedList (H : Set (L → ℤ)) (order : (L → ℤ) → L ↪ ℕ)
    (c x : L → ℤ) : List ℤ :=
  (orderedLabels (order x)).map (signedValue H c x)

omit [DecidableEq L] in
/-- If the earlier endpoint is in the common prefix, its signed improvement
decides the lexicographic comparison. -/
private theorem signedList_lt_of_prefix {H : Set (L → ℤ)}
    {order : (L → ℤ) → L ↪ ℕ} {c x y : L → ℤ} {f e : L}
    {pre tailX tailY : List L}
    (hx : orderedLabels (order x) = pre ++ tailX)
    (hy : orderedLabels (order y) = pre ++ tailY)
    (hf : f ∈ pre) (he : order x f < order x e)
    (hunchanged : ∀ i, i ≠ f → i ≠ e → x i = y i)
    (hbetter : signedValue H c x f < signedValue H c y f) :
    signedList H order c x < signedList H order c y := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hf
  rw [List.append_assoc, List.cons_append] at hx hy
  have hmap : before.map (signedValue H c x) = before.map (signedValue H c y) := by
    apply List.map_congr_left
    intro i hi
    have hif := rank_lt_of_mem_before hx hi
    have heq := hunchanged i
      (fun h => (lt_irrefl _ : ¬ order x f < order x f) (h ▸ hif))
      (fun h => lt_asymm (h ▸ hif) he)
    simp only [signedValue, heq]
  unfold signedList
  rw [hx, hy, List.map_append, List.map_append, hmap, List.map_cons, List.map_cons]
  exact (List.Lex.rel hbetter).append_left _ _

private theorem exists_signedList_increase {H : Set (L → ℤ)} (hex : SymmetricExchange H)
    {order : (L → ℤ) → L ↪ ℕ} (hp : PrefixTransfer H order) {c x : L → ℤ}
    (hx : IsNearest H c x) (hfail : ¬ InInterval H (order x) c x) :
    ∃ y, IsNearest H c y ∧ signedList H order c x < signedList H order c y := by
  classical
  unfold InInterval at hfail
  push +distrib Not at hfail
  obtain ⟨e, hfail⟩ := hfail
  rcases hfail with ⟨he, f₀, hf₀, hm₀⟩ | ⟨he, f₀, hf₀, hm₀⟩
  · let partners := Finset.univ.filter (fun f => order x f < order x e ∧ transfer x e f ∈ H)
    obtain ⟨f, hf, hmin⟩ := partners.exists_min_image (order x) ⟨f₀, by
      simp [partners, hf₀, hm₀]⟩
    have ⟨hfe, hm⟩ := (Finset.mem_filter.mp hf).2
    have hne : e ≠ f := fun h => (lt_irrefl (order x f)) (h ▸ hfe)
    have hy := nearest_transfer_toward hx hne hm (Or.inl he)
    obtain ⟨pre, tailX, tailY, g, hpreX, hpreY, hg, hmove⟩ := hp hx.1 hne hm
    have hfp : f ∈ pre := by
      by_contra hfout
      have hft : f ∈ tailX :=
        (List.mem_append.mp (hpreX ▸ mem_orderedLabels (order x) f)).resolve_left hfout
      have hfg := rank_lt_of_mem_prefix hpreX hg hft
      have heout : e ∉ pre := fun hep =>
        lt_asymm (rank_lt_of_mem_prefix hpreX hep hft) hfe
      exact (not_le_of_gt hfg) (hmin g (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hfg.trans hfe, (hmove heout hfout).1⟩))
    have hvalue : transfer x e f f = x f + 1 := by simp [transfer, hne.symm]
    have hside : c f < transfer x e f f := by
      have hn := not_lt_of_ge (hx.2 _ hm)
      rw [transfer_improves_iff hne] at hn
      have := not_and.mp hn he
      omega
    have hsign : ¬ ∃ y, IsNearest H c y ∧ y f < c f := by
      rintro ⟨y, hy', hlt⟩
      exact nearest_no_opposite_sides hex hy' hy hlt hside
    refine ⟨_, hy, signedList_lt_of_prefix hpreX hpreY hfp hfe ?_ ?_⟩
    · intro i hif hie
      simp [transfer, hif, hie]
    · simp [signedValue, hsign, hvalue]
  · let partners := Finset.univ.filter (fun f => order x f < order x e ∧ transfer x f e ∈ H)
    obtain ⟨f, hf, hmin⟩ := partners.exists_min_image (order x) ⟨f₀, by
      simp [partners, hf₀, hm₀]⟩
    have ⟨hfe, hm⟩ := (Finset.mem_filter.mp hf).2
    have hne : f ≠ e := fun h => (lt_irrefl (order x e)) (h ▸ hfe)
    have hy := nearest_transfer_toward hx hne hm (Or.inr he)
    obtain ⟨pre, tailX, tailY, g, hpreX, hpreY, hg, hmove⟩ := hp hx.1 hne hm
    have hfp : f ∈ pre := by
      by_contra hfout
      have hft : f ∈ tailX :=
        (List.mem_append.mp (hpreX ▸ mem_orderedLabels (order x) f)).resolve_left hfout
      have hfg := rank_lt_of_mem_prefix hpreX hg hft
      have heout : e ∉ pre := fun hep =>
        lt_asymm (rank_lt_of_mem_prefix hpreX hep hft) hfe
      exact (not_le_of_gt hfg) (hmin g (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hfg.trans hfe, (hmove hfout heout).2⟩))
    have hvalue : transfer x f e f = x f - 1 := by simp [transfer, hne]
    have hside : transfer x f e f < c f := by
      have hn := not_lt_of_ge (hx.2 _ hm)
      rw [transfer_improves_iff hne] at hn
      have : ¬ c f < x f := fun hf => hn ⟨hf, he⟩
      omega
    have hsign : ∃ y, IsNearest H c y ∧ y f < c f := ⟨_, hy, hside⟩
    refine ⟨_, hy, signedList_lt_of_prefix hpreX hpreY hfp hfe ?_ ?_⟩
    · intro i hif hie
      simp [transfer, hif, hie]
    · simp [signedValue, hsign, hvalue]

/-- Every integer target belongs to an interval of a nearest member of a finite
symmetric-exchange family with the common-prefix transfer property. -/
private theorem exists_nearest_mem_interval {H : Set (L → ℤ)} (hfin : H.Finite)
    (hne : H.Nonempty) (hex : SymmetricExchange H) {order : (L → ℤ) → L ↪ ℕ}
    (hp : PrefixTransfer H order) (c : L → ℤ) :
    ∃ x, IsNearest H c x ∧ InInterval H (order x) c x := by
  classical
  obtain ⟨x₀, hx₀, hmin⟩ := hfin.toFinset.exists_min_image (distance c)
    (by simpa using hne)
  have hx₀' : IsNearest H c x₀ := ⟨hfin.mem_toFinset.mp hx₀,
    fun y hy => hmin y (hfin.mem_toFinset.mpr hy)⟩
  let nearest := hfin.toFinset.filter (IsNearest H c)
  have hmem (x : L → ℤ) : x ∈ nearest ↔ IsNearest H c x := by
    simp [nearest, and_iff_right_of_imp fun h : IsNearest H c x => h.1]
  obtain ⟨x, hx, hmax⟩ := nearest.exists_max_image (signedList H order c)
    ⟨x₀, (hmem x₀).2 hx₀'⟩
  refine ⟨x, (hmem x).1 hx, ?_⟩
  by_contra hfail
  obtain ⟨y, hy, hlt⟩ := exists_signedList_increase hex hp ((hmem x).1 hx) hfail
  exact (not_lt_of_ge (hmax y ((hmem y).2 hy))) hlt

omit [Fintype L] in
private theorem existsUnique_mem_interval_fixed_order [Finite L] {H : Set (L → ℤ)} (hfin : H.Finite)
    (hne : H.Nonempty) (hex : SymmetricExchange H) (order : L ↪ ℕ) (c : L → ℤ) :
    ∃! x, x ∈ H ∧ InInterval H order c x := by
  let _ := Fintype.ofFinite L
  have hp : PrefixTransfer H (fun _ => order) := by
    intro x p q _ _ _
    exact ⟨orderedLabels order, [], [], p, (List.append_nil _).symm,
      (List.append_nil _).symm, mem_orderedLabels order p,
      fun h _ => (h (mem_orderedLabels order p)).elim⟩
  obtain ⟨x, hx, hcx⟩ := exists_nearest_mem_interval hfin hne hex hp c
  refine ⟨x, ⟨hx.1, hcx⟩, fun y hy => funext fun g => ?_⟩
  have hpre : CommonPrefix order order Set.univ := by
    constructor
    · intro i j hi hj
      exact Set.mem_univ j
    · intro i hi j
      rfl
  exact eq_on_common_prefix hex hpre hy.1 hx.1 hy.2 hcx g (Set.mem_univ g)

#print axioms exists_nearest_mem_interval

private theorem intervals_disjoint_of_prefix_transfer {H : Set (L → ℤ)}
    (hex : SymmetricExchange H) {orderX orderY : L ↪ ℕ}
    {labels : Set L} (hp : CommonPrefix orderX orderY labels)
    {x y : L → ℤ} (hx : x ∈ H) (hy : y ∈ H) {g j : L}
    (hg : g ∈ labels) (hgt : y j < x j)
    (hx' : transfer x j g ∈ H) (hy' : transfer y g j ∈ H) :
    Disjoint {c | InInterval H orderX c x} {c | InInterval H orderY c y} := by
  refine Set.disjoint_left.mpr fun c hcx hcy => ?_
  have hj : j ∉ labels := fun hm =>
    (ne_of_gt hgt) (eq_on_common_prefix hex hp hx hy hcx hcy j hm)
  have earlier (order : L ↪ ℕ) (hpred : order j < order g → j ∈ labels) :
      order g < order j := by
    by_contra! h
    rcases h.lt_or_eq with hlt | heq
    · exact hj (hpred hlt)
    · exact hj (order.injective heq ▸ hg)
  have hox := earlier orderX (hp.closed hg)
  have hoy := earlier orderY (fun h => hp.closed hg ((hp.agrees hg j).2 h))
  have hl : x j ≤ c j := le_of_not_gt fun hc => (hcx j).1 hc g hox hx'
  have hr : c j ≤ y j := le_of_not_gt fun hc => (hcy j).2 hc g hoy hy'
  omega

section Incidence

open SimpleGraph
open D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerActivities
open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange

variable {E W : Type*}

public abbrev SpanningTree (I : Set (E × W)) (B : Finset (Sym2 (E ⊕ W))) : Prop :=
  (B : Set (Sym2 (E ⊕ W))) ⊆ (incidenceGraph I).edgeSet ∧
    (fromEdgeSet (B : Set (Sym2 (E ⊕ W)))).IsTree

@[expose] public noncomputable def hypertreeVector (B : Finset (Sym2 (E ⊕ W))) (e : E) : ℤ :=
  emeraldDegree B e - 1

@[expose] public def hypertrees (I : Set (E × W)) : Set (E → ℤ) :=
  {x | ∃ B, SpanningTree I B ∧ hypertreeVector B = x}

private theorem hypertreeVector_transfer [DecidableEq E]
    {B C : Finset (Sym2 (E ⊕ W))} {i j : E}
    (h : emeraldDegree C = transfer (emeraldDegree B) i j) :
    hypertreeVector C = transfer (hypertreeVector B) i j := by
  funext e
  simp only [hypertreeVector, h, transfer]
  omega

private theorem hypertrees_symmetricExchange [Fintype E] [Finite W] [DecidableEq E]
    {I : Set (E × W)} (hc : (incidenceGraph I).Connected) (fallback : E) :
    SymmetricExchange (hypertrees I) := by
  let M := graphicMatroid (incidenceGraph I) hc
  let p := emeraldLabel (W := W) fallback
  have hbase {B} (hB : SpanningTree I B) :
      IsIntegralBase (partitionRank M p) (emeraldDegree B) := by
    rw [← groupedCount_eq_emeraldDegree fallback hB.1]
    exact groupedCount_isIntegralBase M p B ((graphicMatroid_isBase hc B).2 hB)
  have realize {z} (hz : IsIntegralBase (partitionRank M p) z) :
      ∃ B, SpanningTree I B ∧ emeraldDegree B = z := by
    obtain ⟨B, hB, hcount⟩ := exists_base_groupedCount M p hz
    have hs := (graphicMatroid_isBase hc B).1 hB
    rw [groupedCount_eq_emeraldDegree fallback hs.1] at hcount
    exact ⟨B, hs, hcount⟩
  rintro x y ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩ i hi
  have hi' : emeraldDegree C i < emeraldDegree B i := by
    simpa [hypertreeVector] using hi
  obtain ⟨j, hj, hB', hC'⟩ := symmetric_exchange (partitionRank_isRank M p)
    (hbase hB) (hbase hC) hi'
  obtain ⟨B', hB't, hB'd⟩ := realize hB'
  obtain ⟨C', hC't, hC'd⟩ := realize hC'
  exact ⟨j, by simpa [hypertreeVector] using hj,
    ⟨B', hB't, hypertreeVector_transfer hB'd⟩,
    ⟨C', hC't, hypertreeVector_transfer hC'd⟩⟩

/-- The fixed-order hypertree intervals partition the integer lattice of emerald coordinates. -/
public theorem hypertrees_fixed_order_partition [Finite E] [Finite W] [DecidableEq E]
    {I : Set (E × W)} (hc : (incidenceGraph I).Connected) (order : E ↪ ℕ) (c : E → ℤ) :
    ∃! x, x ∈ hypertrees I ∧ InInterval (hypertrees I) order c x := by
  classical
  obtain ⟨T, hsub, htree⟩ := hc.exists_isTree_le
  let _ := Fintype.ofFinite T.edgeSet
  have hne : (hypertrees I).Nonempty := by
    refine ⟨_, T.edgeFinset, ⟨?_, ?_⟩, rfl⟩
    · rw [coe_edgeFinset]
      exact edgeSet_mono hsub
    · simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using htree
  have hfin : (hypertrees I).Finite := (Set.finite_range (hypertreeVector (W := W))).subset <| by
    intro x hx
    obtain ⟨B, _, hB⟩ := hx
    exact ⟨B, hB⟩
  let _ := Fintype.ofFinite E
  apply existsUnique_mem_interval_fixed_order hfin hne _ order c
  intro x y hx hy i hi
  exact hypertrees_symmetricExchange hc i hx hy hi

/-- At a skipped or forced incidence of adjacent hypertrees, the emerald label
can replace either endpoint of the transfer. The two moves are realized in the
remaining incidence graph. -/
private theorem hypertree_adjacent_transfers_of_forced_incidence
    [Finite E] [Finite W] [DecidableEq E] {R : Set (E × W)}
    {B C : Finset (Sym2 (E ⊕ W))} (hB : SpanningTree R B) (hC : SpanningTree R C)
    {p q g : E} {v : W}
    (hadj : hypertreeVector C = transfer (hypertreeVector B) p q)
    (hdecision : (s(Sum.inl g, Sum.inr v) ∉ B ∧
      ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree C →
        s(Sum.inl g, Sum.inr v) ∈ D) ∨
      (s(Sum.inl g, Sum.inr v) ∉ C ∧
        ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree B →
          s(Sum.inl g, Sum.inr v) ∈ D)) :
    transfer (hypertreeVector B) p g ∈ hypertrees R ∧
      transfer (hypertreeVector B) g q ∈ hypertrees R := by
  classical
  have hR := hB.2.connected.mono
    ((incidenceGraph R).fromEdgeSet_le.mpr (Set.sdiff_subset.trans hB.1))
  have forward {H K : Finset (Sym2 (E ⊕ W))} (hH : SpanningTree R H) (hK : SpanningTree R K)
      {i j : E} (hstep : hypertreeVector K = transfer (hypertreeVector H) i j)
      (hmiss : s(Sum.inl g, Sum.inr v) ∉ H)
      (hforced : ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree K →
        s(Sum.inl g, Sum.inr v) ∈ D) :
      transfer (hypertreeVector H) i g ∈ hypertrees R ∧
        transfer (hypertreeVector K) g i ∈ hypertrees R := by
    obtain ⟨k, _, hk, H', K', hH'sub, hH'tree, hK'sub, hK'tree, _, _, hH'deg, hK'deg⟩ :=
      reciprocal_transfer_of_forced_incidence hR hH hK hmiss (hforced K hK rfl)
        (fun D hsub ht => hforced D ⟨hsub, ht⟩)
    have hki : k = i := by
      by_contra hne
      have hlt : hypertreeVector K k < hypertreeVector H k := by
        simpa [hypertreeVector] using hk
      rw [hstep, transfer] at hlt
      simp only [hne, ite_false, sub_zero] at hlt
      split at hlt <;> omega
    subst k
    exact ⟨⟨H', ⟨hH'sub, hH'tree⟩, hypertreeVector_transfer hH'deg⟩,
      ⟨K', ⟨hK'sub, hK'tree⟩, hypertreeVector_transfer hK'deg⟩⟩
  rcases hdecision with ⟨hsB, hforced⟩ | ⟨hsC, hforced⟩
  · obtain ⟨hp, hq⟩ := forward hB hC hadj hsB hforced
    refine ⟨hp, ?_⟩
    have heq : transfer (hypertreeVector C) g p = transfer (hypertreeVector B) g q := by
      rw [hadj]
      funext e
      simp only [transfer]
      omega
    exact heq ▸ hq
  · have hrev : hypertreeVector B = transfer (hypertreeVector C) q p := by
      funext e
      rw [hadj]
      simp only [transfer]
      omega
    obtain ⟨hp, hq⟩ := forward hC hB hrev hsC hforced
    refine ⟨?_, hq⟩
    have heq : transfer (hypertreeVector C) q g = transfer (hypertreeVector B) p g := by
      rw [hadj]
      funext e
      simp only [transfer]
      omega
    exact heq ▸ hp

#print axioms hypertree_adjacent_transfers_of_forced_incidence

/-- Two spanning realizations in the remaining incidence graph have disjoint ambient
activity intervals if their common prefix contains the label of a skipped/forced incidence. -/
private theorem hypertree_intervals_disjoint_of_forced_incidence
    [Fintype E] [Finite W] [DecidableEq E] {I R : Set (E × W)} (hRI : R ⊆ I)
    (hR : (incidenceGraph R).Connected) {B C : Finset (Sym2 (E ⊕ W))}
    (hB : SpanningTree R B) (hC : SpanningTree R C)
    {g : E} {v : W} (hsB : s(Sum.inl g, Sum.inr v) ∉ B)
    (hsC : s(Sum.inl g, Sum.inr v) ∈ C)
    (hforced : ∀ D, SpanningTree R D → emeraldDegree D = emeraldDegree C →
      s(Sum.inl g, Sum.inr v) ∈ D)
    {orderB orderC : E ↪ ℕ} {labels : Set E}
    (hp : CommonPrefix orderB orderC labels) (hg : g ∈ labels) :
    Disjoint {c | InInterval (hypertrees I) orderB c (hypertreeVector B)}
      {c | InInterval (hypertrees I) orderC c (hypertreeVector C)} := by
  have hle : incidenceGraph R ≤ incidenceGraph I := by
    intro a b hab
    cases a <;> cases b
    · exact hab
    · exact hRI hab
    · exact hRI hab
    · exact hab
  have liftTree {D} (hD : SpanningTree R D) : SpanningTree I D :=
    ⟨hD.1.trans (edgeSet_mono hle), hD.2⟩
  obtain ⟨j, _, hj, B', C', hB'sub, hB't, hC'sub, hC't, _, _, hB'd, hC'd⟩ :=
    reciprocal_transfer_of_forced_incidence hR hB hC hsB hsC
      (fun D hsub ht => hforced D ⟨hsub, ht⟩)
  apply intervals_disjoint_of_prefix_transfer (hypertrees_symmetricExchange (hR.mono hle) g)
    hp ⟨B, liftTree hB, rfl⟩ ⟨C, liftTree hC, rfl⟩ hg
    (show hypertreeVector C j < hypertreeVector B j by simpa [hypertreeVector] using hj)
  · exact ⟨B', liftTree ⟨hB'sub, hB't⟩, hypertreeVector_transfer hB'd⟩
  · exact ⟨C', liftTree ⟨hC'sub, hC't⟩, hypertreeVector_transfer hC'd⟩

end Incidence

section Ribbon

open SimpleGraph VioletJaegerActivities VioletJaegerTour
open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange (groupedCount)

variable {I V E : Type*} (R : Ribbon I V E)

/-- The concrete incidence relation selected by a ribbon incidence finset. -/
@[expose] public def incidencePairs (T : Finset I) : Set (E × V) :=
  (fun i => (R.emerald i, R.violet i)) '' (T : Set I)

/-- Swapping the colors identifies the ribbon and concrete incidence graphs. -/
@[expose] public def incidenceGraphIso (T : Finset I) :
    R.graph T ≃g incidenceGraph (incidencePairs R T) where
  toEquiv := Equiv.sumComm V E
  map_rel_iff' := by
    rintro (v | e) (w | f) <;>
      simp [Equiv.sumComm, Ribbon.graph, fromEdgeSet_adj, incidenceGraph, incidencePairs,
        Set.mem_image, and_comm]

/-- A ribbon incidence determines its unordered edge in the concrete graph. -/
@[expose] public def incidenceEdge
    (hinj : Function.Injective (fun i => (R.violet i, R.emerald i))) :
    I ↪ Sym2 (E ⊕ V) where
  toFun i := s(Sum.inl (R.emerald i), Sum.inr (R.violet i))
  inj' i j h := by
    obtain ⟨he, hv⟩ : R.emerald i = R.emerald j ∧ R.violet i = R.violet j := by
      simpa [Sym2.eq_iff] using h
    exact hinj (Prod.ext hv he)

variable {R} (hinj : Function.Injective (fun i => (R.violet i, R.emerald i)))

/-- The edge set of the concrete graph consists exactly of the mapped incidences. -/
public theorem edgeSet_incidencePairs (T : Finset I) :
    (incidenceGraph (incidencePairs R T)).edgeSet =
      ↑(T.map (incidenceEdge R hinj)) := by
  ext edge
  induction edge using Sym2.ind with
  | h a b =>
    simp only [mem_edgeSet, Finset.mem_coe, Finset.mem_map]
    change (incidenceGraph (incidencePairs R T)).Adj a b ↔
      ∃ i ∈ T, s(Sum.inl (R.emerald i), Sum.inr (R.violet i)) = s(a, b)
    cases a <;> cases b <;> simp [incidenceGraph, incidencePairs, and_comm]

/-- The graph recovered from the mapped finset is the concrete incidence graph. -/
public theorem fromEdgeSet_map_incidenceEdge (T : Finset I) :
    fromEdgeSet (↑(T.map (incidenceEdge R hinj)) : Set (Sym2 (E ⊕ V))) =
      incidenceGraph (incidencePairs R T) := by
  rw [← edgeSet_incidencePairs hinj, fromEdgeSet_edgeSet]

/-- Mapping incidences preserves and reflects spanning trees in any ambient selection. -/
public theorem spanningTree_map_incidenceEdge_iff {A T : Finset I} :
    SpanningTree (incidencePairs R A) (T.map (incidenceEdge R hinj)) ↔
      T ⊆ A ∧ (R.graph T).IsTree := by
  rw [SpanningTree, edgeSet_incidencePairs hinj, fromEdgeSet_map_incidenceEdge hinj,
    ← (incidenceGraphIso R T).isTree_iff]
  exact and_congr_left' (Finset.coe_subset.trans Finset.map_subset_map)

/-- Pull back a concrete edge finset inside the selected ambient incidences. -/
@[expose] public noncomputable def incidencePreimage (A : Finset I)
    (B : Finset (Sym2 (E ⊕ V))) : Finset I := by
  classical
  exact A.filter fun i => incidenceEdge R hinj i ∈ B

private theorem incidencePreimage_subset (A : Finset I) (B : Finset (Sym2 (E ⊕ V))) :
    incidencePreimage hinj A B ⊆ A := by
  classical
  exact Finset.filter_subset _ _

/-- Pullback recovers a selection contained in the ambient incidences. -/
public theorem incidencePreimage_map {A T : Finset I} (hT : T ⊆ A) :
    incidencePreimage hinj A (T.map (incidenceEdge R hinj)) = T := by
  classical
  ext i
  simp [incidencePreimage, and_iff_right_of_imp (fun hi => hT hi)]

/-- Every edge finset in the concrete graph has its own incidence selection. -/
public theorem map_incidencePreimage {A : Finset I} {B : Finset (Sym2 (E ⊕ V))}
    (hB : (B : Set (Sym2 (E ⊕ V))) ⊆ (incidenceGraph (incidencePairs R A)).edgeSet) :
    (incidencePreimage hinj A B).map (incidenceEdge R hinj) = B := by
  classical
  rw [edgeSet_incidencePairs hinj] at hB
  ext edge
  constructor
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    exact (Finset.mem_filter.mp hi).2
  · intro he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (hB he)
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, rfl⟩

/-- A concrete subgraph has a unique incidence selection in the ambient ribbon. -/
public theorem existsUnique_incidenceSelection {A : Finset I} {B : Finset (Sym2 (E ⊕ V))}
    (hB : (B : Set (Sym2 (E ⊕ V))) ⊆ (incidenceGraph (incidencePairs R A)).edgeSet) :
    ∃! T : Finset I, T ⊆ A ∧ T.map (incidenceEdge R hinj) = B := by
  refine ⟨incidencePreimage hinj A B, ⟨incidencePreimage_subset hinj A B,
    map_incidencePreimage hinj hB⟩, ?_⟩
  rintro T ⟨hT, rfl⟩
  exact (incidencePreimage_map hinj hT).symm

include hinj in
/-- Every graph on the ambient vertices below the incidence graph is uniquely selected
by a ribbon incidence finset. The ambient selection can be the remaining incidences. -/
public theorem existsUnique_incidenceSubgraph {A : Finset I} {G : SimpleGraph (E ⊕ V)}
    (hG : G ≤ incidenceGraph (incidencePairs R A)) :
    ∃! T : Finset I, T ⊆ A ∧ incidenceGraph (incidencePairs R T) = G := by
  have hsub := edgeSet_mono hG
  have hfin : G.edgeSet.Finite := ((A.map (incidenceEdge R hinj)).finite_toSet).subset
    (hsub.trans (edgeSet_incidencePairs hinj A).le)
  obtain ⟨T, ⟨hTA, hT⟩, huniq⟩ := existsUnique_incidenceSelection hinj
    (show (hfin.toFinset : Set (Sym2 (E ⊕ V))) ⊆ _ by simpa only [hfin.coe_toFinset])
  refine ⟨T, ⟨hTA, ?_⟩, ?_⟩
  · rw [← fromEdgeSet_map_incidenceEdge hinj, hT, hfin.coe_toFinset, fromEdgeSet_edgeSet]
  · rintro U ⟨hUA, hU⟩
    refine huniq U ⟨hUA, Finset.coe_injective ?_⟩
    rw [← edgeSet_incidencePairs hinj, hU, hfin.coe_toFinset]

/-- The degree vector counts exactly the selected incidences at each emerald vertex. -/
public theorem emeraldDegree_map_incidenceEdge [DecidableEq E] (T : Finset I) (g : E) :
    emeraldDegree (T.map (incidenceEdge R hinj)) g = groupedCount R.emerald T g := by
  have hsub : (↑(T.map (incidenceEdge R hinj)) : Set (Sym2 (E ⊕ V))) ⊆
      (incidenceGraph (incidencePairs R T)).edgeSet := (edgeSet_incidencePairs hinj T).ge
  rw [← groupedCount_eq_emeraldDegree g hsub]
  rw [groupedCount, Finset.filter_map, Finset.card_map]
  rfl

/-- The same incidence count, shifted by one, gives the concrete hypertree coordinate. -/
public theorem hypertreeVector_map_incidenceEdge [DecidableEq E] (T : Finset I) (g : E) :
    hypertreeVector (T.map (incidenceEdge R hinj)) g = groupedCount R.emerald T g - 1 := by
  rw [hypertreeVector, emeraldDegree_map_incidenceEdge hinj]

include hinj in
/-- The degree fiber over a concrete hypertree vector is exactly the ribbon spanning-tree fiber. -/
public theorem mem_hypertrees_iff_exists_incidenceTree [DecidableEq E]
    {A : Finset I} {x : E → ℤ} :
    x ∈ hypertrees (incidencePairs R A) ↔
      ∃ T : Finset I, T ⊆ A ∧ (R.graph T).IsTree ∧
        ∀ g, groupedCount R.emerald T g - 1 = x g := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    obtain ⟨T, ⟨_, rfl⟩, _⟩ := existsUnique_incidenceSelection hinj hB.1
    obtain ⟨hTA, htree⟩ := (spanningTree_map_incidenceEdge_iff hinj).mp hB
    exact ⟨T, hTA, htree, fun g => (hypertreeVector_map_incidenceEdge hinj T g).symm⟩
  · rintro ⟨T, hTA, htree, hx⟩
    exact ⟨_, (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hTA, htree⟩,
      funext fun g => (hypertreeVector_map_incidenceEdge hinj T g).trans (hx g)⟩

/-- Tours reading the same darts through time `n` have the same ordered first-label prefix.
The common prefix includes the label read at `n`. -/
public theorem firstLabelOrder_ordered_prefix [DecidableEq I] [Fintype E]
    {T U : Finset I} {base : Dart I} {n : ℕ}
    (hT : ∀ g, ∃ k, R.label T base k = g) (hU : ∀ g, ∃ k, R.label U base k = g)
    (hp : ∀ k ≤ n, R.visit T base k = R.visit U base k) :
    let orderT := R.firstLabelOrder T base hT
    let orderU := R.firstLabelOrder U base hU
    ∃ pre tailT tailU : List E,
      orderedLabels orderT = pre ++ tailT ∧ orderedLabels orderU = pre ++ tailU ∧
      R.label T base n ∈ pre ∧ CommonPrefix orderT orderU {g | g ∈ pre} := by
  dsimp only
  obtain ⟨hmem, hrank, hlabel⟩ := R.firstLabelOrder_prefix hT hU hp
  obtain ⟨pre, tailT, tailU, hpreT, hpreU, hpre⟩ :=
    orderedLabels_split_of_rank_agreement hmem hrank
  refine ⟨pre, tailT, tailU, hpreT, hpreU, (hpre _).mpr hlabel, ⟨?_, ?_⟩⟩
  · intro i j hi hj
    exact (hpre j).mpr (hj.le.trans ((hpre i).mp hi))
  · intro i hi j
    have hiT := (hpre i).mp hi
    have hiU := (hmem i).mp hiT
    constructor
    · intro hj
      rwa [← hrank i hiT, ← hrank j (hj.le.trans hiT)]
    · intro hj
      rwa [hrank i hiT, hrank j ((hmem j).mpr (hj.le.trans hiU))]

private theorem concrete_forced_incidence [DecidableEq E]
    {S T : Finset I} {e : I}
    (hforce : ∀ D : Finset I, D ⊆ S → (R.graph D).IsTree →
      groupedCount R.emerald D = groupedCount R.emerald T → e ∈ D)
    {B : Finset (Sym2 (E ⊕ V))} (hB : SpanningTree (incidencePairs R S) B)
    (hdeg : emeraldDegree B = emeraldDegree (T.map (incidenceEdge R hinj))) :
    incidenceEdge R hinj e ∈ B := by
  obtain ⟨D, ⟨hDS, rfl⟩, _⟩ := existsUnique_incidenceSelection hinj hB.1
  have hDtree := ((spanningTree_map_incidenceEdge_iff hinj).mp hB).2
  apply (Finset.mem_map' _).mpr (hforce D hDS hDtree ?_)
  funext g
  simpa only [emeraldDegree_map_incidenceEdge hinj] using congrFun hdeg g

private theorem incidencePairs_mono {S A : Finset I} (hSA : S ⊆ A) :
    incidencePairs R S ⊆ incidencePairs R A :=
  Set.image_mono (Finset.coe_subset.mpr hSA)

private theorem incidenceGraph_mono {S A : Set (E × V)} (hSA : S ⊆ A) :
    incidenceGraph S ≤ incidenceGraph A := by
  intro a b hab
  cases a <;> cases b
  · exact hab
  · exact hSA hab
  · exact hSA hab
  · exact hab

include hinj in
private theorem forced_incidence_in_remaining
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A T : Finset I} (hTA : T ⊆ A) (hT : (R.graph T).IsTree)
    {base : Dart I} {n : ℕ} (hJT : R.IsVioletJaeger T base)
    (hkeep : (R.visit T base n).1 ∈ T) (hviolet : (R.visit T base n).2 = false) :
    ∀ D : Finset I, D ⊆ R.remaining A T base n → (R.graph D).IsTree →
      groupedCount R.emerald D = groupedCount R.emerald T → (R.visit T base n).1 ∈ D := by
  classical
  intro D hDS hD hdeg
  let e := (R.visit T base n).1
  let K := T.map (incidenceEdge R hinj)
  let C := D.map (incidenceEdge R hinj)
  let G := fromEdgeSet (K : Set (Sym2 (E ⊕ V)))
  let F := G.deleteEdges {incidenceEdge R hinj e}
  have hF : F = incidenceGraph (incidencePairs R (T.erase e)) := by
    change (fromEdgeSet (K : Set (Sym2 (E ⊕ V)))).deleteEdges {incidenceEdge R hinj e} = _
    rw [deleteEdges_fromEdgeSet, ← Finset.coe_erase, ← Finset.map_erase,
      fromEdgeSet_map_incidenceEdge hinj]
  let g : E ⊕ V := Sum.inl (R.emerald e)
  let v : E ⊕ V := Sum.inr (R.violet e)
  let U := (F.connectedComponentMk g).supp
  have hKT : SpanningTree (incidencePairs R (R.remaining A T base n)) K :=
    (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨R.subset_remaining hTA base n, hT⟩
  have hCT : SpanningTree (incidencePairs R (R.remaining A T base n)) C :=
    (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hDS, hD⟩
  have heK : incidenceEdge R hinj e ∈ K := (Finset.mem_map' _).mpr hkeep
  have hadj : G.Adj g v :=
    (fromEdgeSet_adj _).mpr ⟨heK, by simp [g, v]⟩
  have ⟨hg, hv, hKU⟩ : g ∈ U ∧ v ∉ U ∧ (G.induce U).IsTree :=
    induce_delete_edge_component_isTree hKT.2.isAcyclic hadj
  have hreach (w : V ⊕ E) :
      (Equiv.sumComm V E w) ∈ U ↔
        (R.graph (T.erase e)).Reachable (Sum.inr (R.emerald e)) w := by
    change _ ∈ (F.connectedComponentMk g).supp ↔ _
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, hF]
    exact (Iso.reachable_iff (φ := incidenceGraphIso R (T.erase e))
      (u := w) (v := Sum.inr (R.emerald e))).trans ⟨Reachable.symm, Reachable.symm⟩
  have hcut : ∀ ⦃f w⦄, (f, w) ∈ incidencePairs R (R.remaining A T base n) →
      Sum.inl f ∈ U → Sum.inr w ∉ U →
      s(Sum.inl f, Sum.inr w) = incidenceEdge R hinj e := by
    rintro _ _ ⟨j, hj, ⟨⟩⟩ hjin hjout
    have hje : j = e := by
      by_contra hne
      exact R.crossing_deleted_before_violet_visit hinj hT.isAcyclic hJT hkeep hviolet
        j hne ((hreach (Sum.inr (R.emerald j))).mp hjin)
        (fun h => hjout ((hreach (Sum.inl (R.violet j))).mpr h)) hj
    subst j
    rfl
  have hdegree : emeraldDegree C = emeraldDegree K := by
    funext f
    simpa only [C, K, emeraldDegree_map_incidenceEdge hinj] using congrFun hdeg f
  exact (Finset.mem_map' _).mp
    (forced_incidence_of_emerald_cut hKT.1 hCT.1 hCT.2.isAcyclic hg hv
      hcut hKU heK hdegree)

/-- A skipped incidence separates the two tour intervals when every spanning tree of
the retaining degree in the common remaining graph must keep that incidence. -/
public theorem ribbon_intervals_disjoint_of_forced_incidence
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A T U : Finset I} (hTA : T ⊆ A) (hUA : U ⊆ A)
    (hT : (R.graph T).IsTree) (hU : (R.graph U).IsTree)
    {base : Dart I} {n : ℕ}
    (hp : ∀ k ≤ n, R.visit T base k = R.visit U base k)
    (hd : ∀ k < n, ((R.visit T base k).1 ∈ T ↔ (R.visit T base k).1 ∈ U))
    (hskip : (R.visit T base n).1 ∉ T) (hkeep : (R.visit T base n).1 ∈ U)
    (hforced : ∀ D : Finset I, D ⊆ R.remaining A T base n → (R.graph D).IsTree →
      groupedCount R.emerald D = groupedCount R.emerald U → (R.visit T base n).1 ∈ D) :
    Disjoint
      {c | InInterval (hypertrees (incidencePairs R A))
        (R.firstLabelOrder T base (R.exists_label_of_isTree T hinj hT base)) c
        (hypertreeVector (T.map (incidenceEdge R hinj)))}
      {c | InInterval (hypertrees (incidencePairs R A))
        (R.firstLabelOrder U base (R.exists_label_of_isTree U hinj hU base)) c
        (hypertreeVector (U.map (incidenceEdge R hinj)))} := by
  let _ := Fintype.ofFinite E
  let S := R.remaining A T base n
  let e := (R.visit T base n).1
  have hTS : T ⊆ S := R.subset_remaining hTA base n
  have hUS : U ⊆ S := by
    change U ⊆ R.remaining A T base n
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd]
    exact R.subset_remaining hUA base n
  have hSA : incidencePairs R S ⊆ incidencePairs R A :=
    incidencePairs_mono (Finset.filter_subset _ _)
  have hBT := (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hTS, hT⟩
  have hBU := (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hUS, hU⟩
  have hconn := hBT.2.connected.mono
    ((incidenceGraph _).fromEdgeSet_le.mpr (Set.sdiff_subset.trans hBT.1))
  obtain ⟨pre, _, _, _, _, he, hpre⟩ := firstLabelOrder_ordered_prefix
    (R.exists_label_of_isTree T hinj hT base) (R.exists_label_of_isTree U hinj hU base) hp
  apply hypertree_intervals_disjoint_of_forced_incidence hSA hconn hBT hBU
    (fun h => hskip ((Finset.mem_map' (incidenceEdge R hinj) (a := e)).mp h))
    ((Finset.mem_map' (incidenceEdge R hinj) (a := e)).mpr hkeep) _ hpre he
  exact fun B hB hdeg => concrete_forced_incidence hinj hforced hB hdeg

/-- A spanning selection whose tour reads each omitted incidence first at its violet end. -/
public abbrev VioletTree [DecidableEq I] (R : Ribbon I V E) (A : Finset I) (base : Dart I) :=
  {T : Finset I // T ⊆ A ∧ (R.graph T).IsTree ∧ R.IsVioletJaeger T base}

include hinj in
private theorem violet_divergence
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} (T U : VioletTree R A base) (hne : T ≠ U) :
    ∃ n, (∀ k ≤ n, R.visit T.val base k = R.visit U.val base k) ∧
      (∀ k < n, ((R.visit T.val base k).1 ∈ T.val ↔ (R.visit T.val base k).1 ∈ U.val)) ∧
      let e := (R.visit T.val base n).1
      let S := R.remaining A T.val base n
      let forced := fun K : Finset I => ∀ D : Finset I, D ⊆ S → (R.graph D).IsTree →
        groupedCount R.emerald D = groupedCount R.emerald K → e ∈ D
      (e ∉ T.val ∧ e ∈ U.val ∧ forced U.val) ∨ (e ∉ U.val ∧ e ∈ T.val ∧ forced T.val) := by
  classical
  obtain ⟨n, hp, hd, hdiff, hcolor⟩ := R.violet_first_divergence
    (R.tour_isCycleOn_univ_of_isTree T.val hinj T.property.2.1)
    (fun h => hne (Subtype.ext h)) T.property.2.2 U.property.2.2
  refine ⟨n, hp, hd, ?_⟩
  dsimp only
  by_cases hT : (R.visit T.val base n).1 ∈ T.val
  · have hU : (R.visit T.val base n).1 ∉ U.val := fun h => hdiff (iff_of_true hT h)
    exact Or.inr ⟨hU, hT, forced_incidence_in_remaining hinj T.property.1
      T.property.2.1 T.property.2.2 hT hcolor⟩
  · have hU : (R.visit T.val base n).1 ∈ U.val := by
      by_contra h
      exact hdiff (iff_of_false hT h)
    refine Or.inl ⟨hT, hU, ?_⟩
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd, hp n le_rfl]
    exact forced_incidence_in_remaining hinj U.property.1 U.property.2.1 U.property.2.2
      (hp n le_rfl ▸ hU) (hp n le_rfl ▸ hcolor)

include hinj in
/-- A degree vector determines at most one violet Jaeger spanning tree. -/
public theorem violetTree_eq_of_groupedCount_eq
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} {T U : VioletTree R A base}
    (hdeg : groupedCount R.emerald T.val = groupedCount R.emerald U.val) : T = U := by
  classical
  by_contra hne
  obtain ⟨n, hp, hd, hdecision⟩ := violet_divergence hinj T U hne
  have hTS := R.subset_remaining T.property.1 base n
  have hUS : U.val ⊆ R.remaining A T.val base n := by
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd]
    exact R.subset_remaining U.property.1 base n
  rcases hdecision with ⟨hs, _, hf⟩ | ⟨hs, _, hf⟩
  · exact hs (hf T.val hTS T.property.2.1 hdeg)
  · exact hs (hf U.val hUS U.property.2.1 hdeg.symm)

private theorem groupedCount_emerald_eq [DecidableEq E] (T : Finset I) (g : E) :
    groupedCount R.emerald T g = (R.emeraldDegree T g : ℤ) := by
  unfold groupedCount Ribbon.emeraldDegree
  congr 2
  ext i
  simp only [Finset.mem_filter]

/-- Each hypertree of the full ribbon incidence graph has a unique violet representative
from the given base dart. -/
public theorem existsUnique_violetTree_of_mem_hypertrees
    [Fintype I] [DecidableEq I] [Finite E] [Finite V]
    (base : Dart I) {x : E → ℤ} (hx : x ∈ hypertrees (incidencePairs R Finset.univ)) :
    ∃! T : VioletTree R Finset.univ base,
      hypertreeVector (T.val.map (incidenceEdge R hinj)) = x := by
  classical
  obtain ⟨T, _, hT, hvector⟩ := (mem_hypertrees_iff_exists_incidenceTree hinj).mp hx
  obtain ⟨U, hU, hdegree, hJaeger⟩ := R.exists_violetJaeger_of_isTree base hinj hT
  let rep : VioletTree R Finset.univ base := ⟨U, Finset.subset_univ _, hU, hJaeger⟩
  have hrep : hypertreeVector (rep.val.map (incidenceEdge R hinj)) = x := by
    funext g
    rw [hypertreeVector_map_incidenceEdge hinj, groupedCount_emerald_eq, hdegree g,
      ← groupedCount_emerald_eq]
    exact hvector g
  refine ⟨rep, hrep, fun W hW => violetTree_eq_of_groupedCount_eq hinj ?_⟩
  funext g
  have heq := congrFun (hW.trans hrep.symm) g
  rw [hypertreeVector_map_incidenceEdge hinj, hypertreeVector_map_incidenceEdge hinj] at heq
  omega

/-- The lattice interval of a violet Jaeger tree uses its own first-incidence order,
with transfers tested against all hypertrees of the ambient graph. -/
@[expose] public def violetInterval [Finite I] [DecidableEq I] [DecidableEq E]
    {A : Finset I} {base : Dart I} (T : VioletTree R A base) : Set (E → ℤ) :=
  {c | InInterval (hypertrees (incidencePairs R A))
    (R.firstLabelOrder T.val base (R.exists_label_of_isTree T.val hinj T.property.2.1 base)) c
    (hypertreeVector (T.val.map (incidenceEdge R hinj)))}

/-- Distinct violet Jaeger trees have disjoint lattice intervals. -/
public theorem violetIntervals_disjoint
    [Finite I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} {T U : VioletTree R A base} (hne : T ≠ U) :
    Disjoint (violetInterval hinj T) (violetInterval hinj U) := by
  obtain ⟨n, hp, hd, hdecision⟩ := violet_divergence hinj T U hne
  rcases hdecision with ⟨hs, hk, hf⟩ | ⟨hs, hk, hf⟩
  · exact ribbon_intervals_disjoint_of_forced_incidence hinj T.property.1 U.property.1
      T.property.2.1 U.property.2.1 hp hd hs hk hf
  · apply Disjoint.symm
    have hm (k : ℕ) (hkn : k < n) :
        (R.visit U.val base k).1 ∈ U.val ↔ (R.visit U.val base k).1 ∈ T.val := by
      rw [← hp k hkn.le]
      exact (hd k hkn).symm
    apply ribbon_intervals_disjoint_of_forced_incidence hinj U.property.1 T.property.1
      U.property.2.1 T.property.2.1 (fun k hk => (hp k hk).symm) hm
      (hp n le_rfl ▸ hs) (hp n le_rfl ▸ hk)
    rw [← R.remaining_eq A (fun k hk => hp k hk.le) hd, ← hp n le_rfl]
    exact hf

private theorem violet_adjacent_prefix_transfers
    [Finite I] [DecidableEq I] [Fintype E] [DecidableEq E] [Finite V]
    {A : Finset I} {base : Dart I} {T U : VioletTree R A base} (hne : T ≠ U) {p q : E}
    (hadj : hypertreeVector (U.val.map (incidenceEdge R hinj)) =
      transfer (hypertreeVector (T.val.map (incidenceEdge R hinj))) p q) :
    ∃ (pre tailT tailU : List E) (g : E),
      orderedLabels (R.firstLabelOrder T.val base
        (R.exists_label_of_isTree T.val hinj T.property.2.1 base)) = pre ++ tailT ∧
      orderedLabels (R.firstLabelOrder U.val base
        (R.exists_label_of_isTree U.val hinj U.property.2.1 base)) = pre ++ tailU ∧ g ∈ pre ∧
      transfer (hypertreeVector (T.val.map (incidenceEdge R hinj))) p g ∈
        hypertrees (incidencePairs R A) ∧
      transfer (hypertreeVector (T.val.map (incidenceEdge R hinj))) g q ∈
        hypertrees (incidencePairs R A) := by
  obtain ⟨n, hp, hd, hdecision⟩ := violet_divergence hinj T U hne
  let S := R.remaining A T.val base n
  let e := (R.visit T.val base n).1
  have hUS : U.val ⊆ S := by
    change U.val ⊆ R.remaining A T.val base n
    rw [R.remaining_eq A (fun k hk => hp k hk.le) hd]
    exact R.subset_remaining U.property.1 base n
  have hBT := (spanningTree_map_incidenceEdge_iff hinj).mpr
    ⟨R.subset_remaining T.property.1 base n, T.property.2.1⟩
  have hBU := (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨hUS, U.property.2.1⟩
  obtain ⟨pre, tailT, tailU, hpreT, hpreU, hg, _⟩ := firstLabelOrder_ordered_prefix
    (R.exists_label_of_isTree T.val hinj T.property.2.1 base)
    (R.exists_label_of_isTree U.val hinj U.property.2.1 base) hp
  have hdecision' :
      (incidenceEdge R hinj e ∉ T.val.map (incidenceEdge R hinj) ∧
        ∀ D, SpanningTree (incidencePairs R S) D →
          emeraldDegree D = emeraldDegree (U.val.map (incidenceEdge R hinj)) →
          incidenceEdge R hinj e ∈ D) ∨
      (incidenceEdge R hinj e ∉ U.val.map (incidenceEdge R hinj) ∧
        ∀ D, SpanningTree (incidencePairs R S) D →
          emeraldDegree D = emeraldDegree (T.val.map (incidenceEdge R hinj)) →
          incidenceEdge R hinj e ∈ D) := by
    rcases hdecision with ⟨hs, _, hf⟩ | ⟨hs, _, hf⟩
    · exact Or.inl ⟨fun h => hs ((Finset.mem_map' _).mp h),
        fun _ => concrete_forced_incidence hinj hf⟩
    · exact Or.inr ⟨fun h => hs ((Finset.mem_map' _).mp h),
        fun _ => concrete_forced_incidence hinj hf⟩
  obtain ⟨h₁, h₂⟩ := hypertree_adjacent_transfers_of_forced_incidence hBT hBU hadj hdecision'
  have hle : incidenceGraph (incidencePairs R S) ≤ incidenceGraph (incidencePairs R A) :=
    incidenceGraph_mono (incidencePairs_mono (Finset.filter_subset _ _))
  have lift {x} (hx : x ∈ hypertrees (incidencePairs R S)) :
      x ∈ hypertrees (incidencePairs R A) := by
    obtain ⟨B, hB, rfl⟩ := hx
    exact ⟨B, ⟨hB.1.trans (edgeSet_mono hle), hB.2⟩, rfl⟩
  exact ⟨pre, tailT, tailU, R.emerald e, hpreT, hpreU, hg, lift h₁, lift h₂⟩

/-- The violet tour intervals of a finite connected ribbon incidence graph partition
the integer lattice of emerald coordinates at the given base dart. -/
public theorem violetIntervals_partition
    [Fintype I] [DecidableEq I] [Finite E] [DecidableEq E] [Finite V]
    {base : Dart I} (hc : (R.graph Finset.univ).Connected)
    (c : E → ℤ) : ∃! T : VioletTree R Finset.univ base, c ∈ violetInterval hinj T := by
  classical
  let _ := Fintype.ofFinite E
  let A : Finset I := Finset.univ
  let H := hypertrees (incidencePairs R A)
  let vector := fun T : VioletTree R A base => hypertreeVector (T.val.map (incidenceEdge R hinj))
  have hconn : (incidenceGraph (incidencePairs R A)).Connected :=
    (incidenceGraphIso R A).connected_iff.mp hc
  have hne : H.Nonempty := by
    obtain ⟨G, hGA, hG⟩ := hconn.exists_isTree_le
    let _ := Fintype.ofFinite G.edgeSet
    refine ⟨hypertreeVector G.edgeFinset, G.edgeFinset, ⟨?_, ?_⟩, rfl⟩
    · rw [coe_edgeFinset]
      exact edgeSet_mono hGA
    · simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using hG
  have hfin : H.Finite := (Set.finite_range (hypertreeVector (W := V))).subset <| by
    rintro x ⟨B, _, hB⟩
    exact ⟨B, hB⟩
  have hrealize (x : E → ℤ) (hx : x ∈ H) : ∃ T, vector T = x := by
    exact (existsUnique_violetTree_of_mem_hypertrees hinj base hx).exists
  obtain ⟨x₀, hx₀⟩ := hne
  let rep (x : E → ℤ) : VioletTree R A base :=
    if hx : x ∈ H then (hrealize x hx).choose else (hrealize x₀ hx₀).choose
  have hvector {x} (hx : x ∈ H) : vector (rep x) = x := by
    simpa [rep, hx] using (hrealize x hx).choose_spec
  let order (x : E → ℤ) := R.firstLabelOrder (rep x).val base
    (R.exists_label_of_isTree (rep x).val hinj (rep x).property.2.1 base)
  have hp : PrefixTransfer H order := by
    intro x p q hx hpq hy
    have hneq : rep x ≠ rep (transfer x p q) := by
      intro h
      have heq : x = transfer x p q :=
        (hvector hx).symm.trans ((congrArg vector h).trans (hvector hy))
      have he : x p = x p - 1 := by simpa [transfer, hpq] using congrFun heq p
      omega
    have hadj : vector (rep (transfer x p q)) = transfer (vector (rep x)) p q := by
      rw [hvector hy, hvector hx]
    obtain ⟨pre, tailT, tailU, g, hpreT, hpreU, hg, h₁, h₂⟩ :=
      violet_adjacent_prefix_transfers hinj hneq hadj
    change transfer (vector (rep x)) p g ∈ H at h₁
    change transfer (vector (rep x)) g q ∈ H at h₂
    rw [hvector hx] at h₁ h₂
    exact ⟨pre, tailT, tailU, g, hpreT, hpreU, hg, fun _ _ => ⟨h₁, h₂⟩⟩
  obtain ⟨x, hx, hcx⟩ := exists_nearest_mem_interval hfin ⟨x₀, hx₀⟩
    (hypertrees_symmetricExchange hconn (R.emerald base.1)) hp c
  have hrepCx : c ∈ violetInterval hinj (rep x) := by
    change InInterval H (order x) c (vector (rep x))
    rwa [hvector hx.1]
  refine ⟨rep x, hrepCx, fun U hU => ?_⟩
  by_contra hne
  exact (Set.disjoint_left.mp (violetIntervals_disjoint hinj hne)) hU hrepCx

end Ribbon

section Polynomial

open SimpleGraph VioletJaegerActivities VioletJaegerTour
open D5.S3.Combinatorics.TothmereszActivitySeries

/-- Internal activity forbids transfers out to an earlier label. External activity
forbids transfers in from an earlier label. The order may depend on the center. -/
@[expose] public noncomputable def orderedActivities (H : Finset (L → ℤ))
    (order : H → L ↪ ℕ) : Activities H where
  internal x i := @decide (∀ j, order x j < order x i → transfer x.val i j ∉ H)
    (Classical.propDecidable _)
  external x i := @decide (∀ j, order x j < order x i → transfer x.val j i ∉ H)
    (Classical.propDecidable _)

omit [Fintype L] in
private theorem contains_orderedActivities {H : Finset (L → ℤ)}
    (order : H → L ↪ ℕ) (x : H) (c : L → ℤ) :
    (orderedActivities H order).Contains x c ↔ InInterval (H : Set (L → ℤ)) (order x) c x.val := by
  simp only [Activities.Contains, allowed, Set.mem_ofPred_eq, orderedActivities, decide_eq_true_eq,
    InInterval, Finset.mem_coe, sub_neg, sub_pos]

private theorem orderedActivities_isNearest {H : Finset (L → ℤ)}
    (hex : SymmetricExchange (H : Set (L → ℤ))) (order : H → L ↪ ℕ) :
    (orderedActivities H order).IsNearest := by
  intro x c hxc y
  have hnear := isNearest_of_mem_interval hex x.property
    ((contains_orderedActivities order x c).mp hxc)
  have hdist (z : L → ℤ) : (l1Distance z c : ℤ) = distance c z := by
    simp only [l1Distance, distance, Nat.cast_sum, Int.natCast_natAbs, abs_sub_comm (c _) (z _)]
  exact_mod_cast (hdist x.val).trans_le ((hnear.2 y.val y.property).trans_eq (hdist y.val).symm)

variable {I V E : Type*} (R : Ribbon I V E)

/-- The finite family of all integer degree-minus-one hypertree vectors of the ribbon. -/
@[expose] public noncomputable def ribbonHypertrees [Fintype I] [Finite E] [Finite V] :
    Finset (E → ℤ) := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite V
  have hfin : (hypertrees (incidencePairs R Finset.univ)).Finite :=
    (Set.finite_range (hypertreeVector (W := V))).subset <| by
      rintro x ⟨B, _, hB⟩
      exact ⟨B, hB⟩
  exact hfin.toFinset

private theorem coe_ribbonHypertrees [Fintype I] [Finite E] [Finite V] :
    (ribbonHypertrees R : Set (E → ℤ)) = hypertrees (incidencePairs R Finset.univ) := by
  unfold ribbonHypertrees
  exact Set.Finite.coe_toFinset _

variable {R} (hinj : Function.Injective (fun i => (R.violet i, R.emerald i)))
variable [Fintype I] [DecidableEq I] [Finite E] [Finite V]

omit [DecidableEq I] in
private theorem mem_hypertrees_of_center (x : ribbonHypertrees R) :
    x.val ∈ hypertrees (incidencePairs R Finset.univ) := by
  rw [← coe_ribbonHypertrees]
  exact x.property

private noncomputable def violetRepresentative (base : Dart I) (x : ribbonHypertrees R) :
    VioletTree R Finset.univ base :=
  (existsUnique_violetTree_of_mem_hypertrees hinj base (mem_hypertrees_of_center x)).exists.choose

private theorem violetRepresentative_vector (base : Dart I) (x : ribbonHypertrees R) :
    hypertreeVector ((violetRepresentative hinj base x).val.map (incidenceEdge R hinj)) = x.val :=
  (existsUnique_violetTree_of_mem_hypertrees hinj base
    (mem_hypertrees_of_center x)).exists.choose_spec

private noncomputable def violetOrder (base : Dart I) (x : ribbonHypertrees R) : E ↪ ℕ :=
  let T := violetRepresentative hinj base x
  R.firstLabelOrder T.val base (R.exists_label_of_isTree T.val hinj T.property.2.1 base)

/-- The embedding activities use the first occurrence of the emerald endpoint of the
current incidence in the hypertree's violet Jaeger tour from `base`. -/
public noncomputable def violetActivities [DecidableEq E] (base : Dart I) :
    Activities (ribbonHypertrees R) :=
  orderedActivities (ribbonHypertrees R) (violetOrder hinj base)

private theorem contains_violetActivities [DecidableEq E] (base : Dart I)
    (x : ribbonHypertrees R) (c : E → ℤ) :
    (violetActivities hinj base).Contains x c ↔
      c ∈ violetInterval hinj (violetRepresentative hinj base x) := by
  rw [violetActivities, contains_orderedActivities, coe_ribbonHypertrees]
  change InInterval _ (violetOrder hinj base x) c x.val ↔
    InInterval _ (violetOrder hinj base x) c _
  rw [violetRepresentative_vector]

private theorem violetActivities_partitions [DecidableEq E] {base : Dart I}
    (hc : (R.graph Finset.univ).Connected) : (violetActivities hinj base).Partitions := by
  intro c
  obtain ⟨T, hT, huniq⟩ := violetIntervals_partition hinj (base := base) hc c
  let vector (U : VioletTree R Finset.univ base) :=
    hypertreeVector (U.val.map (incidenceEdge R hinj))
  have hx : vector T ∈ (ribbonHypertrees R : Set (E → ℤ)) := by
    rw [coe_ribbonHypertrees]
    exact ⟨_, (spanningTree_map_incidenceEdge_iff hinj).mpr ⟨T.property.1, T.property.2.1⟩, rfl⟩
  let x : ribbonHypertrees R := ⟨vector T, hx⟩
  have hrep : violetRepresentative hinj base x = T :=
    (existsUnique_violetTree_of_mem_hypertrees hinj base (mem_hypertrees_of_center x)).unique
      (violetRepresentative_vector hinj base x) rfl
  refine ⟨x, (contains_violetActivities hinj base x c).mpr (hrep.symm ▸ hT), ?_⟩
  intro y hy
  have hyT := huniq _ ((contains_violetActivities hinj base y c).mp hy)
  exact Subtype.ext ((violetRepresentative_vector hinj base y).symm.trans (congrArg vector hyT))

omit [DecidableEq I] in
private theorem fixedActivities_partitions [DecidableEq E]
    (hc : (incidenceGraph (incidencePairs R Finset.univ)).Connected) (order : E ↪ ℕ) :
    (orderedActivities (ribbonHypertrees R) (fun _ => order)).Partitions := by
  intro c
  obtain ⟨x, ⟨hx, hxc⟩, huniq⟩ := hypertrees_fixed_order_partition hc order c
  let center : ribbonHypertrees R := ⟨x, by
    change x ∈ (ribbonHypertrees R : Set (E → ℤ))
    rwa [coe_ribbonHypertrees]⟩
  refine ⟨center, (contains_orderedActivities _ _ _).mpr ?_, ?_⟩
  · rwa [coe_ribbonHypertrees]
  · intro y hy
    have hyc := (contains_orderedActivities _ _ _).mp hy
    rw [coe_ribbonHypertrees] at hyc
    exact Subtype.ext (huniq y.val ⟨mem_hypertrees_of_center y, hyc⟩)

/-- Tóthmérész's violet first-incidence activities give the two-variable hypertree
Tutte polynomial for any fixed emerald order and any base dart of the ribbon graph.
See arXiv:2310.20639v2, §5. -/
public theorem violetActivityPolynomial_eq_fixedOrder [Fintype E] [DecidableEq E]
    (base : Dart I) (hc : (R.graph Finset.univ).Connected) (order : E ↪ ℕ) :
    (violetActivities hinj base).polynomial =
      (orderedActivities (ribbonHypertrees R) (fun _ => order)).polynomial := by
  let _ := Fintype.ofFinite V
  have hconn := (incidenceGraphIso R Finset.univ).connected_iff.mp hc
  have hex : SymmetricExchange (ribbonHypertrees R : Set (E → ℤ)) := by
    rw [coe_ribbonHypertrees]
    exact hypertrees_symmetricExchange hconn (R.emerald base.1)
  have htotal (x : ribbonHypertrees R) : ∑ g, x.val g = (Fintype.card V : ℤ) - 1 := by
    obtain ⟨T, _, hT, hvector⟩ := (mem_hypertrees_iff_exists_incidenceTree hinj).mp
      (mem_hypertrees_of_center x)
    rw [← R.sum_emeraldDegree_sub_one_of_isTree hinj hT]
    exact Finset.sum_congr rfl fun g _ => (hvector g).symm.trans (by rw [groupedCount_emerald_eq])
  exact (violetActivities hinj base).polynomial_eq _ (fun x y => (htotal x).trans (htotal y).symm)
    (violetActivities_partitions hinj hc) (fixedActivities_partitions hconn order)
    (orderedActivities_isNearest hex _) (orderedActivities_isNearest hex _)

end Polynomial

end D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals
