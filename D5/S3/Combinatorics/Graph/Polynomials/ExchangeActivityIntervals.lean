/- GID: D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nearest points and ordered activity intervals for reciprocal unit exchanges. -/

module

public import D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Activity intervals for reciprocal unit exchange -/

namespace D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals

open D5.S3.Combinatorics.Matroids.Polymatroids.PartitionCountExchange (transfer)

variable {L : Type*} [Fintype L] [DecidableEq L]

@[expose] public def SymmetricExchange (H : Set (L → ℤ)) : Prop :=
  ∀ ⦃x y⦄, x ∈ H → y ∈ H → ∀ ⦃i⦄, y i < x i →
    ∃ j, x j < y j ∧ transfer x i j ∈ H ∧ transfer y j i ∈ H

@[expose] public def distance (c x : L → ℤ) : ℤ :=
  ∑ i, |x i - c i|

@[expose] public def IsNearest (H : Set (L → ℤ)) (c x : L → ℤ) : Prop :=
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

public theorem isNearest_of_mem_interval {H : Set (L → ℤ)} (hex : SymmetricExchange H)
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
public theorem orderedLabels_split_of_rank_agreement {orderX orderY : L ↪ ℕ} {n : ℕ}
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
@[expose] public def PrefixTransfer (H : Set (L → ℤ)) (order : (L → ℤ) → L ↪ ℕ) : Prop :=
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
public theorem exists_nearest_mem_interval {H : Set (L → ℤ)} (hfin : H.Finite)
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
public theorem existsUnique_mem_interval_fixed_order [Finite L] {H : Set (L → ℤ)} (hfin : H.Finite)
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

public theorem intervals_disjoint_of_prefix_transfer {H : Set (L → ℤ)}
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

end D5.S3.Combinatorics.Graph.Polynomials.VioletJaegerIntervals
