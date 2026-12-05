/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1015
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1015
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered multiset-pointing decomposition for Cayley avoidance of one larger letter among repeated minima. -/

module

public import D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
import all D5.S3.Combinatorics.Permutation.Cayley.MaximumAvoidanceRefutation
import all D5.S3.Combinatorics.Permutation.Cayley.Song1122
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin

/-!
# Multiset pointings for Song's Problem 10.5

Minimum deletion gives an ordered product of a pointed reduced avoider and a
tail that records the insertion size. The forced block is the one in
Burstein and Mansour, Section 6.2, Theorem 13. The ordered product generalizes
Song's Proposition 5.6 to every split of the smaller letters.
-/

namespace D5.S3.Combinatorics.Permutation.Cayley.Song1015

open MaximumAvoidanceRefutation
open Finset
set_option autoImplicit false

private abbrev Gaps (p s : ℕ) := Fin s →o Fin (p + 1)

private def gap {p s : ℕ} (g : Gaps p s) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ s then (g ⟨i - 1, by omega⟩).val else
    if i = 0 then 0 else p
private theorem gap_pos {p s : ℕ} (g : Gaps p s) {i : ℕ} (hi : 0 < i ∧ i ≤ s) :
    gap g i = (g ⟨i - 1, by omega⟩).val := dite_eq_left hi
@[simp] private theorem gap_zero {p s : ℕ} (g : Gaps p s) : gap g 0 = 0 := by
  simp [gap]
private theorem gap_end {p s : ℕ} (g : Gaps p s) {i : ℕ} (h : s < i) :
    gap g i = p := by
  unfold gap
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]
private theorem gap_le {p s : ℕ} (g : Gaps p s) (i : ℕ) : gap g i ≤ p := by
  unfold gap
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · split <;> omega
private theorem gap_mono {p s : ℕ} (g : Gaps p s) : Monotone (gap g) := by
  intro i j hij
  by_cases hi : i = 0
  · simp [hi]
  by_cases hj : s < j
  · rw [gap_end _ hj]
    exact gap_le g i
  have h₁ : 0 < i ∧ i ≤ s := by omega
  have h₂ : 0 < j ∧ j ≤ s := by omega
  rw [gap_pos _ h₁, gap_pos _ h₂]
  exact g.monotone (show i - 1 ≤ j - 1 from by omega)

private def Legal {p s : ℕ} (m l : ℕ) (g : Gaps p s) : Prop :=
  m + l ≤ s → gap g m = gap g (s - l + 1)
private def collapseIndex (m d i : ℕ) : ℕ :=
  if i < m then i else if i ≤ m + d then m else i - d
private def selectIndex (m d i : ℕ) : ℕ :=
  if i < m then i else i + d
private theorem collapse_mono (m d : ℕ) : Monotone (collapseIndex m d) := by
  intro i j h
  unfold collapseIndex
  split <;> split <;> (try split) <;> (try split) <;> omega
private theorem select_mono (m d : ℕ) : Monotone (selectIndex m d) := by
  intro i j h
  unfold selectIndex
  split <;> split <;> omega
private theorem collapse_select (m d i : ℕ) :
    collapseIndex m d (selectIndex m d i) = i := by
  unfold selectIndex collapseIndex
  split_ifs <;> omega
private theorem select_collapse_val {p s : ℕ} (g : Gaps p s) {m d : ℕ}
    (h : gap g m = gap g (m + d)) (i : ℕ) :
    gap g (selectIndex m d (collapseIndex m d i)) = gap g i := by
  have hc : ∀ j, m ≤ j → j ≤ m + d → gap g j = gap g m := by
    intro j h₁ h₂
    exact le_antisymm (h.symm ▸ gap_mono g h₂) (gap_mono g h₁)
  have he : ∀ j, m + d < j → j - d + d = j := fun j hj => by omega
  unfold selectIndex collapseIndex
  by_cases h₁ : i < m
  · simp [h₁]
  by_cases h₂ : i ≤ m + d
  · simp [h₁, h₂, h, hc i (by omega) h₂]
  · simp [h₁, h₂, show ¬ i - d < m by omega, he i (by omega)]

private def compress {p s : ℕ} (m l : ℕ) (g : Gaps p s) :
    Gaps p (m + l - 1) where
  toFun i := ⟨gap g (selectIndex m (s - (m + l) + 1) (i.val + 1)),
    Nat.lt_succ_of_le (gap_le _ _)⟩
  monotone' := fun _ _ h => gap_mono g (select_mono _ _ (Nat.add_le_add_right h 1))
private def expand {p : ℕ} (m l s : ℕ) (g : Gaps p (m + l - 1)) : Gaps p s where
  toFun i := ⟨gap g (collapseIndex m (s - (m + l) + 1) (i.val + 1)),
    Nat.lt_succ_of_le (gap_le _ _)⟩
  monotone' := fun _ _ h => gap_mono g (collapse_mono _ _ (Nat.add_le_add_right h 1))
private theorem gap_expand {p m l s : ℕ} (hr : 0 < m + l) (hs : m + l ≤ s)
    (g : Gaps p (m + l - 1)) {i : ℕ} (hi : i ≤ s + 1) :
    gap (expand m l s g) i = gap g (collapseIndex m (s - (m + l) + 1) i) := by
  by_cases hz : i = 0
  · subst i
    have h : collapseIndex m (s - (m + l) + 1) 0 = 0 := by
      unfold collapseIndex
      split <;> (try split) <;> omega
    rw [h, gap_zero, gap_zero]
  by_cases hx : i ≤ s
  · rw [gap_pos _ (by omega)]
    change gap g (collapseIndex m (s - (m + l) + 1) (i - 1 + 1)) = _
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
  · have he : collapseIndex m (s - (m + l) + 1) i = m + l := by
      unfold collapseIndex
      split <;> (try split) <;> omega
    rw [gap_end _ (by omega), he, gap_end _ (by omega)]

private theorem gap_compress {p m l s : ℕ} (hr : 0 < m + l) (hs : m + l ≤ s)
    (g : Gaps p s) (hg : Legal m l g) {i : ℕ} (hi : i ≤ m + l) :
    gap (compress m l g) i = gap g (selectIndex m (s - (m + l) + 1) i) := by
  by_cases hz : i = 0
  · subst i
    by_cases hm : 0 < m
    · simp [selectIndex, hm]
    · have hm' : m = 0 := by omega
      subst m
      simpa [selectIndex] using hg hs
  by_cases hx : i ≤ m + l - 1
  · rw [gap_pos _ (by omega)]
    change gap g (selectIndex m (s - (m + l) + 1) (i - 1 + 1)) = _
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)]
  · have he : selectIndex m (s - (m + l) + 1) i = s + 1 := by
      unfold selectIndex
      split <;> omega
    rw [gap_end _ (by omega), he, gap_end _ (by omega)]

private theorem expand_legal {p m l s : ℕ} (hr : 0 < m + l) (hs : m + l ≤ s)
    (g : Gaps p (m + l - 1)) : Legal m l (expand m l s g) := by
  intro _
  rw [gap_expand hr hs _ (by omega), gap_expand hr hs _ (by omega)]
  congr 1
  unfold collapseIndex
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- The long interval collapses to one gap, including the endpoint sentinel
when either side of the pattern has no minimum copies. -/
private def longCompression {p m l s : ℕ} (hr : 0 < m + l) (hs : m + l ≤ s) :
    {g : Gaps p s // Legal m l g} ≃ Gaps p (m + l - 1) where
  toFun g := compress m l g.val
  invFun g := ⟨expand m l s g, expand_legal hr hs g⟩
  left_inv g := by
    apply Subtype.ext
    ext i
    change gap (compress m l g.val) (collapseIndex m (s - (m + l) + 1) (i.val + 1)) =
      (g.val i).val
    rw [gap_compress hr hs g.val g.prop (by
      have h := collapse_mono m (s - (m + l) + 1) (show i.val + 1 ≤ s + 1 by omega)
      have he : collapseIndex m (s - (m + l) + 1) (s + 1) = m + l := by
        unfold collapseIndex
        split <;> (try split) <;> omega
      exact h.trans (le_of_eq he))]
    rw [select_collapse_val g.val (by
      have h := g.prop hs
      convert h using 2
      omega)]
    exact gap_pos g.val (show 0 < i.val + 1 ∧ i.val + 1 ≤ s from by omega)
  right_inv g := by
    ext i
    change gap (expand m l s g) (selectIndex m (s - (m + l) + 1) (i.val + 1)) =
      (g i).val
    rw [gap_expand hr hs g (by
      have h := select_mono m (s - (m + l) + 1)
        (show i.val + 1 ≤ m + l by omega)
      have he : selectIndex m (s - (m + l) + 1) (m + l) = s + 1 := by
        unfold selectIndex
        split <;> omega
      exact h.trans (le_of_eq he)), collapse_select]
    exact gap_pos g (show 0 < i.val + 1 ∧ i.val + 1 ≤ m + l - 1 from by omega)

private def compressLegal {p m l s : ℕ} (hr : 0 < m + l) :
    {g : Gaps p s // Legal m l g} ≃ Gaps p (min s (m + l - 1)) := by
  by_cases hs : m + l ≤ s
  · rw [min_eq_right (by omega)]
    exact longCompression hr hs
  · rw [min_eq_left (by omega)]
    exact Equiv.subtypeUnivEquiv fun _ h => (hs h).elim

private theorem index_le_image {s n : ℕ} (e : Fin s ↪o Fin n) (i : Fin s) :
    i.val ≤ (e i).val := by
  rw [← Fin.card_Iio i, ← Fin.card_Iio (e i), ← Finset.card_map e.toEmbedding]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_Iio.mpr (e.strictMono (Finset.mem_Iio.mp hj))

private theorem image_le_index_add {s n : ℕ} (e : Fin s ↪o Fin n) (i : Fin s) :
    (e i).val + s ≤ i.val + n := by
  let revE : Fin s ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun j => (e j.rev).rev) (fun _ _ hij => Fin.rev_strictAnti (e.strictMono (Fin.rev_strictAnti hij)))
  have hh := index_le_image revE i.rev
  change s - (i.val + 1) ≤ n - ((e i.rev.rev).val + 1) at hh
  rw [Fin.rev_rev] at hh
  have hi := i.isLt
  have he := (e i).isLt
  omega

private def positionsOfGaps {p s : ℕ} (g : Gaps p s) : Fin s ↪o Fin (p+s) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val + (g i).val, by have := (g i).isLt; omega⟩) (by
      intro i j hij
      have h : (g i).val ≤ (g j).val := g.monotone hij.le
      change i.val + (g i).val < j.val + (g j).val
      exact Nat.add_lt_add_of_lt_of_le hij h)

private def gapsOfPositions {p s : ℕ} (e : Fin s ↪o Fin (p+s)) : Gaps p s where
  toFun i := ⟨(e i).val - i.val, by
    have hh := image_le_index_add e i
    omega⟩
  monotone' := by
    cases s with
    | zero => exact fun i => Fin.elim0 i
    | succ s =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have h := e.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      change (e i.castSucc).val < (e i.succ).val at h
      change (e i.castSucc).val - i.val ≤ (e i.succ).val - (i.val + 1)
      omega

private def gapPositionsEquiv (p s : ℕ) : Gaps p s ≃ (Fin s ↪o Fin (p+s)) where
  toFun := positionsOfGaps
  invFun := gapsOfPositions
  left_inv g := by
    ext i
    change i.val + (g i).val - i.val = (g i).val
    omega
  right_inv e := by
    ext i
    change i.val + ((e i).val - i.val) = (e i).val
    have := index_le_image e i
    omega

private noncomputable def maskEquiv (p s : ℕ) :
    Gaps p s ≃ Set.powersetCard (Fin (p+s)) s :=
  (gapPositionsEquiv p s).trans Set.powersetCard.ofFinEmbEquiv
private noncomputable def minPos {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s) :
    Fin s ↪o Fin (p+s) := Set.powersetCard.ofFinEmbEquiv.symm mask
private theorem minPos_mem {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s) (i : Fin s) :
    minPos mask i ∈ mask.val := Finset.orderEmbOfFin_mem _ _ _
private theorem exists_minPos {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s)
    {a : Fin (p+s)} (ha : a ∈ mask.val) : ∃ i, minPos mask i = a := by
  let e := mask.val.orderIsoOfFin mask.prop
  exact ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
private theorem complement_card {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s) :
    mask.valᶜ.card = p := by
  rw [Finset.card_compl, Fintype.card_fin, mask.prop]
  omega
private noncomputable def keptOrder {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s) :
    Fin p ≃o (mask.valᶜ : Finset (Fin (p+s))) :=
  (Fin.castOrderIso (complement_card mask).symm).trans (Song1122.oldOrder mask.valᶜ)
private noncomputable def keptPos {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s) :
    Fin p ↪o Fin (p+s) :=
  OrderEmbedding.ofStrictMono (fun i => (keptOrder mask i).val)
    (fun _ _ h => (keptOrder mask).strictMono h)
private theorem keptPos_not_mem {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s)
    (a : Fin p) : keptPos mask a ∉ mask.val :=
  Finset.mem_compl.mp (keptOrder mask a).prop
private theorem exists_keptPos {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s)
    {a : Fin (p+s)} (ha : a ∉ mask.val) : ∃ i, keptPos mask i = a :=
  ⟨(keptOrder mask).symm ⟨a, Finset.mem_compl.mpr ha⟩,
    congrArg Subtype.val ((keptOrder mask).apply_symm_apply ⟨a, Finset.mem_compl.mpr ha⟩)⟩
private theorem kept_lt_min_iff {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s)
    (a : Fin p) (i : Fin s) :
    keptPos mask a < minPos mask i ↔
      a.val < ((maskEquiv p s).symm mask i).val := by
  classical
  let b := minPos mask i
  let f := keptPos mask
  have hpart := (Finset.Iio b).card_filter_add_card_filter_not (fun x => x ∈ mask.val)
  rw [Fin.card_Iio] at hpart
  have hmin : (Finset.Iio b).filter (fun x => x ∈ mask.val) =
      (Finset.Iio i).map (minPos mask).toEmbedding := by
    ext x
    simp only [mem_filter, mem_Iio, mem_map]
    constructor
    · rintro ⟨hxb, hxs⟩
      obtain ⟨j, rfl⟩ := exists_minPos mask hxs
      exact ⟨j, (minPos mask).lt_iff_lt.mp hxb, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(minPos mask).strictMono hj, minPos_mem mask j⟩
  have hkeep : (Finset.Iio b).filter (fun x => x ∉ mask.val) =
      (Finset.univ.filter fun j => f j < b).map f.toEmbedding := by
    ext x
    simp only [mem_filter, mem_Iio, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hxb, hxs⟩
      obtain ⟨j, rfl⟩ := exists_keptPos mask hxs
      exact ⟨j, hxb, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, keptPos_not_mem mask j⟩
  rw [hmin, hkeep, Finset.card_map, Finset.card_map, Fin.card_Iio] at hpart
  have hcount : (Finset.univ.filter fun j => f j < b).card = b.val - i.val := by omega
  change f a < b ↔ a.val < b.val - i.val
  rw [← hcount]
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun j => f j < b)
    (fun x y hxy hx => lt_of_le_of_lt (f.monotone hxy) hx)).symm

/-- Multisets of exactly the specified size, with repeated marks allowed. -/
public abbrev Pointing (A : Type) (j : ℕ) := {M : Multiset A // M.card = j}
private def sortedPointing (p t : ℕ) : Gaps p t ≃ Pointing (Fin (p+1)) t where
  toFun g := ⟨List.ofFn g, by simp⟩
  invFun M :=
    let L := M.val.sort
    let hL : L.length = t := (Multiset.length_sort _).trans M.prop
    { toFun := fun i => L.get (i.cast hL.symm)
      monotone' := by
        intro i j hij
        rcases lt_or_eq_of_le hij with hij | rfl
        · exact (List.pairwise_iff_get.mp (Multiset.pairwise_sort _ _))
            _ _ (show i.val < j.val from hij)
        · exact le_rfl }
  left_inv g := by
    have hg : (List.ofFn g).Pairwise (· ≤ ·) :=
      List.pairwise_ofFn.mpr (fun _ _ h => g.monotone h.le)
    have hsort := List.mergeSort_eq_self (· ≤ ·) hg
    apply DFunLike.ext
    intro i
    change ((↑(List.ofFn g) : Multiset (Fin (p+1))).sort).get _ = g i
    simp only [List.get_eq_getElem, Multiset.coe_sort, hsort, List.getElem_ofFn]
    rfl
  right_inv M := by
    apply Subtype.ext
    let L := M.val.sort
    have hL : L.length = t := (Multiset.length_sort _).trans M.prop
    change (↑(List.ofFn fun i : Fin t => L.get (i.cast hL.symm)) :
      Multiset (Fin (p + 1))) = M.val
    have h : List.ofFn (fun i : Fin t => L.get (i.cast hL.symm)) = L := by
      apply List.ext_get
      · simp [hL]
      · intro i hi hj
        simp [List.get_eq_getElem]
    rw [h]
    exact Multiset.sort_eq _ _

private def dropInitial {p : ℕ} (i : Fin (p+1)) : Option (Fin p) :=
  if h : i = 0 then none else some (i.pred h)
private theorem dropInitial_succ {p : ℕ} (i : Fin p) :
    dropInitial i.succ = some i := by simp [dropInitial]
private theorem dropInitial_zero {p : ℕ} : dropInitial (0 : Fin (p+1)) = none := by
  simp [dropInitial]
private theorem card_dropInitial_le {p : ℕ} (M : Multiset (Fin (p+1))) :
    (M.filterMap dropInitial).card ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [Multiset.filterMap_cons_none _ _ dropInitial_zero, Multiset.card_cons]
      omega
    · rw [Multiset.filterMap_cons_some _ _ _ (dropInitial_succ b),
        Multiset.card_cons, Multiset.card_cons]
      omega

private theorem gapMultiset_reconstruct {p : ℕ} (M : Multiset (Fin (p+1))) :
    Multiset.replicate (M.card - (M.filterMap dropInitial).card) 0 +
        (M.filterMap dropInitial).map Fin.succ = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    refine Fin.cases ?_ (fun b => ?_) a
    · rw [Multiset.filterMap_cons_none _ _ dropInitial_zero]
      have hle := card_dropInitial_le M
      rw [Multiset.card_cons, show M.card + 1 - (M.filterMap dropInitial).card =
        (M.card - (M.filterMap dropInitial).card) + 1 by omega, Multiset.replicate_succ,
        Multiset.cons_add, ih]
    · rw [Multiset.filterMap_cons_some _ _ _ (dropInitial_succ b),
        Multiset.card_cons, Multiset.card_cons, Nat.add_sub_add_right,
        Multiset.map_cons, Multiset.add_cons, ih]

private def sumOfPointings (p t : ℕ) :
    Pointing (Fin (p+1)) t ≃ Σ j : Fin (t+1), Pointing (Fin p) j.val where
  toFun M := ⟨⟨(M.val.filterMap dropInitial).card, by
    have h := card_dropInitial_le M.val
    have he := M.prop
    omega⟩, ⟨M.val.filterMap dropInitial, rfl⟩⟩
  invFun X := ⟨Multiset.replicate (t-X.1.val) 0 + X.2.val.map Fin.succ, by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_map, X.2.prop]
    have := X.1.isLt
    omega⟩
  left_inv M := by
    apply Subtype.ext
    change Multiset.replicate (t-(M.val.filterMap dropInitial).card) 0 +
        (M.val.filterMap dropInitial).map Fin.succ = M.val
    let Q := M.val
    have hQ : Q.card = t := M.prop
    change Multiset.replicate (t-(Q.filterMap dropInitial).card) 0 +
      (Q.filterMap dropInitial).map Fin.succ = Q
    simpa only [hQ] using gapMultiset_reconstruct Q
  right_inv X := by
    have h : (Multiset.replicate (t-X.1.val) (0 : Fin (p+1)) +
      X.2.val.map Fin.succ).filterMap dropInitial = X.2.val := by
      have hzero : ∀ d, (Multiset.replicate d (0 : Fin (p+1))).filterMap dropInitial = 0 := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ dropInitial_zero, ih]
      rw [Multiset.filterMap_add, hzero, zero_add, Multiset.filterMap_map]
      have hh : dropInitial ∘ (Fin.succ : Fin p → Fin (p+1)) = some :=
        funext dropInitial_succ
      rw [hh, Multiset.filterMap_some]
    let Q := (Multiset.replicate (t-X.1.val) (0 : Fin (p+1)) +
      X.2.val.map Fin.succ).filterMap dropInitial
    have hQ : Q = X.2.val := h
    have hc : Q.card = X.1.val := (congrArg Multiset.card hQ).trans X.2.prop
    let j : Fin (t+1) := ⟨Q.card, hc.symm ▸ X.1.isLt⟩
    have he : j = X.1 := Fin.ext hc
    change (⟨j, ⟨Q, rfl⟩⟩ : Σ j : Fin (t+1), Pointing (Fin p) j.val) = X
    apply Sigma.ext he
    exact (Subtype.heq_iff_coe_eq (fun x => by
      change x.card = j.val ↔ x.card = X.1.val
      rw [he])).mpr hQ

private def pointingGaps (p t : ℕ) :
    Gaps p t ≃ Σ j : Fin (t+1), Pointing (Fin p) j.val :=
  (sortedPointing p t).trans (sumOfPointings p t)

/-- In zero-based ranks the unique larger letter is at index `m`. -/
public def peakPattern (m l : ℕ) (i : Fin (m+l+1)) : Fin 2 :=
  if i.val = m then 1 else 0
private def peak (m l : ℕ) : Fin (m+l+1) := ⟨m, by omega⟩
private theorem at_peak (m l : ℕ) : peakPattern m l (peak m l) = 1 := by
  simp [peakPattern, peak]
private theorem off_peak {m l : ℕ} {i : Fin (m+l+1)} (h : i ≠ peak m l) :
    peakPattern m l i = 0 := by
  simpa [peakPattern, peak] using (show i.val ≠ m from fun he => h (Fin.ext he))
private theorem contains_peak_iff {m l n k : ℕ} (hr : 0 < m+l) (w : Fin n → Fin k) :
    Contains (peakPattern m l) w ↔
      ∃ f : Fin (m+l+1) → Fin n, StrictMono f ∧ ∃ a : Fin k,
        (∀ i, i ≠ peak m l → w (f i) = a) ∧ a < w (f (peak m l)) := by
  constructor
  · rintro ⟨f, hf, hw⟩
    let q : Fin (m+l+1) := ⟨if m = 0 then 1 else 0, by split <;> omega⟩
    have hq : q ≠ peak m l := by
      intro h
      have h' := congrArg Fin.val h
      dsimp [q, peak] at h'
      split at h' <;> omega
    refine ⟨f, hf, w (f q), ?_, ?_⟩
    · intro i hi
      rcases lt_trichotomy i q with h | rfl | h
      · exact (hw i q h).2.mpr (by rw [off_peak hi, off_peak hq])
      · rfl
      · exact ((hw q i h).2.mpr (by rw [off_peak hi, off_peak hq])).symm
    · rcases lt_or_gt_of_ne hq with h | h
      · apply (hw q (peak m l) h).1.mpr
        rw [off_peak hq, at_peak]
        decide
      · have hs := hw (peak m l) q h
        rw [at_peak, off_peak hq] at hs
        have hlt : ¬ (1 : Fin 2) < 0 := by decide
        have hne : (1 : Fin 2) ≠ 0 := by decide
        exact lt_of_le_of_ne (le_of_not_gt (fun hh => hlt (hs.1.mp hh)))
          (fun hh => hne (hs.2.mp hh.symm))
  · rintro ⟨f, hf, a, he, ha⟩
    refine ⟨f, hf, ?_⟩
    intro i j hij
    have hn := ne_of_lt hij
    by_cases hi : i = peak m l
    · subst i
      rw [at_peak, off_peak (Ne.symm hn), he j (Ne.symm hn)]
      exact ⟨iff_of_false (not_lt_of_ge ha.le) (by decide),
        iff_of_false (ne_of_gt ha) (by decide)⟩
    by_cases hj : j = peak m l
    · subst j
      rw [off_peak hi, at_peak, he i hi]
      exact ⟨iff_of_true ha (by decide), iff_of_false (ne_of_lt ha) (by decide)⟩
    · simp [off_peak hi, off_peak hj, he i hi, he j hj]

private noncomputable def assemble {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) (i : Fin (p+s)) :
    Fin (k+1) :=
  if hi : i ∈ mask.val then 0 else
    (v ((keptOrder mask).symm ⟨i, Finset.mem_compl.mpr hi⟩)).succ
private theorem assemble_min {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k)
    {i : Fin (p+s)} (hi : i ∈ mask.val) : assemble mask v i = 0 := by
  simp [assemble, hi]
private theorem assemble_kept {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) (i : Fin p) :
    assemble mask v (keptPos mask i) = (v i).succ := by
  have h := keptPos_not_mem mask i
  rw [assemble, dite_eq_right h]
  have he : (⟨keptPos mask i, Finset.mem_compl.mpr h⟩ :
      (mask.valᶜ : Finset (Fin (p+s)))) = keptOrder mask i := rfl
  rw [he, OrderIso.symm_apply_apply]

private theorem assemble_zero_iff {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) (i : Fin (p+s)) :
    assemble mask v i = 0 ↔ i ∈ mask.val := by
  by_cases h : i ∈ mask.val
  · simp [assemble_min mask v h, h]
  · obtain ⟨j, rfl⟩ := exists_keptPos mask h
    simp [assemble_kept, keptPos_not_mem]

private theorem assemble_surj_iff {p s k : ℕ} (hs : 0 < s)
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    Function.Surjective (assemble mask v) ↔ Function.Surjective v := by
  constructor
  · intro h a
    obtain ⟨i, hi⟩ := h a.succ
    have hn : i ∉ mask.val := fun hm => Fin.succ_ne_zero a (hi.symm.trans (assemble_min mask v hm))
    obtain ⟨j, rfl⟩ := exists_keptPos mask hn
    exact ⟨j, Fin.succ_injective _ ((assemble_kept mask v j).symm.trans hi)⟩
  · intro h a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact ⟨minPos mask ⟨0, hs⟩, assemble_min mask v (minPos_mem mask ⟨0, hs⟩)⟩
    · obtain ⟨j, rfl⟩ := h b
      exact ⟨keptPos mask j, assemble_kept mask v j⟩

private theorem kept_transport_occurrence {m l p s k : ℕ} (hr : 0 < m+l)
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    Contains (peakPattern m l) v → Contains (peakPattern m l) (assemble mask v) := by
  intro h
  obtain ⟨f, hf, a, ha, hb⟩ := (contains_peak_iff hr _).mp h
  apply (contains_peak_iff hr _).mpr
  refine ⟨keptPos mask ∘ f, (keptPos mask).strictMono.comp hf, a.succ, ?_, ?_⟩
  · intro i hi
    simp [Function.comp_apply, assemble_kept, ha i hi]
  · simpa [Function.comp_apply, assemble_kept] using hb

private theorem occurrence_off_min {m l p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k)
    (f : Fin (m+l+1) → Fin (p+s)) (hf : StrictMono f)
    (a : Fin (k+1)) (ha : a ≠ 0)
    (he : ∀ i, i ≠ peak m l → assemble mask v (f i) = a)
    (hb : a < assemble mask v (f (peak m l))) (hr : 0 < m+l) :
    Contains (peakPattern m l) v := by
  have hk : ∀ i, f i ∉ mask.val := by
    intro i hi
    have hz := assemble_min mask v hi
    by_cases hp : i = peak m l
    · subst i
      rw [hz] at hb
      exact (Fin.not_lt_zero _ hb)
    · exact ha ((he i hp).symm.trans hz)
  let f' (i : Fin (m+l+1)) : Fin p :=
    (keptOrder mask).symm ⟨f i, Finset.mem_compl.mpr (hk i)⟩
  have hpos (i) : keptPos mask (f' i) = f i :=
    congrArg Subtype.val ((keptOrder mask).apply_symm_apply ⟨f i, _⟩)
  have hv (i) : assemble mask v (f i) = (v (f' i)).succ :=
    hpos i ▸ assemble_kept mask v (f' i)
  apply (contains_peak_iff hr _).mpr
  refine ⟨f', fun i j hij => (keptPos mask).lt_iff_lt.mp (by
    rw [hpos i, hpos j]
    exact hf hij), a.pred ha, ?_, ?_⟩
  · intro i hi
    apply Fin.succ_injective _
    rw [Fin.succ_pred, ← hv, he i hi]
  · rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, ← hv]
    exact hb

private theorem min_lt_kept_iff {p s : ℕ} (mask : Set.powersetCard (Fin (p+s)) s)
    (a : Fin p) (i : Fin s) :
    minPos mask i < keptPos mask a ↔
      ((maskEquiv p s).symm mask i).val ≤ a.val := by
  have hne : minPos mask i ≠ keptPos mask a :=
    fun h => keptPos_not_mem mask a (h ▸ minPos_mem mask i)
  rw [← not_lt, ← kept_lt_min_iff]
  exact ⟨fun h h' => (not_lt_of_ge h.le) h',
    fun h => lt_of_le_of_ne (le_of_not_gt h) hne⟩

private theorem occurrence_at_min {m l p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k)
    (f : Fin (m+l+1) → Fin (p+s)) (hf : StrictMono f)
    (he : ∀ i, i ≠ peak m l → assemble mask v (f i) = 0)
    (hb : 0 < assemble mask v (f (peak m l))) :
    ¬ Legal m l ((maskEquiv p s).symm mask) := by
  let g := (maskEquiv p s).symm mask
  let skip := Fin.succAboveOrderEmb (peak m l)
  have hskip (i : Fin (m+l)) : skip i ≠ peak m l := Fin.succAbove_ne _ _
  have hm (i : Fin (m+l)) : f (skip i) ∈ mask.val :=
    (assemble_zero_iff mask v _).mp (he _ (hskip i))
  let e₀ := mask.val.orderIsoOfFin mask.prop
  let z : Fin (m+l) ↪o Fin s := OrderEmbedding.ofStrictMono
    (fun i => e₀.symm ⟨f (skip i), hm i⟩)
    (fun i j hij => e₀.symm.strictMono (hf (skip.strictMono hij)))
  have hz (i) : minPos mask (z i) = f (skip i) :=
    congrArg Subtype.val (e₀.apply_symm_apply ⟨f (skip i), hm i⟩)
  have hs : m+l ≤ s := by simpa using Fintype.card_le_of_injective z z.injective
  have hap : f (peak m l) ∉ mask.val :=
    fun h => (ne_of_gt hb) (assemble_min mask v h)
  obtain ⟨a, ha⟩ := exists_keptPos mask hap
  have hleft : gap g m ≤ a.val := by
    by_cases hm0 : m = 0
    · simp [hm0]
    let i : Fin (m+l) := ⟨m-1, by omega⟩
    let j : Fin s := ⟨m-1, by omega⟩
    have hskip' : skip i < peak m l := by
      change (peak m l).succAbove i < peak m l
      rw [Fin.succAbove_of_castSucc_lt _ _ (show i.castSucc < peak m l from by
        change m-1 < m
        omega)]
      change m-1 < m
      omega
    have hh : minPos mask j < keptPos mask a := by
      rw [ha]
      exact lt_of_le_of_lt ((minPos mask).monotone (index_le_image z i))
        (hz i ▸ hf hskip')
    rw [gap_pos g (by omega)]
    exact (min_lt_kept_iff mask a j).mp hh
  have hright : a.val < gap g (s-l+1) := by
    by_cases hl0 : l = 0
    · rw [hl0, Nat.sub_zero, gap_end _ (by omega)]
      exact a.isLt
    let i : Fin (m+l) := ⟨m, by omega⟩
    let j : Fin s := ⟨s-l, by omega⟩
    have hskip' : peak m l < skip i := by
      change peak m l < (peak m l).succAbove i
      rw [Fin.succAbove_of_le_castSucc _ _ (show peak m l ≤ i.castSucc from le_rfl)]
      change m < m + 1
      omega
    have hj : z i ≤ j := by
      have h := image_le_index_add z i
      change (z i).val + (m+l) ≤ m+s at h
      change (z i).val ≤ s-l
      omega
    have hh : keptPos mask a < minPos mask j := by
      rw [ha]
      exact lt_of_lt_of_le (hz i ▸ hf hskip') ((minPos mask).monotone hj)
    rw [gap_pos g (by omega)]
    have hr := (kept_lt_min_iff mask a j).mp hh
    simpa [show s-l+1-1 = s-l by omega] using hr
  intro h
  exact (not_lt_of_ge hleft) (h hs ▸ hright)

private theorem occurrence_of_not_legal {m l p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) (hr : 0 < m+l) :
    ¬ Legal m l ((maskEquiv p s).symm mask) →
      Contains (peakPattern m l) (assemble mask v) := by
  let g := (maskEquiv p s).symm mask
  intro hn
  obtain ⟨hs, hne⟩ := not_imp.mp hn
  have hgap : gap g m < gap g (s-l+1) :=
    lt_of_le_of_ne (gap_mono g (by omega)) hne
  let a : Fin p := ⟨gap g m, lt_of_lt_of_le hgap (gap_le _ _)⟩
  have left (i : Fin s) (hi : i.val < m) : minPos mask i < keptPos mask a := by
    apply (min_lt_kept_iff mask a i).mpr
    have h := gap_mono g (show i.val+1 ≤ m by omega)
    rw [gap_pos g (show 0 < i.val+1 ∧ i.val+1 ≤ s from by omega)] at h
    simpa [a] using h
  have right (i : Fin s) (hi : s-l ≤ i.val) : keptPos mask a < minPos mask i := by
    apply (kept_lt_min_iff mask a i).mpr
    have h := gap_mono g (show s-l+1 ≤ i.val+1 by omega)
    rw [gap_pos g (show 0 < i.val+1 ∧ i.val+1 ≤ s from by omega)] at h
    simpa [a] using lt_of_lt_of_le hgap h
  let f (i : Fin (m+l+1)) : Fin (p+s) :=
    if h : i.val < m then minPos mask ⟨i.val, by omega⟩ else
    if he : i.val = m then keptPos mask a else minPos mask ⟨i.val+s-(m+l+1), by
      have := i.isLt
      omega⟩
  have hl (i : Fin (m+l+1)) (hi : i.val < m) :
      f i = minPos mask ⟨i.val, by omega⟩ := dite_eq_left hi
  have hp : f (peak m l) = keptPos mask a := by simp [f, peak]
  have hh (i : Fin (m+l+1)) (hi : m < i.val) :
      f i = minPos mask ⟨i.val+s-(m+l+1), by have := i.isLt; omega⟩ := by
    simp [f, show ¬ i.val < m by omega, show i.val ≠ m by omega]
  apply (contains_peak_iff hr _).mpr
  refine ⟨f, ?_, 0, ?_, ?_⟩
  · intro i j hij
    have hij' : i.val < j.val := hij
    rcases lt_trichotomy i (peak m l) with hi | rfl | hi
    · rcases lt_trichotomy j (peak m l) with hj | rfl | hj
      · rw [hl i hi, hl j hj]
        exact (minPos mask).strictMono hij
      · rw [hl i hi, hp]
        exact left _ hi
      · rw [hl i hi, hh j hj]
        have hj' : m < j.val := hj
        exact (left _ hi).trans (right _ (show s-l ≤ j.val+s-(m+l+1) from by omega))
    · rw [hp, hh j hij]
      have hj : m < j.val := hij
      exact right _ (show s-l ≤ j.val+s-(m+l+1) from by omega)
    · have hj : peak m l < j := hi.trans hij
      rw [hh i hi, hh j hj]
      apply (minPos mask).strictMono
      have hi' : m < i.val := hi
      change i.val+s-(m+l+1) < j.val+s-(m+l+1)
      omega
  · intro i hi
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hl i h]
      exact assemble_min mask v (minPos_mem mask _)
    · rw [hh i h]
      exact assemble_min mask v (minPos_mem mask _)
  · rw [hp, assemble_kept]
    exact Fin.succ_pos _

private theorem assemble_avoids_iff {m l p s k : ℕ} (hr : 0 < m+l)
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    ¬ Contains (peakPattern m l) (assemble mask v) ↔
      (¬ Contains (peakPattern m l) v) ∧ Legal m l ((maskEquiv p s).symm mask) := by
  classical
  constructor
  · intro h
    refine ⟨fun hh => h (kept_transport_occurrence hr mask v hh), ?_⟩
    by_contra hn
    exact h (occurrence_of_not_legal mask v hr hn)
  · rintro ⟨hv, hl⟩ ho
    obtain ⟨f, hf, a, he, hb⟩ := (contains_peak_iff hr _).mp ho
    by_cases ha : a = 0
    · subst a
      exact occurrence_at_min mask v f hf he hb hl
    · exact hv (occurrence_off_min mask v f hf a ha he hb hr)

/-- Ranked Cayley avoiders at a fixed degree and exact alphabet size. -/
public def Avoider (m l n k : ℕ) : Type :=
  {w : RankedWord n k // ¬ Contains (peakPattern m l) w.val}
private def minimumPositions {n k : ℕ} (w : Fin n → Fin (k+1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i = 0
private theorem mem_minimumPositions {n k : ℕ} (w : Fin n → Fin (k+1)) (i : Fin n) :
    i ∈ minimumPositions w ↔ w i = 0 := by
  simp [minimumPositions]
private theorem minimumPositions_assemble {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    minimumPositions (assemble mask v) = mask.val := by
  ext i
  exact (mem_minimumPositions _ _).trans (assemble_zero_iff mask v i)

private noncomputable def readKept {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (w : Fin (p+s) → Fin (k+1))
    (h : minimumPositions w = mask.val) (j : Fin p) : Fin k :=
  (w (keptPos mask j)).pred (fun hz => keptPos_not_mem mask j
    (h ▸ (mem_minimumPositions w _).mpr hz))

private theorem assemble_readKept {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (w : Fin (p+s) → Fin (k+1))
    (h : minimumPositions w = mask.val) : assemble mask (readKept mask w h) = w := by
  funext i
  by_cases hi : i ∈ mask.val
  · rw [assemble_min mask _ hi]
    exact ((mem_minimumPositions w i).mp (h.symm ▸ hi)).symm
  · obtain ⟨j, rfl⟩ := exists_keptPos mask hi
    rw [assemble_kept, readKept, Fin.succ_pred]

private theorem readKept_assemble {p s k : ℕ}
    (mask : Set.powersetCard (Fin (p+s)) s) (v : Fin p → Fin k) :
    readKept mask (assemble mask v) (minimumPositions_assemble mask v) = v := by
  funext j
  apply Fin.ext
  change (assemble mask v (keptPos mask j)).val - 1 = (v j).val
  rw [assemble_kept]
  simp

private abbrev MinimumFiber (m l n k s : ℕ) :=
  {w : Avoider m l n (k+1) // (minimumPositions w.val.val).card = s}
private noncomputable def fiberMaskEquiv {m l p s k : ℕ}
    (hr : 0 < m+l) (hs : 0 < s) :
    MinimumFiber m l (p+s) k s ≃
      Avoider m l p k × {mask : Set.powersetCard (Fin (p+s)) s //
        Legal m l ((maskEquiv p s).symm mask)} where
  toFun w := by
    let mask : Set.powersetCard (Fin (p+s)) s := ⟨minimumPositions w.val.val.val, w.prop⟩
    let v := readKept mask w.val.val.val rfl
    have hw : assemble mask v = w.val.val.val := assemble_readKept mask _ rfl
    have hl := (assemble_avoids_iff hr mask v).mp (hw.symm ▸ w.val.prop)
    have hv := (assemble_surj_iff hs mask v).mp (hw.symm ▸ w.val.val.prop)
    exact (⟨⟨v, hv⟩, hl.1⟩, ⟨mask, hl.2⟩)
  invFun X := by
    let w := assemble X.2.val X.1.val.val
    have hw := (assemble_surj_iff hs X.2.val X.1.val.val).mpr X.1.val.prop
    have ha := (assemble_avoids_iff hr X.2.val X.1.val.val).mpr ⟨X.1.prop, X.2.prop⟩
    exact ⟨⟨⟨w, hw⟩, ha⟩, (congrArg Finset.card (minimumPositions_assemble _ _)).trans X.2.val.prop⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    let mask : Set.powersetCard (Fin (p+s)) s := ⟨minimumPositions w.val.val.val, w.prop⟩
    exact assemble_readKept mask w.val.val.val rfl
  right_inv X := by
    rcases X with ⟨v, mask⟩
    have hm : ∀ (q : Set.powersetCard (Fin (p+s)) s)
        (hq : minimumPositions (assemble mask.val v.val.val) = q.val), q = mask.val :=
      fun q hq => Subtype.ext (hq.symm.trans (minimumPositions_assemble _ _))
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      have hread (q : Set.powersetCard (Fin (p+s)) s)
          (hq : minimumPositions (assemble mask.val v.val.val) = q.val) :
          readKept q (assemble mask.val v.val.val) hq = v.val.val := by
        cases hm q hq
        exact readKept_assemble _ _
      let q : Set.powersetCard (Fin (p+s)) s :=
        ⟨minimumPositions (assemble mask.val v.val.val),
          (congrArg Finset.card (minimumPositions_assemble _ _)).trans mask.val.prop⟩
      exact hread q rfl
    · apply Subtype.ext
      apply Subtype.ext
      exact minimumPositions_assemble _ _

private noncomputable def fiberEquiv {m l n p s k : ℕ} (hr : 0 < m+l)
    (hs : 0 < s) (hlen : p+s=n) :
    MinimumFiber m l n k s ≃
      Avoider m l p k × (Σ j : Fin (min s (m+l-1)+1), Pointing (Fin p) j.val) := by
  subst n
  exact (fiberMaskEquiv hr hs).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.subtypeEquivOfSubtype (p := Legal m l) (maskEquiv p s).symm).trans
        ((compressLegal hr).trans (pointingGaps p (min s (m+l-1))))))

/-- A positive final segment, encoded by its length. The complement is the initial segment. -/
public abbrev Cut (n : ℕ) := {s : Fin (n+1) // 0 < s.val}

/-- The species of avoiders evaluated on a chain of length `n`. -/
public abbrev Avoiders (m l n : ℕ) := Σ k, Avoider m l n k

/-- The empty summand and the ordered sum of positive cuts and multiset pointings.
The initial segment has length `n-s`, and the tail of length `s` has one structure. -/
public abbrev PointedParts (m l n : ℕ) :=
  PLift (n = 0) ⊕ Σ c : Cut n, Σ k,
    Avoider m l (n-c.val.val) k ×
      (Σ j : Fin (min c.val.val (m+l-1)+1), Pointing (Fin (n-c.val.val)) j.val)

private noncomputable def emptyAvoiderEquiv (m l n : ℕ) : Avoider m l n 0 ≃ PLift (n = 0) where
  toFun w := ⟨by
    by_contra h
    exact Fin.elim0 (w.val.val ⟨0, Nat.pos_of_ne_zero h⟩)⟩
  invFun z := by
    have hz := z.down
    subst n
    refine ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, ?_⟩
    rintro ⟨f, _, _⟩
    exact Fin.elim0 (f (peak m l))
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Fin.elim0 (w.val.val i)
  right_inv _ := Subsingleton.elim _ _

private noncomputable def cutOfWord {m l n k : ℕ} (w : Avoider m l n (k+1)) : Cut n :=
  ⟨⟨(minimumPositions w.val.val).card, by
    have h := Finset.card_le_univ (minimumPositions w.val.val)
    rw [Fintype.card_fin] at h
    omega⟩, Finset.card_pos.mpr (by
      obtain ⟨i, hi⟩ := w.val.prop 0
      exact ⟨i, (mem_minimumPositions _ _).mpr hi⟩)⟩

private noncomputable def rankedDecomposition (m l n : ℕ) (hr : 0 < m+l) :
    Avoiders m l n ≃ PointedParts m l n :=
  (Equiv.sigmaNatSucc _).trans (Equiv.sumCongr (emptyAvoiderEquiv m l n)
    ((Equiv.sigmaCongrRight fun k =>
      ((Equiv.sigmaFiberEquiv (@cutOfWord m l n k)).symm).trans
        (Equiv.sigmaCongrRight fun c =>
          ((Equiv.subtypeEquivRight fun w => show cutOfWord w = c ↔
              (minimumPositions w.val.val).card = c.val.val from
            ⟨fun h => congrArg (fun x : Cut n => x.val.val) h,
              fun h => Subtype.ext (Fin.ext h)⟩)).trans
              (fiberEquiv hr c.prop (by have := c.val.isLt; omega)))).trans
      { toFun := fun ⟨k, c, x⟩ => ⟨c, k, x⟩
        invFun := fun ⟨c, k, x⟩ => ⟨k, c, x⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }))

universe u v
private noncomputable def labels (U : Type u) [LinearOrder U] [Fintype U] :
    Fin (Fintype.card U) ≃o U :=
  Fintype.orderIsoFinOfCardEq U rfl
private theorem labels_natural {U : Type u} {V : Type v}
    [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    (e : U ≃o V) (i : Fin (Fintype.card U)) :
    labels V (i.cast (Fintype.card_congr e.toEquiv)) = e (labels U i) := by
  have h : (Fin.castOrderIso (Fintype.card_congr e.toEquiv)).trans (labels V) =
      (labels U).trans e := Subsingleton.elim _ _
  exact congrArg (fun f : Fin (Fintype.card U) ≃o V => f i) h

/-- Cayley structures on an actual finite chain, using its increasing enumeration to test
the scattered pattern. -/
public noncomputable def AvoidersOn (m l : ℕ) (U : Type u) [LinearOrder U] [Fintype U] :=
  Σ k : ℕ, {w : U → Fin k // Function.Surjective w ∧
    ¬ Contains (peakPattern m l) (w ∘ labels U)}

/-- The ordered-product expression on a finite chain. Positions of the initial segment
are represented by their increasing ranks in that segment. -/
public abbrev PartsOn (m l : ℕ) (U : Type u) [Fintype U] :=
  PointedParts m l (Fintype.card U)
private noncomputable def rankWords (m l : ℕ) (U : Type u) [LinearOrder U] [Fintype U] :
    AvoidersOn m l U ≃ Avoiders m l (Fintype.card U) where
  toFun w := ⟨w.1, ⟨⟨w.2.val ∘ labels U, w.2.prop.1.comp (labels U).surjective⟩,
    w.2.prop.2⟩⟩
  invFun w := ⟨w.1, ⟨w.2.val.val ∘ (labels U).symm,
    w.2.val.prop.comp (labels U).symm.surjective, by
      have he : (w.2.val.val ∘ (labels U).symm) ∘ labels U = w.2.val.val := by
        funext i
        simp
      rw [he]
      exact w.2.prop⟩⟩
  left_inv w := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    funext x
    simp
  right_inv w := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp

private theorem cast_contains {m l n n' k : ℕ} (h : n = n') (w : Fin n' → Fin k) :
    Contains (peakPattern m l) (w ∘ Fin.cast h) ↔ Contains (peakPattern m l) w := by
  subst n'
  rfl

/-- Relabel a word by composing it with the inverse increasing bijection. -/
public noncomputable def relabelWord {m l : ℕ} {U : Type u} {V : Type v}
    [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    (e : U ≃o V) (w : AvoidersOn m l U) : AvoidersOn m l V := by
  refine ⟨w.1, w.2.val ∘ e.symm, w.2.prop.1.comp e.symm.surjective, ?_⟩
  intro h
  have hc := (cast_contains (Fintype.card_congr e.toEquiv) _).mpr h
  apply w.2.prop.2
  convert hc using 1
  funext i
  simp [labels_natural e i]

/-- Relabel the ordered product. An increasing bijection preserves the cut and all
initial-segment ranks, so the rank coordinates are transported by cardinal equality. -/
public noncomputable def relabelParts {m l : ℕ} {U : Type u} {V : Type v}
    [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    (e : U ≃o V) (x : PartsOn m l U) : PartsOn m l V :=
  cast (congrArg (PointedParts m l) (Fintype.card_congr e.toEquiv)) x

private theorem rankWords_natural {m l : ℕ} {U : Type u} {V : Type v}
    [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
    (e : U ≃o V) (w : AvoidersOn m l U) :
    (rankWords m l V) (relabelWord e w) =
      cast (congrArg (Avoiders m l) (Fintype.card_congr e.toEquiv)) ((rankWords m l U) w) := by
  have hc {n n' : ℕ} {h : n = n'} (x : Avoiders m l n) (y : Avoiders m l n')
      (hk : x.1 = y.1)
      (hw : ∀ i, (x.2.val.val i).val = (y.2.val.val (i.cast h)).val) :
      y = cast (congrArg (Avoiders m l) h) x := by
    cases h
    rcases x with ⟨k, x⟩
    rcases y with ⟨k', y⟩
    dsimp at hk
    subst k'
    change (⟨k, y⟩ : Avoiders m l n) = ⟨k, x⟩
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Fin.ext (hw i).symm
  apply hc ((rankWords m l U) w) ((rankWords m l V) (relabelWord e w)) rfl
  intro i
  change (w.2.val (labels U i)).val =
    (w.2.val (e.symm (labels V (i.cast (Fintype.card_congr e.toEquiv))))).val
  rw [labels_natural, OrderIso.symm_apply_apply]

private noncomputable def decompositionOn (m l : ℕ) (hr : 0 < m+l)
    (U : Type u) [LinearOrder U] [Fintype U] :
    AvoidersOn m l U ≃ PartsOn m l U :=
  (rankWords m l U).trans (rankedDecomposition m l (Fintype.card U) hr)

/-- Song's Problem 10.5: the all-parameter ordered species equation using multiset
pointings of orders at most `m+l-1`. The equivalences give both inverse laws. -/
public theorem result (m l : ℕ) (hr : 0 < m+l) :
    ∃ family : (U : Type u) → [LinearOrder U] → [Fintype U] →
        AvoidersOn m l U ≃ PartsOn m l U,
      ∀ (U V : Type u) [LinearOrder U] [LinearOrder V] [Fintype U] [Fintype V]
        (e : U ≃o V) (w : AvoidersOn m l U),
        family V (relabelWord e w) = relabelParts e (family U w) := by
  refine ⟨fun U _ _ => decompositionOn m l hr U, ?_⟩
  intro U V _ _ _ _ e w
  change rankedDecomposition m l (Fintype.card V) hr ((rankWords m l V) (relabelWord e w)) =
    relabelParts e (rankedDecomposition m l (Fintype.card U) hr ((rankWords m l U) w))
  rw [rankWords_natural]
  unfold relabelParts
  have natural {n n' : ℕ} (h : n = n') (x : Avoiders m l n) :
      rankedDecomposition m l n' hr (cast (congrArg (Avoiders m l) h) x) =
      cast (congrArg (PointedParts m l) h) (rankedDecomposition m l n hr x) := by
    cases h
    rfl
  exact natural (Fintype.card_congr e.toEquiv) ((rankWords m l U) w)


end D5.S3.Combinatorics.Permutation.Cayley.Song1015
