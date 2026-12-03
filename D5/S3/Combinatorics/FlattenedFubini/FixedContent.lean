/- GID: D5/S3/Combinatorics/FlattenedFubini/FixedContent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FlattenedFubini/FixedContent
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.Hall.Finite, mathlib/module/Mathlib.Data.List.SplitBy]
   utility: none
   digest: Threshold matching gives the fixed-content run spectrum for weak ascents. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.SplitBy
import Mathlib.Data.Multiset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-!
# Fixed-content run spectra of competition rankings

Barrese, Elder, Harris and Simpson, *Enumerating flat Fubini rankings*, §6, question (5).
The packed alphabet is indexed by `Fin m`. A displayed rank is one plus the number of
entries with smaller label. Equal letters stay in a weak ascent.
-/

namespace D5.S3.Combinatorics.FlattenedFubini.FixedContent

open Finset
open scoped BigOperators Classical

variable {m r : ℕ}

/-- Multiplicities in the word on the ordered alphabet. -/
def PackedContent (a : Fin m → ℕ) (w : List (Fin m)) : Prop :=
  ∀ i, w.count i = a i

private theorem countP_eq_sum_count {γ : Type*} [Fintype γ] [DecidableEq γ]
    (p : γ → Prop) [DecidablePred p] (w : List γ) :
    w.countP (fun x ↦ decide (p x)) =
      ∑ i ∈ univ.filter p, w.count i := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.countP_cons, List.count_cons, beq_iff_eq]
    rw [Finset.sum_add_distrib]
    by_cases hx : p x <;> simp [ih, hx]

theorem nested_matching {n : ℕ} {γ : Type*} [DecidableEq γ]
    (pool : Fin n → Finset γ) (hn : Antitone pool)
    (hc : ∀ j : Fin n, n - j.val ≤ (pool j).card) :
    ∃ f : Fin n → γ, Function.Injective f ∧ ∀ j, f j ∈ pool j := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' pool).1
  intro s
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    have hu : s.biUnion pool = pool j := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
        exact hn (Finset.min'_le s i hi) hxi
      · exact Finset.subset_biUnion_of_mem pool (Finset.min'_mem s hs)
    rw [hu]
    have hsub : s ⊆ Ici j := fun i hi ↦ mem_Ici.mpr (Finset.min'_le s i hi)
    exact (Finset.card_le_card hsub).trans (by simpa only [Fin.card_Ici] using hc j)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- Displayed competition rank of an occupied alphabet label. -/
def rank (a : Fin m → ℕ) (i : Fin m) : ℕ :=
  1 + ∑ j ∈ Iio i, a j

theorem rank_strictMono (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) :
    StrictMono (rank a) := by
  intro i j hij
  have he : insert i (Iio i) ⊆ Iio j := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact mem_Iio.mpr hij
    · exact mem_Iio.mpr ((mem_Iio.mp hx).trans hij)
  have hs : (∑ x ∈ insert i (Iio i), a x) ≤ ∑ x ∈ Iio j, a x :=
    Finset.sum_le_sum_of_subset_of_nonneg he (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_insert (by simp)] at hs
  have := ha i
  unfold rank
  omega

/-- An occupied rank is one plus the number of entries at strictly better ranks. -/
def IsCompetition (w : List ℕ) : Prop :=
  ∀ x ∈ w, x = 1 + w.countP (fun y ↦ decide (y < x))

/-- The content read from occupied ranks in increasing order. -/
def HasReducedContent (a : Fin m → ℕ) (w : List ℕ) : Prop :=
  ∃ labels : Fin m → ℕ, StrictMono labels ∧ (∀ i, w.count (labels i) = a i) ∧
    ∀ x ∈ w, ∃ i, labels i = x

private theorem map_preimage {γ δ : Type*} {f : γ → δ} (w : List δ)
    (hw : ∀ x ∈ w, ∃ i, f i = x) : ∃ v : List γ, v.map f = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    obtain ⟨i, rfl⟩ := hw x (by simp)
    obtain ⟨v, rfl⟩ := ih (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy))
    exact ⟨i :: v, rfl⟩

private theorem lower_count_map {g : Fin m → ℕ} (hg : StrictMono g)
    (v : List (Fin m)) (i : Fin m) :
    (v.map g).countP (fun y ↦ decide (y < g i)) =
      ∑ j ∈ Iio i, v.count j := by
  rw [List.countP_map]
  have he : (fun y ↦ decide (g y < g i)) = (fun y ↦ decide (y < i)) := by
    funext y
    simp [hg.lt_iff_lt]
  rw [Function.comp_def, he, countP_eq_sum_count]
  congr 1
  ext j
  simp

private theorem rank_word_valid (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (v : List (Fin m)) (hv : PackedContent a v) :
    IsCompetition (v.map (rank a)) ∧ HasReducedContent a (v.map (rank a)) := by
  have hm := rank_strictMono a ha
  refine ⟨?_, rank a, hm, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rw [lower_count_map hm, Finset.sum_congr rfl (fun j _ ↦ hv j), rank]
  · intro i
    rw [List.count_map_of_injective _ _ hm.injective, hv]
  · intro x hx
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
    exact ⟨i, hi⟩

/-- A competition word has the given content exactly when it is the corresponding
relabeling of a word on the ordered alphabet. -/
theorem rank_word_iff (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (w : List ℕ) :
    IsCompetition w ∧ HasReducedContent a w ↔
      ∃ v : List (Fin m), v.map (rank a) = w ∧ PackedContent a v := by
  constructor
  · rintro ⟨hw, g, hg, hc, hs⟩
    obtain ⟨v, rfl⟩ := map_preimage _ hs
    have hv (i : Fin m) : v.count i = a i := by
      simpa only [List.count_map_of_injective _ _ hg.injective] using hc i
    have he : g = rank a := by
      funext i
      have hi : i ∈ v := List.count_pos_iff.mp (by rw [hv]; exact ha i)
      have hr := hw (g i) (List.mem_map_of_mem hi)
      rw [lower_count_map hg, Finset.sum_congr rfl (fun j _ ↦ hv j)] at hr
      exact hr
    exact ⟨v, by rw [← he], hv⟩
  · rintro ⟨v, rfl, hv⟩
    exact rank_word_valid a ha v hv

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}

/-- The canonical maximal runs, breaking precisely at strict descents. -/
def weakRuns (w : List α) : List (List α) :=
  w.splitBy (fun x y ↦ decide (x ≤ y))

/-- Strict increase of the leaders of successive maximal weak ascent runs. -/
def StrictlyFlattened (w : List α) : Prop :=
  (weakRuns w).Pairwise (fun u v ↦ ∃ hu hv, u.head hu < v.head hv)

private def Attains (a : Fin m → ℕ) (r : ℕ) : Prop :=
  ∃ w : List (Fin m), w ≠ [] ∧ StrictlyFlattened w ∧
    PackedContent a w ∧ (weakRuns w).length = r

/-- The one-based threshold criterion for `r` runs. -/
def Feasible (a : Fin m → ℕ) (r : ℕ) : Prop :=
  1 ≤ r ∧ r ≤ m ∧
    ∀ t : ℕ, 2 ≤ t → t ≤ r →
      2 * (r - t) + 1 ≤ ∑ i ∈ univ.filter (fun i : Fin m ↦ t < i.val + 1), a i

/-- The source's maximal-run conditions exactly characterize the split of a word. -/
private theorem weakRuns_eq_iff (w : List α) (b : List (List α)) :
    weakRuns w = b ↔ w = b.flatten ∧ [] ∉ b ∧
      (∀ u ∈ b, u.Pairwise (· ≤ ·)) ∧
      b.IsChain (fun u v ↦ ∃ hu hv, v.head hv < u.getLast hu) := by
  rw [weakRuns, List.splitBy_eq_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_le,
    List.isChain_iff_pairwise]

private structure Layout (b : Fin r → List α) : Prop where
  nonempty : ∀ i, b i ≠ []
  sorted : ∀ i, (b i).Pairwise (· ≤ ·)
  leaders : StrictMono (fun i ↦ (b i).head (nonempty i))
  descents : ∀ i j, i.val + 1 = j.val →
    (b j).head (nonempty j) < (b i).getLast (nonempty i)

private theorem layout_iff (w : List α) (b : Fin r → List α) :
    Layout b ∧ w = (List.ofFn b).flatten ↔
      weakRuns w = List.ofFn b ∧ StrictlyFlattened w := by
  constructor
  · rintro ⟨hb, hw⟩
    have he : weakRuns w = List.ofFn b := (weakRuns_eq_iff _ _).2
      ⟨hw, by simpa [List.mem_ofFn] using hb.nonempty, by simpa [List.mem_ofFn] using hb.sorted,
        List.isChain_iff_getElem.2 (by
          intro i hi
          simp only [List.getElem_ofFn]
          exact ⟨hb.nonempty _, hb.nonempty _, hb.descents _ _ rfl⟩)⟩
    refine ⟨he, ?_⟩
    rw [StrictlyFlattened, he, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact ⟨hb.nonempty _, hb.nonempty _, hb.leaders hij⟩
  · rintro ⟨he, hl⟩
    obtain ⟨hw, hn, hs, hd⟩ := (weakRuns_eq_iff _ _).1 he
    have hn' (i : Fin r) : b i ≠ [] := fun h ↦
      hn (List.mem_ofFn.mpr ⟨i, h⟩)
    refine ⟨⟨hn', fun i ↦ hs _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_, ?_⟩, hw⟩
    · rw [StrictlyFlattened, he, List.pairwise_iff_getElem] at hl
      intro i j hij
      obtain ⟨hi, hj, hh⟩ := hl i.val j.val
        (by simp) (by simp) hij
      simpa using hh
    · intro i j hij
      obtain ⟨hi, hj, hh⟩ := List.isChain_iff_getElem.1 hd i.val
        (by simp [hij])
      simpa [hij] using hh

private theorem countP_two {γ : Type*} (p : γ → Bool) (w : List γ)
    {x y : γ} (hx : x ∈ w) (hy : y ∈ w) (hne : x ≠ y)
    (px : p x) (py : p y) : 2 ≤ w.countP p := by
  rw [List.countP_eq_length_filter]
  have hx' : x ∈ w.filter p := List.mem_filter.mpr ⟨hx, px⟩
  have hy' : y ∈ w.filter p := List.mem_filter.mpr ⟨hy, py⟩
  cases h : w.filter p with
  | nil => simp [h] at hx'
  | cons z zs =>
    cases zs with
    | nil => simp_all
    | cons t ts => simp

private theorem countP_one {γ : Type*} (p : γ → Bool) (w : List γ)
    {x : γ} (hx : x ∈ w) (px : p x) : 1 ≤ w.countP p :=
  (List.countP_pos_iff.mpr ⟨x, hx, px⟩ : 0 < w.countP p)

private theorem leader_index_le {n : ℕ} {f : Fin n → Fin m} (hf : StrictMono f)
    (i : Fin n) : i.val ≤ (f i).val := by
  let g : ℕ → ℕ := fun j ↦ if hj : j < n then (f ⟨j, hj⟩).val else 0
  have hg (j : ℕ) (hj : j < n) : j ≤ g j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := hf (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ from Fin.lt_def.mpr (by change j < j + 1; omega))
      have hlt : g j < g (j + 1) := by simpa [g, dite_eq_left (show j < n by omega), dite_eq_left hj] using h
      have := ih (by omega)
      omega
  simpa [g, i.isLt] using hg i.val i.isLt

private theorem layout_necessary (a : Fin m → ℕ) (w : List (Fin m))
    (hw : w ≠ []) (ha : ∀ i, w.count i = a i)
    (b : Fin r → List (Fin m)) (hb : Layout b) (hwb : w = (List.ofFn b).flatten) :
    Feasible a r := by
  have hr : 1 ≤ r := by
    by_contra! h
    have : r = 0 := by omega
    subst r
    exact hw (by simpa using hwb)
  refine ⟨hr, by simpa using Fintype.card_le_of_injective _ hb.leaders.injective, ?_⟩
  intro t ht htr
  let ends : Finset (Fin r) := Ico ⟨t - 2, by omega⟩ ⟨r - 1, by omega⟩
  let leaders : Finset (Fin r) := Ioi ⟨t - 1, by omega⟩
  let p : Fin m → Bool := fun i ↦ decide (t < i.val + 1)
  have he (i : Fin r) (hi : i ∈ ends) :
      p ((b i).getLast (hb.nonempty i)) := by
    have hi' : t - 2 ≤ i.val ∧ i.val < r - 1 := by simpa [ends, Fin.le_def, Fin.lt_def] using hi
    let j : Fin r := ⟨i.val + 1, by omega⟩
    have h := leader_index_le hb.leaders j
    have hd := hb.descents i j rfl
    change (i.val + 1) ≤ ((b j).head (hb.nonempty j)).val at h
    change ((b j).head (hb.nonempty j)).val < ((b i).getLast (hb.nonempty i)).val at hd
    exact decide_eq_true (by omega)
  have hl (i : Fin r) (hi : i ∈ leaders) :
      p ((b i).head (hb.nonempty i)) := by
    have hi' : t - 1 < i.val := by simpa [leaders, Fin.lt_def] using hi
    have h := leader_index_le hb.leaders i
    exact decide_eq_true (by omega)
  have hcount (i : Fin r) :
      (if i ∈ ends then 1 else 0) + (if i ∈ leaders then 1 else 0) ≤ (b i).countP p := by
    by_cases hie : i ∈ ends <;> by_cases hil : i ∈ leaders <;> simp only [hie, hil, ite_true, ite_false]
    · have hi' : t - 2 ≤ i.val ∧ i.val < r - 1 := by
        simpa [ends, Fin.le_def, Fin.lt_def] using hie
      let j : Fin r := ⟨i.val + 1, by omega⟩
      have hne := (hb.leaders (show i < j from Fin.lt_def.mpr (by change i.val < i.val + 1; omega))).trans
        (hb.descents i j rfl)
      exact countP_two p _ (List.head_mem _) (List.getLast_mem _) hne.ne (hl i hil) (he i hie)
    · simpa using countP_one p _ (List.getLast_mem _) (he i hie)
    · simpa using countP_one p _ (List.head_mem _) (hl i hil)
    · simp
  have htotal := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ ↦ hcount i)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at htotal
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at htotal
  have hcardE : ends.card = r - 1 - (t - 2) := Fin.card_Ico _ _
  have hcardL : leaders.card = r - 1 - (t - 1) := Fin.card_Ioi _
  rw [hcardE, hcardL] at htotal
  have hwcount : w.countP p = ∑ i, (b i).countP p := by
    rw [hwb, List.countP_flatten, List.map_ofFn, Fin.sum_ofFn]
    rfl
  rw [← hwcount, countP_eq_sum_count (fun i : Fin m ↦ t < i.val + 1) w,
    Finset.sum_congr rfl (fun i _ ↦ ha i)] at htotal
  exact (show 2 * (r - t) + 1 ≤ r - 1 - (t - 2) + (r - 1 - (t - 1)) by omega).trans htotal

private theorem feasible_of_attains (a : Fin m → ℕ) (h : Attains a r) : Feasible a r := by
  obtain ⟨w, hw, hf, ha, hr⟩ := h
  subst r
  let b := (weakRuns w).get
  have he : List.ofFn b = weakRuns w := List.ofFn_get _
  obtain ⟨hb, hwb⟩ := (layout_iff w b).2 ⟨he.symm, hf⟩
  exact layout_necessary a w hw ha b hb hwb

private abbrev Token (a : Fin m → ℕ) := Σ i : Fin m, Fin (a i)

private theorem token_card (a : Fin m → ℕ) (p : Fin m → Prop) [DecidablePred p] :
    (univ.filter (fun x : Token a ↦ p x.1)).card = ∑ i ∈ univ.filter p, a i := by
  have he : (univ.filter (fun x : Token a ↦ p x.1)) =
      (univ.filter p).sigma (fun _ ↦ univ) := by
    ext x
    simp
  rw [he, Finset.card_sigma]
  simp

private theorem feasible_succ (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (hr : Feasible a (k + 1)) : Attains a (k + 1) := by
  classical
  let label (i : Fin (k + 1)) : Fin m := ⟨i.val, i.isLt.trans_le hr.2.1⟩
  let lead (i : Fin (k + 1)) : Token a := ⟨label i, ⟨0, ha (label i)⟩⟩
  have hlead : Function.Injective lead := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Token a ↦ x.1.val) h)
  let reserved : Finset (Token a) := univ.image lead
  let high (j : Fin k) : Finset (Token a) :=
    univ.filter (fun x ↦ j.val + 1 < x.1.val)
  let pool (j : Fin k) : Finset (Token a) := high j \ reserved
  have hanti : Antitone pool := by
    intro i j hij x hx
    simp only [pool, high, mem_sdiff, mem_filter, mem_univ, true_and] at hx ⊢
    have hij' : i.val ≤ j.val := hij
    exact ⟨by omega, hx.2⟩
  have hpool (j : Fin k) : k - j.val ≤ (pool j).card := by
    have hinter : reserved ∩ high j = (Ioi j.succ).image lead := by
      ext x
      simp only [reserved, high, mem_inter, mem_image, mem_univ, mem_filter,
        mem_Ioi, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, rfl⟩, hi⟩
    change k - j.val ≤ (high j \ reserved).card
    rw [Finset.card_sdiff, hinter, Finset.card_image_of_injective _ hlead, Fin.card_Ioi]
    unfold high
    rw [token_card a (fun i : Fin m ↦ j.val + 1 < i.val)]
    have hs := hr.2.2 (j.val + 2) (by omega) (by have := j.isLt; omega)
    have he : univ.filter (fun i : Fin m ↦ j.val + 2 < i.val + 1) =
        univ.filter (fun i : Fin m ↦ j.val + 1 < i.val) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [he] at hs
    simp only [Fin.val_succ] at *
    omega
  obtain ⟨ending, hending, hend⟩ := nested_matching pool hanti hpool
  have hendTop (j : Fin k) : j.val + 1 < (ending j).1.val :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hend j)).1).2
  have hendFree (j : Fin k) : ending j ∉ reserved := (Finset.mem_sdiff.mp (hend j)).2
  -- Reserved leaders and matched ends have their own buckets. Unused tokens go to the first.
  let owner (x : Token a) : Fin (k + 1) :=
    if h : ∃ i, lead i = x then h.choose
    else if h : ∃ j, ending j = x then h.choose.castSucc
    else 0
  have hownerLead (i : Fin (k + 1)) : owner (lead i) = i := by
    have h : ∃ j, lead j = lead i := ⟨i, rfl⟩
    simp only [owner, dite_eq_left h]
    exact hlead h.choose_spec
  have hownerEnd (j : Fin k) : owner (ending j) = j.castSucc := by
    have hn : ¬ ∃ i, lead i = ending j := by simpa [reserved] using hendFree j
    have h : ∃ i, ending i = ending j := ⟨j, rfl⟩
    simp only [owner, dite_eq_right hn, dite_eq_left h]
    exact congrArg Fin.castSucc (hending h.choose_spec)
  have hownerLower (x : Token a) : (owner x).val ≤ x.1.val := by
    by_cases hl : ∃ i, lead i = x
    · obtain ⟨i, rfl⟩ := hl
      rw [hownerLead]
    · by_cases he : ∃ j, ending j = x
      · obtain ⟨j, rfl⟩ := he
        rw [hownerEnd]
        exact (Nat.le_succ j.val).trans (hendTop j).le
      · simp [owner, hl, he]
  let bucket (i : Fin (k + 1)) : Finset (Token a) := univ.filter (fun x ↦ owner x = i)
  let b (i : Fin (k + 1)) : List (Fin m) :=
    ((bucket i).val.map Sigma.fst).sort (· ≤ ·)
  have hmem (i : Fin (k + 1)) (y : Fin m) :
      y ∈ b i ↔ ∃ x : Token a, owner x = i ∧ x.1 = y := by
    simp [b, bucket, Multiset.mem_sort, and_comm]
  have hsorted (i : Fin (k + 1)) : (b i).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hleaderMem (i : Fin (k + 1)) : label i ∈ b i :=
    (hmem i _).2 ⟨lead i, hownerLead i, rfl⟩
  have hn (i : Fin (k + 1)) : b i ≠ [] := List.ne_nil_of_mem (hleaderMem i)
  have hhead (i : Fin (k + 1)) : (b i).head (hn i) = label i := by
    apply le_antisymm ((hsorted i).rel_head (hleaderMem i))
    obtain ⟨x, hx, hxy⟩ := (hmem i _).1 (List.head_mem (hn i))
    rw [← hxy]
    exact Fin.le_def.mpr (by simpa [hx, label] using hownerLower x)
  have hb : Layout b := by
    refine ⟨hn, hsorted, ?_, ?_⟩
    · intro i j hij
      change (b i).head (hn i) < (b j).head (hn j)
      rw [hhead, hhead]
      exact Fin.lt_def.mpr hij
    · intro i j hij
      let e : Fin k := ⟨i.val, by have := j.isLt; omega⟩
      have he : e.castSucc = i := Fin.ext rfl
      have hm : (ending e).1 ∈ b i := (hmem i _).2 ⟨ending e, (hownerEnd e).trans he, rfl⟩
      rw [hhead]
      exact (Fin.lt_def.mpr (by simpa [label, e, hij] using hendTop e)).trans_le
        ((hsorted i).rel_getLast hm)
  let w := (List.ofFn b).flatten
  obtain ⟨hwrun, hwflat⟩ := (layout_iff w b).1 ⟨hb, rfl⟩
  refine ⟨w, ?_, hwflat, ?_, by simp [hwrun]⟩
  · intro h
    have hnil : ([] : List (List (Fin m))) = List.ofFn b := by simp [h, weakRuns] at hwrun
    have := congrArg List.length hnil
    simp at this
  · intro y
    have hcounts (i : Fin (k + 1)) :
        (b i).count y = ((univ.filter (fun x : Token a ↦ x.1 = y)).filter
          (fun x ↦ owner x = i)).card := by
      rw [← Multiset.coe_count]
      simp [b, bucket, Multiset.count_map, ← Finset.filter_val, Finset.filter_filter, and_comm, eq_comm (a := y)]
    have htotal := Finset.sum_card_fiberwise_eq_card_filter
      (univ.filter (fun x : Token a ↦ x.1 = y)) (univ : Finset (Fin (k + 1))) owner
    simp only [Finset.mem_univ, Finset.filter_true] at htotal
    have hsingle : univ.filter (fun i : Fin m ↦ i = y) = {y} := by
      ext i
      simp
    rw [token_card a (fun i : Fin m ↦ i = y), hsingle, Finset.sum_singleton] at htotal
    change (List.ofFn b).flatten.count y = a y
    rw [List.count_flatten, List.map_ofFn, Fin.sum_ofFn]
    simpa only [Function.comp_apply, hcounts] using htotal

/-- A run count is attained on the ordered alphabet precisely when every threshold passes. -/
private theorem attains_iff (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) :
    Attains a r ↔ Feasible a r := by
  refine ⟨feasible_of_attains a, fun h ↦ ?_⟩
  cases r with
  | zero => have := h.1; omega
  | succ k => exact feasible_succ a ha h

/-- Strictly increasing relabeling preserves every maximal run. -/
private theorem weakRuns_map {g : α → β} (hg : StrictMono g) (w : List α) :
    weakRuns (w.map g) = (weakRuns w).map (List.map g) := by
  obtain ⟨hw, hn, hs, hd⟩ := (weakRuns_eq_iff w _).1 rfl
  apply (weakRuns_eq_iff _ _).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, ← hw]
  · simpa using hn
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (hs u hu).map _ (fun _ _ h ↦ hg.monotone h)
  · rw [List.isChain_map]
    refine hd.imp ?_
    rintro u v ⟨hu, hv, huv⟩
    exact ⟨by simpa using hu, by simpa using hv, by simpa using hg huv⟩

private theorem strictlyFlattened_map_iff {g : α → β} (hg : StrictMono g) (w : List α) :
    StrictlyFlattened (w.map g) ↔ StrictlyFlattened w := by
  rw [StrictlyFlattened, weakRuns_map hg, List.pairwise_map, StrictlyFlattened]
  apply List.Pairwise.iff
  intro u v
  constructor
  · rintro ⟨hu, hv, h⟩
    exact ⟨by simpa using hu, by simpa using hv, hg.lt_iff_lt.mp (by simpa using h)⟩
  · rintro ⟨hu, hv, h⟩
    exact ⟨by simpa using hu, by simpa using hv, by simpa using hg h⟩

def CompetitionAttains (a : Fin m → ℕ) (r : ℕ) : Prop :=
  ∃ w : List ℕ, w ≠ [] ∧ IsCompetition w ∧ HasReducedContent a w ∧
    StrictlyFlattened w ∧ (weakRuns w).length = r

/-- Actual one-based competition rank words satisfy the full fixed-content criterion. -/
theorem competition_attains_iff (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) :
    CompetitionAttains a r ↔ Feasible a r := by
  rw [← attains_iff a ha]
  have hm := rank_strictMono a ha
  constructor
  · rintro ⟨w, hn, hw, hc, hf, hr⟩
    obtain ⟨v, rfl, hv⟩ := (rank_word_iff a ha w).mp ⟨hw, hc⟩
    exact ⟨v, by simpa using hn, (strictlyFlattened_map_iff hm v).mp hf,
      hv, by simpa [weakRuns_map hm] using hr⟩
  · rintro ⟨v, hn, hf, hv, hr⟩
    obtain ⟨hc, hs⟩ := (rank_word_iff a ha _).mpr ⟨v, rfl, hv⟩
    exact ⟨v.map (rank a), by simpa using hn, hc, hs,
      (strictlyFlattened_map_iff hm v).mpr hf, by simpa [weakRuns_map hm] using hr⟩

private theorem feasible_of_le (a : Fin m → ℕ) {R : ℕ} (hR : Feasible a R)
    (hp : 1 ≤ r) (hr : r ≤ R) : Feasible a r := by
  refine ⟨hp, hr.trans hR.2.1, fun t ht htr ↦ ?_⟩
  have h := hR.2.2 t ht (htr.trans hr)
  omega

/-- The feasible counts and the attainable counts form the same nonempty initial interval. -/
theorem competition_run_spectrum (a : Fin m → ℕ) (hm : 1 ≤ m)
    (ha : ∀ i, 0 < a i) :
    ∃ R : ℕ, Feasible a R ∧ (∀ s, Feasible a s → s ≤ R) ∧
      ∀ s : ℕ, CompetitionAttains a s ↔ 1 ≤ s ∧ s ≤ R := by
  classical
  let counts := (range (m + 1)).filter (Feasible a)
  have h1 : Feasible a 1 := ⟨le_rfl, hm, by intro t; omega⟩
  have hn : counts.Nonempty := ⟨1, by simp [counts, h1, show 1 < m + 1 by omega]⟩
  let R := counts.max' hn
  have hR : Feasible a R := (Finset.mem_filter.mp (counts.max'_mem hn)).2
  have hmax (s : ℕ) (hs : Feasible a s) : s ≤ R :=
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hs.2.1; omega), hs⟩)
  refine ⟨R, hR, hmax, fun s ↦ (competition_attains_iff a ha).trans ?_⟩
  exact ⟨fun hs ↦ ⟨hs.1, hmax s hs⟩, fun hs ↦ feasible_of_le a hR hs.1 hs.2⟩

end D5.S3.Combinatorics.FlattenedFubini.FixedContent
