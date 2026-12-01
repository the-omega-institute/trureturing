/- GID: D5/S3/Combinatorics/FlattenedFubini/StrictFixedContent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FlattenedFubini/StrictFixedContent
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Data.List.SplitBy]
   utility: none
   digest: Threshold matching and row capacity give the fixed-content run spectrum for strict ascents. -/

import D5.S3.Combinatorics.FlattenedFubini.FixedContent
import Mathlib.Data.Finset.Sort

/-!
# The fixed-content spectrum for strict ascents

Barrese, Elder, Harris and Simpson, *Enumerating flat Fubini rankings*, §6, question (6).
A tie at a junction starts a new run. Within each run, every label appears at most once.
-/

namespace D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent

open D5.S3.Combinatorics.FlattenedFubini.FixedContent
open Finset
open scoped BigOperators

variable {m r : ℕ}

variable {α β : Type*}

/-- The canonical maximal contiguous strict-ascent runs of a word. -/
def runs [LinearOrder α] (w : List α) : List (List α) :=
  w.splitBy fun x y => decide (x < y)

/-- The leaders of successive maximal runs increase strictly. -/
def Flat [LinearOrder α] (w : List α) : Prop :=
  ((runs w).filterMap List.head?).Pairwise (· < ·)

/-- Maximality at a junction, including a tie. -/
private def Break [LinearOrder α] (u v : List α) : Prop :=
  ∃ hu : u ≠ [], ∃ hv : v ≠ [], v.head hv ≤ u.getLast hu

private theorem runs_eq_iff [LinearOrder α] {w : List α} {rs : List (List α)} :
    runs w = rs ↔
      w = rs.flatten ∧ [] ∉ rs ∧
      (∀ s ∈ rs, s.Pairwise (· < ·)) ∧ rs.IsChain Break := by
  rw [runs, List.splitBy_eq_iff]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      ⟨List.IsChain.pairwise, List.Pairwise.isChain⟩

/-- The largest multiplicity. -/
def maxMultiplicity (a : Fin m → ℕ) : ℕ := univ.sup a

/-- The number of copies at or above a zero-indexed threshold. -/
def tail (a : Fin m → ℕ) (t : ℕ) : ℕ :=
  ∑ i : Fin m, if t ≤ i.val then a i else 0

/-- The inequalities in the source numbering, where `t` starts at 2. -/
def Spectrum (a : Fin m → ℕ) (r : ℕ) : Prop :=
  maxMultiplicity a ≤ r ∧ r ≤ m ∧
    ∀ t : ℕ, 2 ≤ t → t ≤ r → 2 * (r - t + 1) ≤ tail a (t - 1)

private theorem maxMultiplicity_le (a : Fin m → ℕ) {n : ℕ} :
    maxMultiplicity a ≤ n ↔ ∀ i, a i ≤ n := by
  simp [maxMultiplicity, Finset.sup_le_iff]

/-- An incidence representation of the runs, used in both directions of the proof. -/
private structure Rows (m r : ℕ) where
  cells : Fin r → Finset (Fin m)
  leader : Fin r → Fin m
  leader_mem : ∀ j, leader j ∈ cells j
  leader_le : ∀ j i, i ∈ cells j → leader j ≤ i
  leaders_increasing : StrictMono leader
  junction : ∀ (j : Fin r) (h : j.val + 1 < r),
    ∃ i ∈ cells j, leader ⟨j.val + 1, h⟩ ≤ i

private def rowCount (cells : Fin r → Finset (Fin m)) (i : Fin m) : ℕ :=
  (univ.filter fun j => i ∈ cells j).card

private theorem count_flatten_ofFn (ss : Fin r → List (Fin m)) (i : Fin m) :
    (List.ofFn ss).flatten.count i = ∑ j, (ss j).count i := by
  induction r with
  | zero => simp [List.ofFn_zero]
  | succ r ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.count_append, Fin.sum_univ_succ, ih]

private theorem rowCount_eq_count (ss : Fin r → List (Fin m))
    (hn : ∀ j, (ss j).Nodup) (i : Fin m) :
    (List.ofFn ss).flatten.count i = rowCount (List.toFinset ∘ ss) i := by
  rw [count_flatten_ofFn, rowCount, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i ∈ ss j
  · simp [hi, List.count_eq_one_of_mem (hn j) hi]
  · simp [hi, List.count_eq_zero_of_not_mem hi]

private theorem head_le_of_pairwise [LinearOrder α] {s : List α} {h : s ≠ []}
    (hs : s.Pairwise (· < ·)) {x : α} (hx : x ∈ s) : s.head h ≤ x := by
  cases s with
  | nil => contradiction
  | cons a as =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hs).1 x hx).le

private theorem mem_le_last [LinearOrder α] {s : List α} {h : s ≠ []}
    (hs : s.Pairwise (· ≤ ·)) {x : α} (hx : x ∈ s) : x ≤ s.getLast h :=
  hs.rel_getLast hx

private theorem filterMap_ofFn_some {f : Fin r → α} {g : Fin r → β} {p : α → Option β}
    (h : ∀ j, p (f j) = some (g j)) :
    (List.ofFn f).filterMap p = List.ofFn g := by
  induction r with
  | zero => simp
  | succ r ih => rw [List.ofFn_succ, List.ofFn_succ, List.filterMap_cons, h, ih (fun j => h j.succ)]

private theorem rows_of_word (w : List (Fin m)) (hf : Flat w) (a : Fin m → ℕ)
    (hc : PackedContent a w) :
    ∃ B : Rows m (runs w).length, ∀ i, rowCount B.cells i = a i := by
  let rs := runs w
  let ss : Fin rs.length → List (Fin m) := rs.get
  have hs : List.ofFn ss = rs := List.ofFn_get rs
  obtain ⟨hw, hne, hinc, hj⟩ := (runs_eq_iff (w := w) (rs := rs)).mp rfl
  have hn (j : Fin rs.length) : ss j ≠ [] :=
    fun h => hne (h ▸ List.get_mem rs j)
  have hp (j : Fin rs.length) : (ss j).Pairwise (· < ·) := hinc _ (List.get_mem rs j)
  let first (j : Fin rs.length) := (ss j).head (hn j)
  have hheads : List.ofFn first = rs.filterMap List.head? := by
    calc
      List.ofFn first = (List.ofFn ss).filterMap List.head? :=
        (filterMap_ofFn_some (fun j => List.head?_eq_some_head (hn j))).symm
      _ = rs.filterMap List.head? := congrArg (List.filterMap List.head?) hs
  have hm : StrictMono first := by
    unfold Flat at hf
    change (rs.filterMap List.head?).Pairwise (· < ·) at hf
    rw [← hheads, List.pairwise_ofFn] at hf
    exact hf
  refine ⟨⟨List.toFinset ∘ ss, first, ?_, ?_, hm, ?_⟩, ?_⟩
  · intro j
    exact List.mem_toFinset.mpr (List.head_mem (hn j))
  · intro j i hi
    exact head_le_of_pairwise (hp j) (List.mem_toFinset.mp hi)
  · intro j hj'
    rw [List.isChain_iff_getElem] at hj
    obtain ⟨hu, hv, hle⟩ := hj j.val hj'
    exact ⟨(ss j).getLast (hn j), List.mem_toFinset.mpr (List.getLast_mem _), hle⟩
  · intro i
    rw [← rowCount_eq_count ss (fun j => (hp j).imp fun h => ne_of_lt h), hs, ← hw]
    exact hc i

private theorem word_of_rows (a : Fin m → ℕ) (B : Rows m r)
    (hc : ∀ i, rowCount B.cells i = a i) (hr : 0 < r) :
    ∃ w : List (Fin m), w ≠ [] ∧ PackedContent a w ∧ Flat w ∧ (runs w).length = r := by
  let ss (j : Fin r) := (B.cells j).sort
  let rs := List.ofFn ss
  have hn (j : Fin r) : ss j ≠ [] := by
    have h := (Finset.mem_sort (s := B.cells j) (· ≤ ·)).mpr (B.leader_mem j)
    exact List.ne_nil_of_mem h
  have hfirst (j : Fin r) : (ss j).head (hn j) = B.leader j := by
    apply le_antisymm
    · exact (Finset.pairwise_sort (B.cells j) (· ≤ ·)).rel_head
        ((Finset.mem_sort (s := B.cells j) (· ≤ ·)).mpr (B.leader_mem j))
    · exact B.leader_le j _ ((Finset.mem_sort (s := B.cells j) (· ≤ ·)).mp (List.head_mem (hn j)))
  have hp (j : Fin r) : (ss j).Pairwise (· < ·) := by
    exact ((Finset.pairwise_sort (B.cells j) (· ≤ ·)).and
      (Finset.sort_nodup (B.cells j) (· ≤ ·))).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hhead : rs.filterMap List.head? = List.ofFn B.leader := by
    exact filterMap_ofFn_some (f := ss) (g := B.leader)
      (fun j => (List.head?_eq_some_head (hn j)).trans (congrArg some (hfirst j)))
  have hcanon : runs rs.flatten = rs := by
    refine runs_eq_iff.mpr ⟨rfl, ?_, ?_, ?_⟩
    · simpa [rs, List.mem_ofFn] using hn
    · simpa [rs, List.forall_mem_ofFn_iff] using hp
    · rw [List.isChain_iff_getElem]
      intro j hj
      have hj' : j + 1 < r := by simpa [rs] using hj
      let k : Fin r := ⟨j, by omega⟩
      simp only [rs, List.getElem_ofFn]
      change Break (ss k) (ss ⟨j + 1, hj'⟩)
      obtain ⟨i, hi, hbound⟩ := B.junction k hj'
      refine ⟨hn _, hn _, ?_⟩
      rw [hfirst]
      exact hbound.trans (mem_le_last (Finset.pairwise_sort _ _)
        ((Finset.mem_sort (s := B.cells k) (· ≤ ·)).mpr hi))
  refine ⟨rs.flatten, ?_, ?_, ?_, by rw [hcanon]; simp [rs]⟩
  · intro h
    have hrs : rs = [] := by simpa [h, runs] using hcanon.symm
    have := congrArg List.length hrs
    simp [rs] at this
    omega
  · intro i
    rw [show rs = List.ofFn ss from rfl, rowCount_eq_count ss (fun j => Finset.sort_nodup _ _)]
    simpa [ss, Function.comp_def] using hc i
  · rw [Flat, hcanon, hhead, List.pairwise_ofFn]
    exact B.leaders_increasing

private theorem Rows.index_le_leader (B : Rows m r) (j : Fin r) :
    j.val ≤ (B.leader j).val := by
  have hsub : (Iic j).image B.leader ⊆ Iic (B.leader j) := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    exact mem_Iic.mpr (B.leaders_increasing.monotone (mem_Iic.mp hk))
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ B.leaders_increasing.injective, Fin.card_Iic, Fin.card_Iic] at hcard
  omega

private theorem Rows.admissible (B : Rows m r) (i : Fin m) :
    rowCount B.cells i ≤ i.val + 1 := by
  rw [rowCount, ← card_image_of_injective _ B.leaders_increasing.injective, ← Fin.card_Iic i]
  apply card_le_card
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact mem_Iic.mpr (B.leader_le j i (mem_filter.mp hj).2)

private theorem Rows.tail_bound (B : Rows m r) {t : ℕ} (ht : 0 < t) (htr : t < r) :
    2 * (r - t) ≤ tail (rowCount B.cells) t := by
  classical
  let hiRows := Ici (⟨t, htr⟩ : Fin r)
  have hhi (j : Fin r) (hj : j ∈ hiRows) : t ≤ j.val :=
    (mem_Ici.mp hj : (⟨t, htr⟩ : Fin r) ≤ j)
  let predRow (j : Fin r) : Fin r := ⟨j.val - 1, by have := j.isLt; omega⟩
  let peak (j : Fin r) : Fin m :=
    if hj : 0 < j.val then
      Classical.choose (B.junction (predRow j) (by have := j.isLt; simp [predRow]; omega))
    else B.leader j
  have hpeak (j : Fin r) (hj : j ∈ hiRows) :
      peak j ∈ B.cells (predRow j) ∧ B.leader j ≤ peak j := by
    have hjt : t ≤ j.val := hhi j hj
    have hj0 : 0 < j.val := by omega
    have h := Classical.choose_spec
      (B.junction (predRow j) (by have := j.isLt; simp [predRow]; omega))
    have he : (⟨(predRow j).val + 1, by have := j.isLt; simp [predRow]; omega⟩ : Fin r) = j :=
      Fin.ext (by simp [predRow]; omega)
    simpa [peak, hj0, he] using h
  -- The two sets count distinct letter positions, even if the endpoint and the
  -- following leader carry the same letter.
  let heads : Finset (Σ _ : Fin m, Fin r) := hiRows.image fun j => ⟨B.leader j, j⟩
  let ends : Finset (Σ _ : Fin m, Fin r) := hiRows.image fun j => ⟨peak j, predRow j⟩
  let highPositions := (univ : Finset (Fin m)).sigma fun i =>
    if t ≤ i.val then univ.filter (fun j => i ∈ B.cells j) else ∅
  have hh : heads.card = r - t := by
    dsimp only [heads]
    rw [card_image_of_injective, Fin.card_Ici]
    intro i j hij
    exact congrArg (fun p : Σ _ : Fin m, Fin r => p.2) hij
  have he : ends.card = r - t := by
    dsimp only [ends]
    rw [card_image_of_injOn, Fin.card_Ici]
    intro i hi j hj hij
    have hi' : t ≤ i.val := hhi i hi
    have hj' : t ≤ j.val := hhi j hj
    have hv := congrArg (fun p : Σ _ : Fin m, Fin r => p.2.val) hij
    apply Fin.ext
    simp only [predRow] at hv
    omega
  have hdis : Disjoint heads ends := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, hj, h⟩ := mem_image.mp hq
    have h₁ : peak j = B.leader i := congrArg Sigma.fst h
    have h₂ : predRow j = i := congrArg (fun p : Σ _ : Fin m, Fin r => p.2) h
    have hjt : t ≤ j.val := hhi j hj
    have hij : i < j := by
      rw [← h₂]
      change j.val - 1 < j.val
      omega
    exact (not_le_of_gt (B.leaders_increasing hij)) (h₁ ▸ (hpeak j hj).2)
  have hsub : heads ∪ ends ⊆ highPositions := by
    intro p hp
    have enter (i : Fin m) (j : Fin r) (ht : t ≤ i.val) (hj : i ∈ B.cells j) :
        (⟨i, j⟩ : Σ _ : Fin m, Fin r) ∈ highPositions := by
      simp [highPositions, ht, hj]
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      exact enter _ _ ((hhi j hj).trans (B.index_le_leader j))
        (B.leader_mem j)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
      exact enter _ _
        (((hhi j hj).trans (B.index_le_leader j)).trans (hpeak j hj).2)
        (hpeak j hj).1
  have hcard : highPositions.card = tail (rowCount B.cells) t := by
    dsimp only [highPositions]
    rw [card_sigma, tail]
    apply sum_congr rfl
    intro i _
    by_cases hi : t ≤ i.val <;> simp [hi, rowCount]
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis, hh, he, hcard] at h
  omega

private theorem Rows.spectrum (B : Rows m r) : Spectrum (rowCount B.cells) r := by
  refine ⟨(maxMultiplicity_le _).mpr ?_, ?_, ?_⟩
  · intro i
    simpa [rowCount] using
      (card_filter_le (univ : Finset (Fin r)) (fun j => i ∈ B.cells j))
  · simpa using Fintype.card_le_of_injective _ B.leaders_increasing.injective
  · intro t ht htr
    have h := B.tail_bound (t := t - 1) (by omega) (by omega)
    have he : r - (t - 1) = r - t + 1 := by omega
    simpa only [he] using h

private theorem card_fin_band {n lo hi : ℕ} (hh : hi ≤ n) :
    (univ.filter fun j : Fin n => lo ≤ j.val ∧ j.val < hi).card = hi - lo := by
  rw [← Nat.card_Ico]
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    exact mem_Ico.mpr (mem_filter.mp hj).2
  · intro i _ j _ h
    exact Fin.ext h
  · intro j hj
    have h := mem_Ico.mp hj
    exact ⟨⟨j, h.2.trans_le hh⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

private def reserved (r : ℕ) (i : Fin m) : ℕ := if i.val < r then 1 else 0

private def residual (a : Fin m → ℕ) (r : ℕ) (i : Fin m) : ℕ :=
  a i - reserved r i

private def pool (a : Fin m → ℕ) (r t : ℕ) : Finset (Σ i, Fin (residual a r i)) :=
  univ.sigma fun i => if t ≤ i.val then univ else ∅

private theorem card_pool_add (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (hrm : r ≤ m) (t : ℕ) :
    (pool a r t).card + (r - t) = tail a t := by
  rw [pool, card_sigma, ← card_fin_band (n := m) (lo := t) hrm, card_filter, ← sum_add_distrib, tail]
  apply sum_congr rfl
  intro i _
  by_cases ht : t ≤ i.val
  · rw [ite_eq_left ht, card_univ, Fintype.card_fin]
    by_cases hr : i.val < r
    · have h := ha i
      simp [ht, hr, residual, reserved]
      omega
    · simp [ht, hr, residual, reserved]
  · simp [ht]

private theorem match_peaks (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) (hs : Spectrum a r) :
    ∃ f : Fin (r - 1) → (Σ i, Fin (residual a r i)),
      Function.Injective f ∧ ∀ j, j.val + 1 ≤ (f j).1.val := by
  classical
  let pools (j : Fin (r - 1)) := pool a r (j.val + 1)
  have hanti : Antitone pools := by
    intro i j hij x hx
    have hij' : i.val ≤ j.val := hij
    have hx' : j.val + 1 ≤ x.1.val := by
      by_contra h
      simp [pools, pool, h] at hx
    simp [pools, pool, show i.val + 1 ≤ x.1.val by omega]
  have hsize (j : Fin (r - 1)) : r - 1 - j.val ≤ (pools j).card := by
    have hj : j.val + 2 ≤ r := by have := j.isLt; omega
    have htail := hs.2.2 (j.val + 2) (by omega) hj
    have hpool := card_pool_add a ha hs.2.1 (j.val + 1)
    change r - 1 - j.val ≤ (pool a r (j.val + 1)).card
    have ht : j.val + 2 - 1 = j.val + 1 := by omega
    rw [ht, ← hpool] at htail
    omega
  obtain ⟨f, hinj, hf⟩ := nested_matching pools hanti hsize
  refine ⟨f, hinj, fun j => ?_⟩
  have h := hf j
  by_contra hn
  simp [pools, pool, hn] at h

private theorem extend_columns (a : Fin m → ℕ) (hrm : r ≤ m)
    (ha : ∀ i, 0 < a i) (hadm : ∀ i, a i ≤ i.val + 1)
    (hamax : ∀ i, a i ≤ r)
    (f : Fin (r - 1) → (Σ i, Fin (residual a r i)))
    (hinj : Function.Injective f) (hpeak : ∀ j, j.val + 1 ≤ (f j).1.val) :
    ∃ columns : Fin m → Finset (Fin r),
      (∀ i, (columns i).card = a i) ∧
      (∀ (i : Fin m) (j : Fin r), j ∈ columns i → j.val ≤ i.val) ∧
      (∀ j : Fin r, j ∈ columns ⟨j.val, j.isLt.trans_le hrm⟩) ∧
      (∀ (j : Fin r) (hj : j.val < r - 1), j ∈ columns (f ⟨j.val, hj⟩).1) := by
  classical
  let embed : Fin (r - 1) ↪ Fin r :=
    ⟨fun j => ⟨j.val, j.isLt.trans_le (Nat.sub_le ..)⟩,
      fun _ _ h => Fin.ext (congrArg (fun j : Fin r => j.val) h)⟩
  let eligible (i : Fin m) : Finset (Fin r) := univ.filter fun j => j.val ≤ i.val
  let leaderRows (i : Fin m) : Finset (Fin r) := univ.filter fun j => j.val = i.val
  let peakJobs (i : Fin m) : Finset (Fin (r - 1)) := univ.filter fun j => (f j).1 = i
  let forced (i : Fin m) := leaderRows i ∪ (peakJobs i).map embed
  have hleader (i : Fin m) : (leaderRows i).card = reserved r i := by
    by_cases h : i.val < r
    · have he : leaderRows i = {⟨i.val, h⟩} := by
        ext j
        simp [leaderRows, Fin.ext_iff]
      simp [he, reserved, h]
    · have he : leaderRows i = ∅ := by
        ext j
        have : j.val ≠ i.val := by have := j.isLt; omega
        simp [leaderRows, this]
      simp [he, reserved, h]
  have hpeaks (i : Fin m) : (peakJobs i).card ≤ residual a r i := by
    let copyIndex (j : {j // j ∈ peakJobs i}) : Fin (residual a r i) :=
      ⟨(f j.val).2.val, by
        have hji : (f j.val).1 = i := (mem_filter.mp j.property).2
        calc
          (f j.val).2.val < residual a r (f j.val).1 := (f j.val).2.isLt
          _ = residual a r i := congrArg (residual a r) hji⟩
    have hi : Function.Injective copyIndex := by
      intro j k hjk
      apply Subtype.ext
      apply hinj
      have hj : (f j.val).1 = i := (mem_filter.mp j.property).2
      have hk : (f k.val).1 = i := (mem_filter.mp k.property).2
      apply Sigma.ext (hj.trans hk.symm)
      have he := congrArg Fin.val hjk
      change (f j.val).2.val = (f k.val).2.val at he
      generalize f j.val = p at hj he ⊢
      generalize f k.val = q at hk he ⊢
      obtain ⟨_, u⟩ := p
      obtain ⟨_, v⟩ := q
      obtain rfl := hj
      obtain rfl := hk
      exact heq_of_eq (Fin.ext he)
    simpa using Fintype.card_le_of_injective copyIndex hi
  have hfsub (i : Fin m) : forced i ⊆ eligible i := by
    intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hj with h | h
    · exact (mem_filter.mp h).2.le
    · obtain ⟨k, hk, rfl⟩ := mem_map.mp h
      have he : (f k).1 = i := (mem_filter.mp hk).2
      have hb := hpeak k
      rw [he] at hb
      change k.val ≤ i.val
      omega
  have hfcard (i : Fin m) : (forced i).card ≤ a i := by
    have hc := card_union_le (leaderRows i) ((peakJobs i).map embed)
    change (forced i).card ≤ (leaderRows i).card + ((peakJobs i).map embed).card at hc
    rw [hleader, card_map] at hc
    have hp := hpeaks i
    have hz : reserved r i ≤ a i := by
      have := ha i
      unfold reserved
      split <;> omega
    unfold residual at hp
    omega
  have hecard (i : Fin m) : (eligible i).card = min (i.val + 1) r := by
    have he : eligible i = univ.filter (fun j : Fin r =>
        0 ≤ j.val ∧ j.val < min (i.val + 1) r) := by
      ext j
      have hj := j.isLt
      simp [eligible, lt_min_iff]
      omega
    rw [he, card_fin_band (min_le_right _ _), Nat.sub_zero]
  -- Add unused eligible rows independently for each label. Every reserved
  -- endpoint survives, and each column still contributes at most one copy per row.
  have hex (i : Fin m) :
      ∃ C : Finset (Fin r), forced i ⊆ C ∧ C ⊆ eligible i ∧ C.card = a i := by
    have ha' : a i ≤ (eligible i).card := by rw [hecard]; exact le_min (hadm i) (hamax i)
    have hd : a i - (forced i).card ≤ ((eligible i) \ forced i).card := by
      rw [card_sdiff_of_subset (hfsub i)]
      omega
    obtain ⟨extra, hes, hec⟩ := exists_subset_card_eq hd
    refine ⟨forced i ∪ extra, subset_union_left, ?_, ?_⟩
    · exact union_subset (hfsub i) (fun j hj => (mem_sdiff.mp (hes hj)).1)
    · have hdj : Disjoint (forced i) extra := by
        rw [Finset.disjoint_left]
        exact fun j hj hj' => (mem_sdiff.mp (hes hj')).2 hj
      rw [card_union_of_disjoint hdj, hec]
      exact Nat.add_sub_of_le (hfcard i)
  choose columns hforced helig hcard using hex
  refine ⟨columns, hcard, fun i j hj => (mem_filter.mp (helig i hj)).2, ?_, ?_⟩
  · intro j
    exact hforced _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, rfl⟩))
  · intro j hj
    apply hforced _
    apply mem_union_right
    exact mem_map.mpr ⟨⟨j.val, hj⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, Fin.ext rfl⟩

private theorem construct_rows (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (hadm : ∀ i, a i ≤ i.val + 1) (hs : Spectrum a r) :
    ∃ B : Rows m r, ∀ i, rowCount B.cells i = a i := by
  obtain ⟨f, hinj, hf⟩ := match_peaks a ha hs
  obtain ⟨columns, hcard, helig, hleader, hpeak⟩ :=
    extend_columns a hs.2.1 ha hadm ((maxMultiplicity_le a).mp hs.1) f hinj hf
  let cells (j : Fin r) : Finset (Fin m) := univ.filter fun i => j ∈ columns i
  let leader (j : Fin r) : Fin m := ⟨j.val, j.isLt.trans_le hs.2.1⟩
  refine ⟨⟨cells, leader, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact mem_filter.mpr ⟨mem_univ _, hleader j⟩
  · intro j i hi
    exact helig i j (mem_filter.mp hi).2
  · intro j k hjk
    exact hjk
  · intro j hj
    have hj' : j.val < r - 1 := by omega
    exact ⟨(f ⟨j.val, hj'⟩).1, mem_filter.mpr ⟨mem_univ _, hpeak j hj'⟩, hf ⟨j.val, hj'⟩⟩
  · intro i
    have h : univ.filter (fun j => i ∈ cells j) = columns i := by
      ext j
      simp [cells]
    rw [rowCount, h, hcard]

/-- The spectrum on nonempty words over the packed alphabet. -/
private theorem packed_spectrum (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) :
    (∃ w : List (Fin m), w ≠ [] ∧ PackedContent a w ∧ Flat w ∧ (runs w).length = r) ↔
      (∀ i, a i ≤ i.val + 1) ∧ Spectrum a r := by
  constructor
  · rintro ⟨w, _, hc, hf, hr⟩
    obtain ⟨B, hB⟩ := rows_of_word w hf a hc
    have he : rowCount B.cells = a := funext hB
    refine ⟨fun i => (hB i) ▸ B.admissible i, ?_⟩
    simpa only [he, hr] using B.spectrum
  · rintro ⟨hadm, hs⟩
    have hr : 0 < r := (ha ⟨0, hm⟩).trans_le ((maxMultiplicity_le a).mp hs.1 ⟨0, hm⟩)
    obtain ⟨B, hB⟩ := construct_rows a ha hadm hs
    exact word_of_rows a B hB hr

/-- Order-preserving relabeling carries each canonical run to the corresponding run. -/
private theorem runs_map [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) :
    runs (w.map f) = (runs w).map (List.map f) := by
  obtain ⟨hw, hn, hp, hb⟩ := (runs_eq_iff (w := w)).mp rfl
  refine runs_eq_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← List.map_flatten, ← hw]
  · intro h
    obtain ⟨s, hs, hm⟩ := List.mem_map.mp h
    exact hn (by simpa using (show s = [] by simpa using hm) ▸ hs)
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    rw [List.pairwise_map]
    exact (hp t ht).imp (fun h => hf h)
  · rw [List.isChain_map]
    apply hb.imp
    intro u v h
    obtain ⟨hu, hv, hle⟩ := h
    refine ⟨by simpa using hu, by simpa using hv, ?_⟩
    simpa only [List.head_map, List.getLast_map] using hf.monotone hle

/-- Order-preserving relabeling preserves and reflects strict flattening. -/
private theorem flat_map_iff [LinearOrder α] [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (w : List α) : Flat (w.map f) ↔ Flat w := by
  have heads (rs : List (List α)) :
      (rs.map (List.map f)).filterMap List.head? = (rs.filterMap List.head?).map f := by
    induction rs with
    | nil => rfl
    | cons s rs ih => cases s <;> simp [List.filterMap_cons, ih]
  rw [Flat, runs_map hf, heads, List.pairwise_map, Flat]
  exact ⟨fun h => h.imp (fun h => hf.lt_iff_lt.mp h), fun h => h.imp (fun h => hf h)⟩

/-- A source ranking with the given reduced content and number of maximal runs. -/
def Realizes (a : Fin m → ℕ) (r : ℕ) : Prop :=
  ∃ w : List ℕ, w ≠ [] ∧ IsCompetition w ∧ HasReducedContent a w ∧
    Flat w ∧ (runs w).length = r

/-- The full fixed-content classification, including content admissibility. -/
theorem realizable_iff (hm : 0 < m) (a : Fin m → ℕ) (ha : ∀ i, 0 < a i) :
    Realizes a r ↔ (∀ i, a i ≤ i.val + 1) ∧ Spectrum a r := by
  have hf := rank_strictMono a ha
  rw [← packed_spectrum hm a ha]
  constructor
  · rintro ⟨w, hn, hcomp, hred, hflat, hcount⟩
    obtain ⟨p, rfl, hp⟩ := (rank_word_iff a ha w).mp ⟨hcomp, hred⟩
    refine ⟨p, by simpa using hn, hp, (flat_map_iff hf p).mp hflat, ?_⟩
    simpa only [runs_map hf, List.length_map] using hcount
  · rintro ⟨p, hn, hp, hflat, hcount⟩
    let w := p.map (rank a)
    obtain ⟨hcomp, hred⟩ := (rank_word_iff a ha w).mpr ⟨p, rfl, hp⟩
    exact ⟨w, by simpa [w] using hn, hcomp, hred, (flat_map_iff hf p).mpr hflat,
      by simpa only [w, runs_map hf, List.length_map] using hcount⟩

private theorem min_satisfies_spectrum (hm : 0 < m) (a : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hadm : ∀ i, a i ≤ i.val + 1) :
    Spectrum a (maxMultiplicity a) := by
  let k := maxMultiplicity a
  have hkm : k ≤ m := (maxMultiplicity_le a).mpr fun i => (hadm i).trans (by omega)
  have hnonempty : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨v, _, hv⟩ := exists_mem_eq_sup univ hnonempty a
  change k = a v at hv
  refine ⟨le_rfl, hkm, ?_⟩
  intro t ht htk
  have hvabove : t - 1 ≤ v.val := by have := hadm v; omega
  have hsubset : (univ : Finset (Fin (residual a k v))).map
      ⟨fun j => (⟨v, j⟩ : Σ i, Fin (residual a k i)),
        fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩ ⊆ pool a k (t - 1) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hx
    change (⟨v, j⟩ : Σ i, Fin (residual a k i)) ∈ pool a k (t - 1)
    rw [pool, mem_sigma, ite_eq_left hvabove]
    exact ⟨mem_univ _, mem_univ _⟩
  have hcard := card_le_card hsubset
  rw [card_map, card_univ, Fintype.card_fin] at hcard
  have hres : k - 1 ≤ residual a k v := by
    unfold residual reserved
    split <;> omega
  have hpool := card_pool_add a ha hkm (t - 1)
  have hcap := hres.trans hcard
  omega

/-- The largest passing count exists and is attained, and every count between the extrema occurs. -/
theorem fixed_content_run_extrema (hm : 0 < m) (a : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) (hadm : ∀ i, a i ≤ i.val + 1) :
    ∃ R, Spectrum a R ∧ (∀ s, Spectrum a s → s ≤ R) ∧ Realizes a R ∧
      ∀ s, Realizes a s ↔ maxMultiplicity a ≤ s ∧ s ≤ R := by
  classical
  let R := Nat.findGreatest (Spectrum a) m
  have hmin := min_satisfies_spectrum hm a ha hadm
  have hR : Spectrum a R := Nat.findGreatest_spec hmin.2.1 hmin
  have hgreatest : ∀ s, Spectrum a s → s ≤ R :=
    fun _ hs => Nat.le_findGreatest hs.2.1 hs
  refine ⟨R, hR, hgreatest, (realizable_iff hm a ha).mpr ⟨hadm, hR⟩, ?_⟩
  intro s
  rw [realizable_iff hm a ha, and_iff_right hadm]
  exact ⟨fun hs => ⟨hs.1, hgreatest s hs⟩,
    fun ⟨hlo, hhi⟩ => ⟨hlo, hhi.trans hR.2.1,
      fun t ht hts => (by omega : 2 * (s - t + 1) ≤ 2 * (R - t + 1)).trans
        (hR.2.2 t ht (hts.trans hhi))⟩⟩

end D5.S3.Combinatorics.FlattenedFubini.StrictFixedContent
