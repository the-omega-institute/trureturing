/- GID: D5/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/SignedChainInsertion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A missing rank in a north signed chain has an exact number of completions. -/

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact insertion counts for a single missing rank in the north Tucker chains. -/

namespace D5.S3.Combinatorics.FairDivision.Necklace.SignedChainInsertion

/-- A signed coordinate is a pair of a coordinate and its sign. The positive sign is `true`. -/
abbrev SignedWord (d : ℕ) := Finset (Fin d × Bool)

variable {d : ℕ}

/-- The coordinates assigned a sign. -/
def support (s : SignedWord d) : Finset (Fin d) :=
  s.image Prod.fst

/-- Each assigned coordinate has only one sign. -/
def Consistent (s : SignedWord d) : Prop :=
  Set.InjOn Prod.fst (↑s : Set (Fin d × Bool))

def rank (s : SignedWord d) : ℕ :=
  (support s).card

theorem Consistent.rank_eq_card {s : SignedWord d} (h : Consistent s) : rank s = s.card :=
  Finset.card_image_of_injOn h

theorem Consistent.of_subset {s t : SignedWord d} (ht : Consistent t) (hst : s ⊆ t) :
    Consistent s :=
  ht.mono hst

private theorem not_mem_of_fst_not_mem_support {s : SignedWord d} {a : Fin d × Bool}
    (ha : a.1 ∉ support s) : a ∉ s :=
  fun h => ha (Finset.mem_image_of_mem Prod.fst h)

private theorem consistent_insert {s : SignedWord d} (hs : Consistent s) {a : Fin d × Bool}
    (ha : a.1 ∉ support s) : Consistent (insert a s) := by
  apply Finset.injOn_of_card_image_eq
  change (support (insert a s)).card = (insert a s).card
  rw [support, Finset.image_insert]
  change (insert a.1 (support s)).card = (insert a s).card
  rw [Finset.card_insert_of_notMem ha,
    Finset.card_insert_of_notMem (not_mem_of_fst_not_mem_support ha)]
  exact congrArg (· + 1) hs.rank_eq_card

/-- Assume `Consistent upper` and `lower ⊆ upper`. A word `s` lies between the
endpoints at rank `rank lower + 1` if and only if inserting one signed pair from
`upper \ lower` into `lower` gives `s`. -/
theorem gap_iff_exists_insert {lower upper s : SignedWord d}
    (hu : Consistent upper) (hlu : lower ⊆ upper) :
    (lower ⊆ s ∧ s ⊆ upper ∧ rank s = rank lower + 1) ↔
      ∃ a ∈ upper \ lower, insert a lower = s := by
  constructor
  · rintro ⟨hls, hsu, hr⟩
    rw [(hu.of_subset hsu).rank_eq_card, (hu.of_subset hlu).rank_eq_card] at hr
    obtain ⟨a, ha, heq⟩ := Finset.exists_eq_insert_iff.mpr ⟨hls, hr.symm⟩
    have has : a ∈ s := heq ▸ Finset.mem_insert_self a lower
    exact ⟨a, Finset.mem_sdiff.mpr ⟨hsu has, ha⟩, heq⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hau, hal⟩ := Finset.mem_sdiff.mp ha
    have hsu := Finset.insert_subset hau hlu
    refine ⟨Finset.subset_insert _ _, hsu, ?_⟩
    rw [(hu.of_subset hsu).rank_eq_card, (hu.of_subset hlu).rank_eq_card,
      Finset.card_insert_of_notMem hal]

variable {n r : ℕ}

private theorem exists_missing_coordinate {lower : SignedWord (n + 1)} (hr : rank lower = n) :
    ∃ i : Fin (n + 1), ∀ j, j ∉ support lower ↔ j = i := by
  have hcard : ((Finset.univ : Finset (Fin (n + 1))) \ support lower).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    change n + 1 - rank lower = 1
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, fun j => ?_⟩
  have hmem : j ∈ ((Finset.univ : Finset (Fin (n + 1))) \ support lower) ↔ j = i := by
    simp [hi]
  simpa using hmem

private theorem top_iff_exists_insert {lower s : SignedWord (n + 1)}
    (hl : Consistent lower) (hr : rank lower = n) {i : Fin (n + 1)}
    (hi : ∀ j, j ∉ support lower ↔ j = i) :
    (Consistent s ∧ lower ⊆ s ∧ rank s = n + 1 ∧ (Fin.last n, true) ∈ s) ↔
      ∃ b : Bool, ((Fin.last n, true) = (i, b) ∨ (Fin.last n, true) ∈ lower) ∧
        insert (i, b) lower = s := by
  constructor
  · rintro ⟨hs, hls, hrs, hpos⟩
    obtain ⟨⟨j, b⟩, ha, heq⟩ := Finset.exists_eq_insert_iff.mpr
      ⟨hls, by rw [← hl.rank_eq_card, ← hs.rank_eq_card, hr, hrs]⟩
    have hj : j ∉ support lower := by
      intro hj
      obtain ⟨a, ha', heq'⟩ := Finset.mem_image.mp hj
      have hnew : (j, b) ∈ s := heq ▸ Finset.mem_insert_self (j, b) lower
      have : a = (j, b) := hs (hls ha') hnew heq'
      exact ha (this ▸ ha')
    have hji := (hi j).mp hj
    subst j
    rw [← heq, Finset.mem_insert] at hpos
    exact ⟨b, hpos, heq⟩
  · rintro ⟨b, hpos, rfl⟩
    have hmissing : i ∉ support lower := (hi i).mpr rfl
    have hs := consistent_insert hl (a := (i, b)) hmissing
    refine ⟨hs, Finset.subset_insert _ _, ?_, Finset.mem_insert.mpr hpos⟩
    rw [hs.rank_eq_card, Finset.card_insert_of_notMem (not_mem_of_fst_not_mem_support hmissing),
      ← hl.rank_eq_card, hr]

/-- A north chain with rank `r` missing. Rank zero is the auxiliary empty bottom.
The dimension is `n + 1`, and `Fin.last n` is its last coordinate. -/
structure PartialNorthChain (n r : ℕ) where
  rank_pos : 0 < r
  rank_le : r ≤ n + 1
  word : {k : ℕ // k ≤ n + 1 ∧ k ≠ r} → SignedWord (n + 1)
  consistent : ∀ k, Consistent (word k)
  rank_eq : ∀ k, rank (word k) = k.val
  nested : ∀ {i j}, i.val ≤ j.val → word i ⊆ word j
  north : ∀ k, k.val = n + 1 → (Fin.last n, true) ∈ word k

namespace PartialNorthChain

variable (C : PartialNorthChain n r)

def before : {k : ℕ // k ≤ n + 1 ∧ k ≠ r} :=
  ⟨r - 1, by have := C.rank_le; omega, by have := C.rank_pos; omega⟩

def after (hr : r < n + 1) : {k : ℕ // k ≤ n + 1 ∧ k ≠ r} :=
  ⟨r + 1, by omega, by omega⟩

/-- An insertion gives a consistent rank-`r` word nested with all remaining words.
When the inserted word is the top, its last coordinate must be positive. -/
def Permitted (s : SignedWord (n + 1)) : Prop :=
  Consistent s ∧ rank s = r ∧
    (∀ k, k.val < r → C.word k ⊆ s) ∧
    (∀ k, r < k.val → s ⊆ C.word k) ∧
    (r = n + 1 → (Fin.last n, true) ∈ s)

noncomputable def insertions : Finset (SignedWord (n + 1)) := by
  classical
  exact (Finset.univ : Finset (Fin (n + 1) × Bool)).powerset.filter C.Permitted

@[simp]
theorem mem_insertions {s : SignedWord (n + 1)} : s ∈ C.insertions ↔ C.Permitted s := by
  simp [insertions]

private theorem mem_insertions_iff_gap (hr : r < n + 1) {s : SignedWord (n + 1)} :
    s ∈ C.insertions ↔
      C.word C.before ⊆ s ∧ s ⊆ C.word (after hr) ∧ rank s = r := by
  have hr0 := C.rank_pos
  rw [mem_insertions]
  constructor
  · rintro ⟨_, hs, hlo, hhi, _⟩
    exact ⟨hlo C.before (by change r - 1 < r; omega),
      hhi (after hr) (by change r < r + 1; omega), hs⟩
  · rintro ⟨hls, hsu, hs⟩
    refine ⟨(C.consistent (after hr)).of_subset hsu, hs, ?_, ?_, by omega⟩
    · intro k hk
      exact (C.nested (i := k) (j := C.before) (by change k.val ≤ r - 1; omega)).trans hls
    · intro k hk
      exact hsu.trans (C.nested (i := after hr) (j := k)
        (by change r + 1 ≤ k.val; omega))

/-- Below the top, every permitted insertion adds exactly one of the two signed
coordinates between the neighboring ranks. This includes rank one. -/
theorem insertions_eq_image_gap (hr : r < n + 1) :
    C.insertions = (C.word (after hr) \ C.word C.before).image
      (fun a => insert a (C.word C.before)) := by
  ext s
  rw [C.mem_insertions_iff_gap hr, Finset.mem_image]
  have hsub : C.word C.before ⊆ C.word (after hr) :=
    C.nested (by change r - 1 ≤ r + 1; omega)
  have hrank : rank (C.word C.before) + 1 = r := by
    rw [C.rank_eq]
    change r - 1 + 1 = r
    have := C.rank_pos
    omega
  rw [← gap_iff_exists_insert (C.consistent (after hr)) hsub, hrank]

theorem card_insertions_of_lt (hr : r < n + 1) : C.insertions.card = 2 := by
  have hsub : C.word C.before ⊆ C.word (after hr) :=
    C.nested (by change r - 1 ≤ r + 1; omega)
  rw [C.insertions_eq_image_gap hr, Finset.card_image_of_injOn,
    Finset.card_sdiff_of_subset hsub, ← (C.consistent C.before).rank_eq_card,
    ← (C.consistent (after hr)).rank_eq_card, C.rank_eq, C.rank_eq]
  · change r + 1 - (r - 1) = 2
    have := C.rank_pos
    omega
  · intro a ha b _ hab
    exact (Finset.insert_inj (Finset.mem_sdiff.mp ha).2).mp hab

private theorem mem_insertions_iff_top (hr : r = n + 1) {s : SignedWord (n + 1)} :
    s ∈ C.insertions ↔
      Consistent s ∧ C.word C.before ⊆ s ∧ rank s = n + 1 ∧ (Fin.last n, true) ∈ s := by
  have hr0 := C.rank_pos
  rw [mem_insertions]
  constructor
  · rintro ⟨hs, hsr, hlo, _, hpos⟩
    exact ⟨hs, hlo C.before (by change r - 1 < r; omega), hsr.trans hr, hpos hr⟩
  · rintro ⟨hs, hlo, hsr, hpos⟩
    refine ⟨hs, hsr.trans hr.symm, ?_, ?_, fun _ => hpos⟩
    · intro k hk
      exact (C.nested (i := k) (j := C.before) (by change k.val ≤ r - 1; omega)).trans hlo
    · intro k hk
      exact False.elim (Nat.not_lt_of_ge k.property.1 (hr ▸ hk))

/-- A missing top has zero, two, or one north completions according to whether
the last coordinate of the preceding word is negative, positive, or unassigned. -/
theorem card_insertions_of_top (hr : r = n + 1) :
    C.insertions.card =
      if (Fin.last n, false) ∈ C.word C.before then 0
      else if (Fin.last n, true) ∈ C.word C.before then 2
      else 1 := by
  let lower := C.word C.before
  have hl : Consistent lower := C.consistent C.before
  have hrank : rank lower = n := by
    change rank (C.word C.before) = n
    rw [C.rank_eq]
    change r - 1 = n
    omega
  obtain ⟨i, hi⟩ := exists_missing_coordinate hrank
  let signs := (Finset.univ : Finset Bool).filter
    fun b => (Fin.last n, true) = (i, b) ∨ (Fin.last n, true) ∈ lower
  have hset : C.insertions = signs.image (fun b => insert (i, b) lower) := by
    ext s
    rw [C.mem_insertions_iff_top hr, top_iff_exists_insert hl hrank hi]
    simp [signs]
  have hinj : Set.InjOn (fun b => insert (i, b) lower) (↑signs : Set Bool) := by
    intro a _ b _ hab
    have ha : (i, a) ∉ lower := not_mem_of_fst_not_mem_support ((hi i).mpr rfl)
    exact congrArg Prod.snd ((Finset.insert_inj ha).mp hab)
  rw [hset, Finset.card_image_of_injOn hinj]
  change signs.card =
    if (Fin.last n, false) ∈ lower then 0 else if (Fin.last n, true) ∈ lower then 2 else 1
  by_cases hneg : (Fin.last n, false) ∈ lower
  · have hpos : (Fin.last n, true) ∉ lower := by
      intro hpos
      have heq : (Fin.last n, false) = (Fin.last n, true) := hl hneg hpos rfl
      simp at heq
    have hne : Fin.last n ≠ i := by
      intro heq
      exact ((hi _).mpr heq) (Finset.mem_image_of_mem Prod.fst hneg)
    have hempty : signs = ∅ := by
      ext b
      simp [signs, hpos, hne]
    simp [hneg, hempty]
  · by_cases hpos : (Fin.last n, true) ∈ lower
    · simp [hneg, hpos, signs]
    · have hmiss : Fin.last n ∉ support lower := by
        intro hm
        obtain ⟨⟨j, b⟩, hb, hj⟩ := Finset.mem_image.mp hm
        change j = Fin.last n at hj
        subst j
        cases b
        · exact hneg hb
        · exact hpos hb
      have heq := (hi _).mp hmiss
      have hsingle : signs = {true} := by
        ext b
        simp [signs, ← heq, hpos, eq_comm]
      simp [hneg, hpos, hsingle]

end PartialNorthChain

/-- Ranks from zero through the ambient dimension, inclusive. -/
abbrev RankIndex (d : ℕ) := {k : ℕ // k ≤ d}

/-- A full north chain has one word at each rank, with rank zero adjoined as the bottom. -/
@[ext]
structure NorthFullChain (n : ℕ) where
  word : RankIndex (n + 1) → SignedWord (n + 1)
  consistent : ∀ k, Consistent (word k)
  rank_eq : ∀ k, rank (word k) = k.val
  nested : ∀ {i j}, i.val ≤ j.val → word i ⊆ word j
  north : (Fin.last n, true) ∈ word ⟨n + 1, le_rfl⟩

namespace PartialNorthChain

variable (C : PartialNorthChain n r)

/-- A completion preserves the word at every rank already present. -/
def Extends (F : NorthFullChain n) : Prop :=
  ∀ k, F.word ⟨k.val, k.property.1⟩ = C.word k

private def fillWord (s : SignedWord (n + 1)) (k : RankIndex (n + 1)) :
    SignedWord (n + 1) :=
  if hk : k.val = r then s else C.word ⟨k.val, k.property, hk⟩

private def fill (s : SignedWord (n + 1)) (h : C.Permitted s) : NorthFullChain n := by
  obtain ⟨hs, hr, hlo, hhi, htop⟩ := h
  refine ⟨C.fillWord s, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k.val = r
    · simpa only [fillWord, dite_eq_left hk] using hs
    · simpa only [fillWord, dite_eq_right hk] using C.consistent ⟨k.val, k.property, hk⟩
  · intro k
    by_cases hk : k.val = r
    · rw [fillWord, dite_eq_left hk, hk]
      exact hr
    · simpa only [fillWord, dite_eq_right hk] using C.rank_eq ⟨k.val, k.property, hk⟩
  · intro i j hij
    by_cases hi : i.val = r <;> by_cases hj : j.val = r
    · simp [fillWord, hi, hj]
    · simpa only [fillWord, dite_eq_left hi, dite_eq_right hj] using
        hhi ⟨j.val, j.property, hj⟩ (by change r < j.val; omega)
    · simpa only [fillWord, dite_eq_right hi, dite_eq_left hj] using
        hlo ⟨i.val, i.property, hi⟩ (by change i.val < r; omega)
    · simpa only [fillWord, dite_eq_right hi, dite_eq_right hj] using
        C.nested (i := ⟨i.val, i.property, hi⟩) (j := ⟨j.val, j.property, hj⟩) hij
  · by_cases ht : n + 1 = r
    · simpa only [fillWord, dite_eq_left ht] using htop ht.symm
    · simpa only [fillWord, dite_eq_right ht] using C.north ⟨n + 1, le_rfl, ht⟩ rfl

/-- A permitted vertex determines a unique full north chain extending the partial chain. -/
noncomputable def completionEquiv : {s // s ∈ C.insertions} ≃
    {F : NorthFullChain n // C.Extends F} where
  toFun s := ⟨C.fill s.val (C.mem_insertions.mp s.property), fun k => dite_eq_right k.property.2⟩
  invFun F := by
    let k : RankIndex (n + 1) := ⟨r, C.rank_le⟩
    refine ⟨F.val.word k, C.mem_insertions.mpr ⟨F.val.consistent k, F.val.rank_eq k, ?_, ?_, ?_⟩⟩
    · intro j hj
      rw [← F.property j]
      exact F.val.nested (le_of_lt hj)
    · intro j hj
      rw [← F.property j]
      exact F.val.nested (le_of_lt hj)
    · intro hr
      have hk : k = ⟨n + 1, le_rfl⟩ := Subtype.ext hr
      rw [hk]
      exact F.val.north
  left_inv s := Subtype.ext (dite_eq_left rfl)
  right_inv F := by
    apply Subtype.ext
    apply NorthFullChain.ext
    funext k
    change C.fillWord (F.val.word ⟨r, C.rank_le⟩) k = F.val.word k
    by_cases hk : k.val = r
    · rw [fillWord, dite_eq_left hk]
      exact congrArg F.val.word (Subtype.ext hk.symm)
    · rw [fillWord, dite_eq_right hk]
      exact (F.property ⟨k.val, k.property, hk⟩).symm

theorem card_completions :
    Nat.card {F : NorthFullChain n // C.Extends F} =
      if r < n + 1 then 2
      else if (Fin.last n, false) ∈ C.word C.before then 0
      else if (Fin.last n, true) ∈ C.word C.before then 2
      else 1 := by
  rw [← Nat.card_congr C.completionEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  split
  · exact C.card_insertions_of_lt ‹r < n + 1›
  · exact C.card_insertions_of_top (by have := C.rank_le; omega)

end PartialNorthChain

end SignedChainInsertion
