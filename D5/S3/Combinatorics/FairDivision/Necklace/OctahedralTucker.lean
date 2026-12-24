/- GID: D5/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/OctahedralTucker
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hemisphere incidence parity forces complementary labels on comparable signed words. -/

import D5.S3.Combinatorics.FairDivision.Necklace.SignedChainInsertion
import D5.S3.Combinatorics.FairDivision.Necklace.SignedChainLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Sort
import Mathlib.Data.ZMod.Basic

/-! Octahedral Tucker by counting positively alternating faces in each hemisphere. -/

namespace D5.S3.Combinatorics.FairDivision.Necklace.OctahedralTucker

open SignedChainInsertion
open SignedChainLabels

noncomputable section

open scoped BigOperators Classical

variable {d n m : ℕ}

/-- The nonempty consistent signed words, ordered by inclusion of signed coordinates. -/
abbrev Vertex (d : ℕ) := {s : SignedWord d // Consistent s ∧ s.Nonempty}

/-- `(i,b)` represents magnitude `i.val + 1`, positive exactly when `b = true`. -/
abbrev FiniteLabel (m : ℕ) := Fin m × Bool

abbrev Labelling (d m : ℕ) := Vertex d → FiniteLabel m

def opposite {α : Type} (a : α × Bool) : α × Bool := (a.1, !a.2)

@[simp] theorem opposite_opposite {α : Type} (a : α × Bool) :
    opposite (opposite a) = a := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

private def flipEmbedding (d : ℕ) : Fin d × Bool ↪ Fin d × Bool :=
  ⟨opposite, (show Function.Involutive (@opposite (Fin d)) from opposite_opposite).injective⟩

def flipWord (s : SignedWord d) : SignedWord d := s.map (flipEmbedding d)

@[simp] theorem mem_flip_word {s : SignedWord d} {a : Fin d × Bool} :
    a ∈ flipWord s ↔ opposite a ∈ s := by
  change a ∈ s.map (flipEmbedding d) ↔ _
  have ha : flipEmbedding d (opposite a) = a := opposite_opposite a
  simpa only [ha] using (Finset.mem_map' (flipEmbedding d) (a := opposite a) (s := s))

@[simp] theorem flip_word_flip_word (s : SignedWord d) : flipWord (flipWord s) = s := by
  ext a
  simp

private theorem consistent_map {a b : ℕ} (e : Fin a × Bool ↪ Fin b × Bool)
    (he : ∀ x y, (e x).1 = (e y).1 → x.1 = y.1)
    {s : SignedWord a} (hs : Consistent s) : Consistent (s.map e) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
  exact congrArg e (hs hu hv (he u v hxy))

private theorem consistent_flip_word {s : SignedWord d} (hs : Consistent s) :
    Consistent (flipWord s) :=
  consistent_map (flipEmbedding d) (fun _ _ h => h) hs

def antipode (x : Vertex d) : Vertex d :=
  ⟨flipWord x.val, consistent_flip_word x.property.1,
    Finset.card_pos.mp (by simpa [flipWord] using Finset.card_pos.mpr x.property.2)⟩

def Odd (L : Labelling d m) : Prop := ∀ x, L (antipode x) = opposite (L x)

def NoComplement (L : Labelling d m) : Prop :=
  ∀ x y, x.val ⊆ y.val → L x ≠ opposite (L y)

private def prefixEmbedding (n : ℕ) : Fin n × Bool ↪ Fin (n + 1) × Bool :=
  Fin.castSuccEmb.prodMap (Function.Embedding.refl Bool)

private def liftWord (s : SignedWord n) : SignedWord (n + 1) :=
  s.map (prefixEmbedding n)

private def restrictWord (s : SignedWord (n + 1)) : SignedWord n :=
  s.preimage (prefixEmbedding n) (prefixEmbedding n).injective.injOn

private theorem consistent_lift_word {s : SignedWord n} (hs : Consistent s) :
    Consistent (liftWord s) :=
  consistent_map (prefixEmbedding n) (fun _ _ h => Fin.castSucc_injective _ h) hs

private theorem consistent_restrict_word {s : SignedWord (n + 1)} (hs : Consistent s) :
    Consistent (restrictWord s) := by
  intro a ha b hb hab
  apply (prefixEmbedding n).injective
  exact hs (Finset.mem_preimage.mp ha) (Finset.mem_preimage.mp hb)
    (congrArg Fin.castSucc hab)

private theorem restrict_lift_word (s : SignedWord n) :
    restrictWord (liftWord s) = s :=
  Finset.preimage_map (prefixEmbedding n) s

private theorem last_not_mem_lift_word (s : SignedWord n) (b : Bool) :
    (Fin.last n, b) ∉ liftWord s := by
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
  exact Fin.castSucc_ne_last a.1 (congrArg Prod.fst ha)

private theorem lift_restrict_word {s : SignedWord (n + 1)}
    (h : ∀ b, (Fin.last n, b) ∉ s) : liftWord (restrictWord s) = s := by
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
    exact Finset.mem_preimage.mp hb
  · intro ha
    obtain ⟨i, hi⟩ | hi := Fin.eq_castSucc_or_eq_last a.1
    · have heq : prefixEmbedding n (i, a.2) = a := Prod.ext hi.symm rfl
      exact Finset.mem_map.mpr ⟨(i, a.2), Finset.mem_preimage.mpr (heq ▸ ha), heq⟩
    · exact (h a.2 (show (Fin.last n, a.2) ∈ s from
        (Prod.ext hi rfl : a = (Fin.last n, a.2)) ▸ ha)).elim

private def liftVertex (x : Vertex n) : Vertex (n + 1) :=
  ⟨liftWord x.val, consistent_lift_word x.property.1,
    Finset.card_pos.mp (by simpa [liftWord] using Finset.card_pos.mpr x.property.2)⟩

private theorem lift_word_flip_word (s : SignedWord n) :
    liftWord (flipWord s) = flipWord (liftWord s) := by
  unfold liftWord flipWord
  rw [Finset.map_map, Finset.map_map]
  rfl

private theorem lift_vertex_antipode (x : Vertex n) :
    liftVertex (antipode x) = antipode (liftVertex x) :=
  Subtype.ext (lift_word_flip_word x.val)

/-- Restrict a labelling to words supported on the first `n` coordinates. -/
def restrictLabelling (L : Labelling (n + 1) m) : Labelling n m :=
  L ∘ liftVertex

private theorem odd_restrict_labelling {L : Labelling (n + 1) m} (h : Odd L) :
    Odd (restrictLabelling L) := by
  intro x
  change L (liftVertex (antipode x)) = opposite (L (liftVertex x))
  rw [lift_vertex_antipode, h]

private theorem no_complement_restrict_labelling {L : Labelling (n + 1) m}
    (h : NoComplement L) : NoComplement (restrictLabelling L) := by
  intro x y hxy
  exact h (liftVertex x) (liftVertex y) (Finset.map_subset_map.mpr hxy)

/-- The rank-zero index is used only for the auxiliary empty bottom. -/
private def rankIndex (i : Fin d) : RankIndex d := ⟨i.val + 1, i.isLt⟩

/-- A complete flag with exactly one word at each rank, including the empty bottom. -/
@[ext]
structure FullChain (d : ℕ) where
  word : RankIndex d → SignedWord d
  consistent : ∀ k, Consistent (word k)
  rank_eq : ∀ k, rank (word k) = k.val
  nested : ∀ {i j}, i.val ≤ j.val → word i ⊆ word j

private def FullChain.top (C : FullChain d) : SignedWord d := C.word ⟨d, le_rfl⟩

private def FullChain.vertex (C : FullChain d) (i : Fin d) : Vertex d :=
  ⟨C.word (rankIndex i), C.consistent _, Finset.card_pos.mp (by
    rw [← (C.consistent _).rank_eq_card, C.rank_eq]
    exact Nat.succ_pos _)⟩

private def FullChain.flip (C : FullChain d) : FullChain d where
  word k := flipWord (C.word k)
  consistent k := consistent_flip_word (C.consistent k)
  rank_eq k := by
    rw [(consistent_flip_word (C.consistent k)).rank_eq_card]
    unfold flipWord
    rw [Finset.card_map, ← (C.consistent k).rank_eq_card, C.rank_eq]
  nested {i j} h :=
    Finset.map_subset_map.mpr (C.nested (i := i) (j := j) h)

@[simp] private theorem FullChain.flip_flip (C : FullChain d) : C.flip.flip = C := by
  apply FullChain.ext
  funext k
  exact flip_word_flip_word (C.word k)

private def forgetNorth (C : NorthFullChain n) : FullChain (n + 1) :=
  ⟨C.word, C.consistent, C.rank_eq, C.nested⟩

private def FullChain.asNorth (C : FullChain (n + 1)) (h : (Fin.last n, true) ∈ C.top) :
    NorthFullChain n :=
  ⟨C.word, C.consistent, C.rank_eq, C.nested, h⟩

private theorem FullChain.last_assigned (C : FullChain (n + 1)) :
    ∃ b, (Fin.last n, b) ∈ C.top := by
  have ht : support C.top = Finset.univ := by
    apply Finset.eq_univ_of_card
    simpa [rank, FullChain.top] using C.rank_eq ⟨n + 1, le_rfl⟩
  have h : Fin.last n ∈ support C.top := by rw [ht]; exact Finset.mem_univ _
  obtain ⟨⟨i, b⟩, hb, hi⟩ := Finset.mem_image.mp h
  exact ⟨b, (Prod.ext hi rfl : (i, b) = (Fin.last n, b)) ▸ hb⟩

private theorem FullChain.south_of_not_north (C : FullChain (n + 1))
    (h : (Fin.last n, true) ∉ C.top) : (Fin.last n, false) ∈ C.top := by
  obtain ⟨b, hb⟩ := C.last_assigned
  cases b
  · exact hb
  · exact (h hb).elim

private theorem FullChain.not_south_of_north (C : FullChain (n + 1))
    (h : (Fin.last n, true) ∈ C.top) : (Fin.last n, false) ∉ C.top := by
  intro hs
  have heq : (Fin.last n, false) = (Fin.last n, true) :=
    C.consistent ⟨n + 1, le_rfl⟩ hs h rfl
  exact Bool.false_ne_true (congrArg Prod.snd heq)

private instance (d : ℕ) : Finite (RankIndex d) :=
  Finite.of_injective (fun k : RankIndex d => (⟨k.val, Nat.lt_succ_of_le k.property⟩ : Fin (d + 1)))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

private theorem ofFiniteWords {α : Type} {ι : Type} [Finite ι]
    (word : α → ι → SignedWord d) (hw : Function.Injective word) : Finite α :=
  Finite.of_injective word hw

instance : Finite (FullChain d) :=
  ofFiniteWords FullChain.word (fun _ _ h => FullChain.ext h)

instance : Finite (NorthFullChain n) :=
  ofFiniteWords NorthFullChain.word (fun _ _ h => NorthFullChain.ext h)

private theorem partial_word_injective {r : ℕ} :
    Function.Injective (@PartialNorthChain.word n r) := by
  rintro ⟨hp, hl, w, hc, hr, hn, ht⟩ ⟨hp', hl', w', hc', hr', hn', ht'⟩ h
  change w = w' at h
  subst w'
  rfl

instance {r : ℕ} : Finite (PartialNorthChain n r) :=
  haveI : Finite {k : ℕ // k ≤ n + 1 ∧ k ≠ r} :=
    Finite.of_injective (fun k => (⟨k.val, k.property.1⟩ : RankIndex (n + 1)))
      (fun _ _ h => Subtype.ext (congrArg (fun k : RankIndex (n + 1) => k.val) h))
  ofFiniteWords PartialNorthChain.word partial_word_injective

private def readLabel (a : FiniteLabel m) : Label := ⟨a.1.val + 1, a.2, Nat.succ_pos _⟩

private def flipLabel (a : Label) : Label := ⟨a.magnitude, !a.sign, a.magnitude_pos⟩

private def magnitudeLE (a b : Label) : Bool := decide (a.magnitude ≤ b.magnitude)

private def sortLabels (xs : List Label) : List Label := xs.mergeSort magnitudeLE

private theorem sort_labels_perm (xs : List Label) : (sortLabels xs).Perm xs :=
  List.mergeSort_perm _ _

private theorem sort_labels_mono (xs : List Label) :
    (sortLabels xs).Pairwise (fun a b => a.magnitude ≤ b.magnitude) := by
  have htrans (a b c : Label) : magnitudeLE a b → magnitudeLE b c → magnitudeLE a c := by
    simp only [magnitudeLE, decide_eq_true_eq]
    exact Nat.le_trans
  have htotal (a b : Label) : magnitudeLE a b || magnitudeLE b a := by
    simpa only [Bool.or_eq_true_iff, magnitudeLE, decide_eq_true_eq] using
      Nat.le_total a.magnitude b.magnitude
  simpa only [sortLabels, magnitudeLE, decide_eq_true_eq] using
    List.pairwise_mergeSort htrans htotal xs

private theorem sort_labels_flip (xs : List Label) :
    sortLabels (xs.map flipLabel) = (sortLabels xs).map flipLabel :=
  (List.map_mergeSort (r := magnitudeLE) (s := magnitudeLE) (f := flipLabel)
    (l := xs) fun _ _ _ _ => rfl).symm

private theorem alternating_flip_iff (xs : List Label) :
    Alternating (xs.map flipLabel) ↔ Alternating xs := by
  simp [Alternating, List.pairwise_map, flipLabel, List.isChain_map]

private def NegativelyAlternating (xs : List Label) : Prop :=
  Alternating xs ∧ xs.head?.map Label.sign = some false

private theorem positive_flip_iff (xs : List Label) :
    PositivelyAlternating (xs.map flipLabel) ↔ NegativelyAlternating xs := by
  rw [PositivelyAlternating, alternating_flip_iff, NegativelyAlternating]
  cases xs with
  | nil => simp
  | cons a tail => simp [flipLabel]

private def FullChain.labels (C : FullChain d) (L : Labelling d m) : List Label :=
  sortLabels ((List.finRange d).map fun i => readLabel (L (C.vertex i)))

@[simp] private theorem FullChain.labels_length (C : FullChain d) (L : Labelling d m) :
    (C.labels L).length = d := by
  unfold FullChain.labels
  rw [(sort_labels_perm _).length_eq]
  simp

private theorem FullChain.labels_flip (C : FullChain d) {L : Labelling d m} (h : Odd L) :
    C.flip.labels L = (C.labels L).map flipLabel := by
  unfold FullChain.labels
  rw [← sort_labels_flip, List.map_map]
  apply congrArg sortLabels
  apply List.map_congr_left
  intro i _
  change readLabel (L (antipode (C.vertex i))) = flipLabel (readLabel (L (C.vertex i)))
  exact congrArg readLabel (h _)

/-- Delete the vertex at rank `r.val + 1`. The auxiliary bottom is never deleted. -/
private def deleteRank (F : NorthFullChain n) (r : Fin (n + 1)) :
    PartialNorthChain n (r.val + 1) where
  rank_pos := Nat.succ_pos _
  rank_le := r.isLt
  word k := F.word ⟨k.val, k.property.1⟩
  consistent k := F.consistent ⟨k.val, k.property.1⟩
  rank_eq k := F.rank_eq ⟨k.val, k.property.1⟩
  nested {i j} h := F.nested (i := ⟨i.val, i.property.1⟩) (j := ⟨j.val, j.property.1⟩) h
  north k hk := by
    have heq : (⟨k.val, k.property.1⟩ : RankIndex (n + 1)) = ⟨n + 1, le_rfl⟩ :=
      Subtype.ext hk
    rw [heq]
    exact F.north

private def faceVertex {r : Fin (n + 1)} (C : PartialNorthChain n (r.val + 1))
    (i : Fin (n + 1)) (hi : i ≠ r) : Vertex (n + 1) := by
  let k : {k : ℕ // k ≤ n + 1 ∧ k ≠ r.val + 1} :=
    ⟨i.val + 1, i.isLt, fun h => hi (Fin.ext (Nat.succ.inj h))⟩
  refine ⟨C.word k, C.consistent k, Finset.card_pos.mp ?_⟩
  rw [← (C.consistent k).rank_eq_card, C.rank_eq]
  exact Nat.succ_pos _

-- The rank filter removes the index at which no vertex label is available.
private def faceLabelAt (L : Labelling (n + 1) m) {r : Fin (n + 1)}
    (C : PartialNorthChain n (r.val + 1)) (i : Fin (n + 1)) : Label :=
  if hi : i ≠ r then readLabel (L (faceVertex C i hi)) else ⟨1, true, by decide⟩

private def faceLabels (L : Labelling (n + 1) m) {r : Fin (n + 1)}
    (C : PartialNorthChain n (r.val + 1)) : List Label :=
  sortLabels (((List.finRange (n + 1)).filter fun i => decide (i ≠ r)).map (faceLabelAt L C))

/-- The missing top leaves a full chain in the equator when its preceding word omits
the last coordinate. Nesting then excludes that coordinate throughout the face. -/
private def OnEquator (C : PartialNorthChain n (n + 1)) : Prop :=
  ∀ b, (Fin.last n, b) ∉ C.word C.before

private def boundaryOfFull (C : FullChain n) : PartialNorthChain n (n + 1) where
  rank_pos := Nat.succ_pos _
  rank_le := le_rfl
  word k := liftWord (C.word ⟨k.val, by have := k.property; omega⟩)
  consistent k := consistent_lift_word (C.consistent _)
  rank_eq k := by
    let i : RankIndex n := ⟨k.val, by have := k.property; omega⟩
    change rank (liftWord (C.word i)) = i.val
    rw [(consistent_lift_word (C.consistent i)).rank_eq_card]
    unfold liftWord
    rw [Finset.card_map, ← (C.consistent i).rank_eq_card, C.rank_eq]
  nested {i j} h :=
    Finset.map_subset_map.mpr (C.nested (i := ⟨i.val, by have := i.property; omega⟩)
      (j := ⟨j.val, by have := j.property; omega⟩) h)
  north k hk := (k.property.2 hk).elim

private theorem boundary_of_full_on_equator (C : FullChain n) : OnEquator (boundaryOfFull C) :=
  fun b => last_not_mem_lift_word _ b

private def fullOfBoundary (C : PartialNorthChain n (n + 1)) (h : OnEquator C) :
    FullChain n := by
  let index : RankIndex n → {k : ℕ // k ≤ n + 1 ∧ k ≠ n + 1} :=
    fun k => ⟨k.val, by have := k.property; omega, by have := k.property; omega⟩
  have absent (k : RankIndex n) (b : Bool) : (Fin.last n, b) ∉ C.word (index k) := by
    intro hb
    have hle : (index k).val ≤ C.before.val := by
      change k.val ≤ (n + 1) - 1
      have := k.property
      omega
    exact h b (C.nested (i := index k) (j := C.before) hle hb)
  refine ⟨fun k => restrictWord (C.word (index k)), ?_, ?_, ?_⟩
  · intro k
    exact consistent_restrict_word (C.consistent (index k))
  · intro k
    have hcard := Finset.card_map (s := restrictWord (C.word (index k))) (prefixEmbedding n)
    change (liftWord (restrictWord (C.word (index k)))).card = _ at hcard
    rw [lift_restrict_word (absent k)] at hcard
    rw [(consistent_restrict_word (C.consistent (index k))).rank_eq_card, ← hcard,
      ← (C.consistent (index k)).rank_eq_card, C.rank_eq]
  · intro i j hij
    exact Finset.monotone_preimage (prefixEmbedding n).injective (C.nested (i := index i)
      (j := index j) hij)

private def boundaryChainEquiv (n : ℕ) :
    FullChain n ≃ {C : PartialNorthChain n (n + 1) // OnEquator C} where
  toFun C := ⟨boundaryOfFull C, boundary_of_full_on_equator C⟩
  invFun C := fullOfBoundary C.val C.property
  left_inv C := by
    apply FullChain.ext
    funext k
    exact restrict_lift_word (C.word k)
  right_inv C := by
    apply Subtype.ext
    apply partial_word_injective
    funext k
    change liftWord (restrictWord (C.val.word k)) = C.val.word k
    apply lift_restrict_word
    intro b hb
    have hle : k.val ≤ C.val.before.val := by
      change k.val ≤ (n + 1) - 1
      obtain ⟨hle, hne⟩ := k.property
      omega
    exact C.property b (C.val.nested (i := k) (j := C.val.before) hle hb)

private theorem boundary_of_full_labels (L : Labelling (n + 1) m) (C : FullChain n) :
    faceLabels (r := Fin.last n) L (boundaryOfFull C) =
      C.labels (restrictLabelling L) := by
  classical
  have hindices :
      (List.finRange (n + 1)).filter (fun i => decide (i ≠ Fin.last n)) =
        (List.finRange n).map Fin.castSucc := by
    rw [List.finRange_succ_last, List.filter_append, List.filter_map]
    simp [Fin.castSucc_ne_last, Function.comp_def]
  unfold faceLabels FullChain.labels
  rw [hindices, List.map_map]
  apply congrArg sortLabels
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, faceLabelAt, dite_eq_left (Fin.castSucc_ne_last i)]
  rfl

private theorem pos_or_neg {xs : List Label} (hne : xs ≠ []) (h : Alternating xs) :
    PositivelyAlternating xs ∨ NegativelyAlternating xs := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons a tail =>
    cases hs : a.sign
    · exact Or.inr ⟨h, by simp [hs]⟩
    · exact Or.inl ⟨h, by simp [hs]⟩

private theorem neg_not_pos {xs : List Label} (h : NegativelyAlternating xs) :
    ¬ PositivelyAlternating xs := by
  intro hp
  have hn := h.2
  rw [hp.2] at hn
  cases hn

private theorem pos_flip_chain {L : Labelling d m} (h : Odd L) (C : FullChain d) :
    PositivelyAlternating (C.flip.labels L) ↔ NegativelyAlternating (C.labels L) := by
  rw [C.labels_flip h, positive_flip_iff]

private theorem north_flip_of_south {C : FullChain (n + 1)}
    (h : (Fin.last n, true) ∉ C.top) : (Fin.last n, true) ∈ C.flip.top :=
  mem_flip_word.mpr (C.south_of_not_north h)

private theorem not_north_flip_of_north {C : FullChain (n + 1)}
    (h : (Fin.last n, true) ∈ C.top) : (Fin.last n, true) ∉ C.flip.top :=
  fun hs => C.not_south_of_north h (mem_flip_word.mp hs)

/-- North chains with alternating labels in either starting sign. -/
abbrev AlternatingNorth (L : Labelling (n + 1) m) :=
  {F : NorthFullChain n // Alternating ((forgetNorth F).labels L)}

private abbrev PositiveFull (L : Labelling d m) :=
  {C : FullChain d // PositivelyAlternating (C.labels L)}

private def toAlternatingNorth {L : Labelling (n + 1) m} (h : Odd L)
    (C : PositiveFull L) : AlternatingNorth L :=
  if hn : (Fin.last n, true) ∈ C.val.top then
    ⟨C.val.asNorth hn, C.property.1⟩
  else
    ⟨C.val.flip.asNorth (north_flip_of_south hn),
      by
        change Alternating (C.val.flip.labels L)
        rw [C.val.labels_flip h, alternating_flip_iff]
        exact C.property.1⟩

private def toPositiveFull {L : Labelling (n + 1) m} (h : Odd L)
    (F : AlternatingNorth L) : PositiveFull L :=
  if hp : PositivelyAlternating ((forgetNorth F.val).labels L) then
    ⟨forgetNorth F.val, hp⟩
  else
    ⟨(forgetNorth F.val).flip, (pos_flip_chain h _).mpr (by
      have hne : (forgetNorth F.val).labels L ≠ [] := by
        intro he
        have hl := (forgetNorth F.val).labels_length L
        rw [he] at hl
        simp at hl
      exact (pos_or_neg hne F.property).resolve_left hp)⟩

/-- Keep a positively alternating north chain and flip a positively alternating south
chain. The inverse uses the starting sign of the north chain. -/
private def positiveFullEquivAlternatingNorth {L : Labelling (n + 1) m} (h : Odd L) :
    PositiveFull L ≃ AlternatingNorth L where
  toFun := toAlternatingNorth h
  invFun := toPositiveFull h
  left_inv C := by
    apply Subtype.ext
    by_cases hn : (Fin.last n, true) ∈ C.val.top
    · simp only [toAlternatingNorth, dite_eq_left hn, toPositiveFull]
      have hp : PositivelyAlternating ((forgetNorth (C.val.asNorth hn)).labels L) := C.property
      simp only [dite_eq_left hp]
      rfl
    · simp only [toAlternatingNorth, dite_eq_right hn, toPositiveFull]
      have hp : ¬ PositivelyAlternating
          ((forgetNorth (C.val.flip.asNorth (north_flip_of_south hn))).labels L) := by
        intro hp
        exact neg_not_pos ((pos_flip_chain h C.val).mp hp) C.property
      rw [dite_eq_right hp]
      exact C.val.flip_flip
  right_inv F := by
    apply Subtype.ext
    apply NorthFullChain.ext
    by_cases hp : PositivelyAlternating ((forgetNorth F.val).labels L)
    · simp only [toPositiveFull, dite_eq_left hp, toAlternatingNorth]
      have hn : (Fin.last n, true) ∈ (forgetNorth F.val).top := F.val.north
      simp only [dite_eq_left hn]
      rfl
    · simp only [toPositiveFull, dite_eq_right hp, toAlternatingNorth]
      rw [dite_eq_right (not_north_flip_of_north (C := forgetNorth F.val) F.val.north)]
      exact congrArg FullChain.word ((forgetNorth F.val).flip_flip)

/-- Positively alternating missing-top faces supported in the equator. -/
abbrev PositiveBoundary (L : Labelling (n + 1) m) :=
  {C : PartialNorthChain n (n + 1) //
    OnEquator C ∧ PositivelyAlternating (faceLabels (r := Fin.last n) L C)}

/-- Equatorial positive faces are in bijection with all alternating north chains in
one lower dimension. Oddness exchanges hemispheres and reverses the starting sign. -/
def positiveBoundaryEquiv {L : Labelling (n + 2) m} (h : Odd L) :
    PositiveBoundary L ≃ AlternatingNorth (restrictLabelling L) := by
  let B := boundaryChainEquiv (n + 1)
  let e : PositiveFull (restrictLabelling L) ≃
      {C : {C : PartialNorthChain (n + 1) (n + 2) // OnEquator C} //
        PositivelyAlternating (faceLabels (r := Fin.last (n + 1)) L C.val)} :=
    Equiv.subtypeEquiv B (fun C => by
      change PositivelyAlternating (C.labels (restrictLabelling L)) ↔
        PositivelyAlternating (faceLabels (r := Fin.last (n + 1)) L (boundaryOfFull C))
      rw [boundary_of_full_labels])
  let flatten : {C : {C : PartialNorthChain (n + 1) (n + 2) // OnEquator C} //
        PositivelyAlternating (faceLabels (r := Fin.last (n + 1)) L C.val)} ≃ PositiveBoundary L :=
    { toFun := fun C => ⟨C.val.val, C.val.property, C.property⟩
      invFun := fun C => ⟨⟨C.val, C.property.1⟩, C.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (e.trans flatten).symm.trans (positiveFullEquivAlternatingNorth (odd_restrict_labelling h))

theorem card_positive_boundary {L : Labelling (n + 2) m} (h : Odd L) :
    Nat.card (PositiveBoundary L) = Nat.card (AlternatingNorth (restrictLabelling L)) :=
  Nat.card_congr (positiveBoundaryEquiv h)

private def labelAt (L : Labelling (n + 1) m) (F : NorthFullChain n) (i : Fin (n + 1)) : Label :=
  readLabel (L ((forgetNorth F).vertex i))

private theorem label_eq_of_no_complement {a b : FiniteLabel m} (h : a ≠ opposite b)
    (hm : (readLabel a).magnitude = (readLabel b).magnitude) : readLabel a = readLabel b := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  have hij : i = j := Fin.ext (Nat.succ.inj hm)
  subst j
  cases s <;> cases t <;> first | rfl | exact (h rfl).elim

private theorem label_at_eq_of_magnitude {L : Labelling (n + 1) m} (h : NoComplement L)
    (F : NorthFullChain n) (i j : Fin (n + 1))
    (hm : (labelAt L F i).magnitude = (labelAt L F j).magnitude) :
    labelAt L F i = labelAt L F j := by
  let C := forgetNorth F
  have comparable (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
      (C.vertex a).val ⊆ (C.vertex b).val :=
    C.nested (i := rankIndex a) (j := rankIndex b) (Nat.succ_le_succ hab)
  rcases le_total i.val j.val with hij | hji
  · exact label_eq_of_no_complement (h (C.vertex i) (C.vertex j) (comparable i j hij)) hm
  · exact (label_eq_of_no_complement (h (C.vertex j) (C.vertex i) (comparable j i hji)) hm.symm).symm

private theorem label_at_admissible {L : Labelling (n + 1) m} (h : NoComplement L)
    (F : NorthFullChain n) : Admissible ((forgetNorth F).labels L) := by
  apply (sort_labels_mono _).imp_of_mem
  intro a b ha hb hab
  refine ⟨hab, fun hm => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((sort_labels_perm _).mem_iff.mp ha)
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ((sort_labels_perm _).mem_iff.mp hb)
  exact congrArg Label.sign (label_at_eq_of_magnitude h F i j hm)

private def orderedRanks (f : Fin d → Label) : List (Fin d) :=
  (List.finRange d).mergeSort fun a b => magnitudeLE (f a) (f b)

private theorem ordered_ranks_perm (f : Fin d → Label) :
    (orderedRanks f).Perm (List.finRange d) :=
  List.mergeSort_perm _ _

private theorem ordered_ranks_length (f : Fin d → Label) : (orderedRanks f).length = d :=
  (ordered_ranks_perm f).length_eq.trans List.length_finRange

private theorem ordered_ranks_nodup (f : Fin d → Label) : (orderedRanks f).Nodup :=
  (List.nodup_finRange d).perm (ordered_ranks_perm f).symm

private theorem ordered_ranks_map (f : Fin d → Label) :
    (orderedRanks f).map f = sortLabels ((List.finRange d).map f) :=
  List.map_mergeSort fun _ _ _ _ => rfl

/-- The label-sorted position of a vertex and its support rank are two indexings
of the same vertices. Both are zero-based, so rank `r` has index `r - 1`. -/
private def rankAt (f : Fin d → Label) : Fin d ≃ Fin d :=
  Equiv.ofBijective
    (fun i : Fin d => (orderedRanks f)[i.val]'(by rw [ordered_ranks_length]; exact i.isLt)) (by
      constructor
      · intro i j h
        exact Fin.ext ((ordered_ranks_nodup f).eq_of_getElem_eq _ _ h)
      · intro j
        obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp
          ((ordered_ranks_perm f).mem_iff.mpr (List.mem_finRange j))
        exact ⟨⟨i, by rwa [ordered_ranks_length] at hi⟩, hij⟩)

private theorem erase_ordered_ranks_perm (f : Fin d → Label) (i : Fin d) :
    ((orderedRanks f).eraseIdx i.val).Perm
      ((List.finRange d).filter fun j => decide (j ≠ rankAt f i)) := by
  apply (List.perm_ext_iff_of_nodup
    ((ordered_ranks_nodup f).sublist (List.eraseIdx_sublist _ _))
    ((List.nodup_finRange d).filter _)).mpr
  intro j
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  rw [List.mem_eraseIdx_iff_getElem]
  have hi : i.val < (orderedRanks f).length := by rw [ordered_ranks_length]; exact i.isLt
  change (∃ (k : ℕ) (hk : k < (orderedRanks f).length),
    k ≠ i.val ∧ (orderedRanks f)[k]'hk = j) ↔ j ≠ (orderedRanks f)[i.val]'hi
  constructor
  · rintro ⟨k, hk, hki, rfl⟩ heq
    exact hki ((ordered_ranks_nodup f).eq_of_getElem_eq hk hi heq)
  · intro hne
    obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.mp
      ((ordered_ranks_perm f).mem_iff.mpr (List.mem_finRange j))
    refine ⟨k, hk, ?_, hkj⟩
    rintro rfl
    exact hne hkj.symm

private theorem labels_delete_rank {L : Labelling (n + 1) m} (h : NoComplement L)
    (F : NorthFullChain n) (i : Fin (n + 1)) :
    faceLabels (r := rankAt (labelAt L F) i) L (deleteRank F (rankAt (labelAt L F) i)) =
      ((forgetNorth F).labels L).eraseIdx i.val := by
  let f := labelAt L F
  let r := rankAt f i
  let kept := (List.finRange (n + 1)).filter (fun j => decide (j ≠ r))
  have hface : faceLabels (r := r) L (deleteRank F r) = sortLabels (kept.map f) := by
    unfold faceLabels
    apply congrArg sortLabels
    apply List.map_congr_left
    intro j hj
    have hjr : j ≠ r := by
      simpa only [kept, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using hj
    simp only [faceLabelAt, dite_eq_left hjr]
    rfl
  have hfull : (forgetNorth F).labels L = (orderedRanks f).map f := (ordered_ranks_map f).symm
  have hperm : (faceLabels (r := r) L (deleteRank F r)).Perm (((forgetNorth F).labels L).eraseIdx i.val) := by
    rw [hface, hfull, List.eraseIdx_map]
    exact (sort_labels_perm _).trans ((erase_ordered_ranks_perm f i).map f).symm
  apply List.Perm.eq_of_pairwise ?_ (sort_labels_mono _)
    ((sort_labels_mono _).eraseIdx i.val) hperm
  intro a b ha hb hab hba
  have ha' : a ∈ (forgetNorth F).labels L := List.mem_of_mem_eraseIdx (hperm.mem_iff.mp ha)
  have hb' : b ∈ (forgetNorth F).labels L := List.mem_of_mem_eraseIdx hb
  rw [hfull] at ha' hb'
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb'
  exact label_at_eq_of_magnitude h F j k (Nat.le_antisymm hab hba)

/-- The missing nonzero rank and its dependent partial north chain. -/
abbrev Face (n : ℕ) := Σ r : Fin (n + 1), PartialNorthChain n (r.val + 1)

private abbrev PositiveFace (L : Labelling (n + 1) m) :=
  {C : Face n // PositivelyAlternating (faceLabels (r := C.1) L C.2)}

private abbrev NorthIncidences (L : Labelling (n + 1) m) :=
  Σ F : NorthFullChain n, {r : Fin (n + 1) // PositivelyAlternating (faceLabels (r := r) L (deleteRank F r))}

private abbrev FaceIncidences (L : Labelling (n + 1) m) :=
  Σ C : PositiveFace L, {F : NorthFullChain n // C.val.2.Extends F}

/-- A successful deletion from a north chain is exactly a positive face together
with a north completion of that face. -/
private def incidenceEquiv (L : Labelling (n + 1) m) :
    NorthIncidences L ≃ FaceIncidences L where
  toFun x :=
    ⟨⟨⟨x.2.val, deleteRank x.1 x.2.val⟩, x.2.property⟩, ⟨x.1, fun _ => rfl⟩⟩
  invFun x := by
    have he : deleteRank x.2.val x.1.val.1 = x.1.val.2 :=
      partial_word_injective (funext x.2.property)
    exact ⟨x.2.val, ⟨x.1.val.1, he.symm ▸ x.1.property⟩⟩
  left_inv := by rintro ⟨F, ⟨r, hr⟩⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨r, C⟩, hp⟩, ⟨F, hF⟩⟩
    have he : deleteRank F r = C := partial_word_injective (funext hF)
    subst C
    rfl

private theorem card_successful_ranks {L : Labelling (n + 1) m} (h : NoComplement L)
    (F : NorthFullChain n) :
    Nat.card {r : Fin (n + 1) // PositivelyAlternating (faceLabels (r := r) L (deleteRank F r))} =
      successfulDeletionCount ((forgetNorth F).labels L) := by
  let xs := (forgetNorth F).labels L
  let e : {i : Fin (n + 1) // PositivelyAlternating (xs.eraseIdx i.val)} ≃
      {r : Fin (n + 1) // PositivelyAlternating (faceLabels (r := r) L (deleteRank F r))} :=
    Equiv.subtypeEquiv (rankAt (labelAt L F)) (fun i => by rw [labels_delete_rank h F i])
  let e' : {i : Fin (n + 1) // PositivelyAlternating (xs.eraseIdx i.val)} ≃
      {i // i ∈ successfulDeletions xs} :=
    { toFun := fun i => ⟨i.val.val, mem_successful_deletions.mpr
        ⟨by simpa [xs] using i.val.isLt, i.property⟩⟩
      invFun := fun i => ⟨⟨i.val, by simpa [xs] using (mem_successful_deletions.mp i.property).1⟩,
        (mem_successful_deletions.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change _ = (successfulDeletions xs).card
  rw [Nat.card_congr (e.symm.trans e'), Nat.card_eq_fintype_card, Fintype.card_coe]

private def IsBoundary (C : Face n) : Prop :=
  C.1 = Fin.last n ∧ ∀ b, (Fin.last n, b) ∉ C.2.word C.2.before

private def boundaryFaceEquiv (L : Labelling (n + 1) m) :
    PositiveBoundary L ≃ {C : PositiveFace L // IsBoundary C.val} := by
  let f : PositiveBoundary L → {C : PositiveFace L // IsBoundary C.val} :=
    fun C => ⟨⟨⟨Fin.last n, C.val⟩, C.property.2⟩, ⟨rfl, C.property.1⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro C D h
    have he : (⟨Fin.last n, C.val⟩ : Face n) = ⟨Fin.last n, D.val⟩ :=
      congrArg (fun X => X.val.val) h
    exact Subtype.ext (sigma_mk_injective (i := Fin.last n) he)
  · rintro ⟨⟨⟨r, C⟩, hp⟩, hr, ha⟩
    change r = Fin.last n at hr
    subst r
    exact ⟨⟨C, ha, hp⟩, rfl⟩

private def indicator (p : Prop) : ZMod 2 :=
  if p then 1 else 0

private theorem cast_card_sigma {α : Type} [Fintype α] (β : α → Type)
    [∀ a, Finite (β a)] :
    (Nat.card (Σ a, β a) : ZMod 2) = ∑ a, (Nat.card (β a) : ZMod 2) := by
  let (a : α) : Fintype (β a) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]

private theorem cast_card_subtype {α : Type} [Fintype α] (p : α → Prop) :
    (Nat.card {a // p a} : ZMod 2) = ∑ a, indicator (p a) := by
  let : Fintype {a // p a} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype p, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, indicator, Finset.sum_filter]

private theorem north_contribution {L : Labelling (n + 2) m} (h : NoComplement L)
    (F : NorthFullChain (n + 1)) :
    (Nat.card {r : Fin (n + 2) // PositivelyAlternating (faceLabels (r := r) L (deleteRank F r))} : ZMod 2) =
      indicator (Alternating ((forgetNorth F).labels L)) := by
  rw [card_successful_ranks h F]
  have hlen : 2 ≤ ((forgetNorth F).labels L).length := by simp
  let count := successfulDeletionCount ((forgetNorth F).labels L)
  have hp := successful_deletion_count_odd_iff hlen (label_at_admissible h F)
  by_cases ha : Alternating ((forgetNorth F).labels L)
  · simpa only [indicator, ite_eq_left ha, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' count 1 2).mpr (hp.mpr ha)
  · have hne : count % 2 ≠ 1 := fun he => ha (hp.mp he)
    have hz : count % 2 = 0 % 2 := by omega
    simpa only [indicator, ite_eq_right ha, Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff' count 0 2).mpr hz

private theorem face_contribution (C : Face n) :
    (Nat.card {F : NorthFullChain n // C.2.Extends F} : ZMod 2) =
      indicator (IsBoundary C) := by
  rcases C with ⟨r, C⟩
  rw [C.card_completions]
  have htwo : (2 : ZMod 2) = 0 := by
    simpa only [Nat.cast_ofNat] using ZMod.natCast_self 2
  by_cases hr : r = Fin.last n
  · subst r
    change ((if n + 1 < n + 1 then 2
      else if (Fin.last n, false) ∈ C.word C.before then 0
      else if (Fin.last n, true) ∈ C.word C.before then 2 else 1 : ℕ) : ZMod 2) =
        indicator (Fin.last n = Fin.last n ∧ ∀ b, (Fin.last n, b) ∉ C.word C.before)
    by_cases hn : (Fin.last n, false) ∈ C.word C.before
    · simp [hn, indicator]
    · by_cases hp : (Fin.last n, true) ∈ C.word C.before
      · simp [hn, hp, indicator, htwo]
      · have hb : ∀ b, (Fin.last n, b) ∉ C.word C.before := by
          intro b
          cases b <;> assumption
        simp [hn, hp, hb, indicator]
  · have hne : r.val ≠ n := fun h => hr (Fin.ext h)
    have hlt : r.val + 1 < n + 1 := by have := r.isLt; omega
    simp [hlt, IsBoundary, hr, indicator, htwo]

/-- Counting the same incidences by their full chain and by their face gives equal
parities for alternating north chains and positively alternating equatorial faces. -/
theorem hemisphere_double_count {L : Labelling (n + 2) m} (h : NoComplement L) :
    (Nat.card (AlternatingNorth L) : ZMod 2) = (Nat.card (PositiveBoundary L) : ZMod 2) := by
  let : Fintype (NorthFullChain (n + 1)) := Fintype.ofFinite _
  let : Fintype (PositiveFace L) := Fintype.ofFinite _
  calc
    (Nat.card (AlternatingNorth L) : ZMod 2) =
        ∑ F : NorthFullChain (n + 1), indicator (Alternating ((forgetNorth F).labels L)) :=
      cast_card_subtype _
    _ = (Nat.card (NorthIncidences L) : ZMod 2) := by
      let β (F : NorthFullChain (n + 1)) : Type :=
        {r : Fin (n + 2) // PositivelyAlternating (faceLabels (r := r) L (deleteRank F r))}
      have (F : NorthFullChain (n + 1)) : Finite (β F) := by
        dsimp [β]
        infer_instance
      exact (Finset.sum_congr rfl (fun F _ => (north_contribution h F).symm)).trans
        (cast_card_sigma β).symm
    _ = (Nat.card (FaceIncidences L) : ZMod 2) := by rw [Nat.card_congr (incidenceEquiv L)]
    _ = ∑ C : PositiveFace L, indicator (IsBoundary C.val) := by
      exact (cast_card_sigma (fun C : PositiveFace L =>
        {F : NorthFullChain (n + 1) // C.val.2.Extends F})).trans
        (Finset.sum_congr rfl (fun C _ => face_contribution C.val))
    _ = (Nat.card {C : PositiveFace L // IsBoundary C.val} : ZMod 2) := (cast_card_subtype _).symm
    _ = (Nat.card (PositiveBoundary L) : ZMod 2) := by
      rw [Nat.card_congr (boundaryFaceEquiv L)]

private def oneNorthChain : NorthFullChain 0 where
  word k := if k.val = 0 then ∅ else {(Fin.last 0, true)}
  consistent k := by
    by_cases hk : k.val = 0
    · simp [hk, Consistent, Set.InjOn]
    · simp only [ite_eq_right hk]
      intro a ha b hb _
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  rank_eq k := by
    by_cases hk : k.val = 0
    · simp [hk, rank, support]
    · have hval : k.val = 1 := by have := k.property; omega
      simp [hval, rank, support]
  nested {i j} hij := by
    by_cases hi : i.val = 0
    · simp [hi]
    · have hj : j.val ≠ 0 := by omega
      simp [hi, hj]
  north := by simp

private theorem one_north_chain_unique (F : NorthFullChain 0) : F = oneNorthChain := by
  apply NorthFullChain.ext
  funext k
  have hc : (F.word k).card = k.val := (F.consistent k).rank_eq_card.symm.trans (F.rank_eq k)
  by_cases hk : k.val = 0
  · simpa only [oneNorthChain, ite_eq_left hk] using Finset.card_eq_zero.mp (hc.trans hk)
  · have hval : k.val = 1 := by have := k.property; omega
    have ht : k = ⟨0 + 1, le_rfl⟩ := Subtype.ext hval
    change F.word k = (if k.val = 0 then ∅ else {(Fin.last 0, true)})
    rw [ite_eq_right hk]
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (ht ▸ F.north)
    · rw [hc, hval, Finset.card_singleton]

private theorem one_north_chain_alternating (L : Labelling 1 m) :
    Alternating ((forgetNorth oneNorthChain).labels L) := by
  simp [FullChain.labels, List.finRange_succ, sortLabels, Alternating]

private theorem alternating_north_card_one (L : Labelling 1 m) :
    Nat.card (AlternatingNorth L) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨oneNorthChain, one_north_chain_alternating L⟩, ?_⟩
  intro F
  exact Subtype.ext (one_north_chain_unique F.val)

/-- The alternating north-chain count is odd in every positive dimension. -/
theorem alternating_north_parity (n : ℕ) (L : Labelling (n + 1) m)
    (ho : Odd L) (hc : NoComplement L) :
    (Nat.card (AlternatingNorth L) : ZMod 2) = 1 := by
  induction n with
  | zero => simp only [alternating_north_card_one, Nat.cast_one]
  | succ n ih =>
    rw [hemisphere_double_count hc, card_positive_boundary ho]
    exact ih (restrictLabelling L) (odd_restrict_labelling ho) (no_complement_restrict_labelling hc)

private theorem FullChain.dimension_le_of_alternating (C : FullChain d) (L : Labelling d m)
    (h : Alternating (C.labels L)) : d ≤ m := by
  let xs := C.labels L
  change Alternating xs at h
  have hbound (a : Label) (ha : a ∈ xs) : a.magnitude ≤ m := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ((sort_labels_perm _).mem_iff.mp ha)
    exact (L (C.vertex i)).1.isLt
  let f (i : Fin xs.length) : Fin m :=
    ⟨(xs[i.val]).magnitude - 1, by
      have hb := hbound _ (List.getElem_mem i.isLt)
      have hp := (xs[i.val]).magnitude_pos
      omega⟩
  have hinj : Function.Injective f := by
    intro i j he
    have hs : (xs[i.val]).magnitude - 1 = (xs[j.val]).magnitude - 1 := congrArg Fin.val he
    have hp := (xs[i.val]).magnitude_pos
    have hq := (xs[j.val]).magnitude_pos
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hji
    · have hh : xs[i.val].magnitude < xs[j.val].magnitude :=
        List.pairwise_iff_getElem.mp h.1 i.val j.val i.isLt j.isLt hij
      omega
    · exact hij
    · have hh : xs[j.val].magnitude < xs[i.val].magnitude :=
        List.pairwise_iff_getElem.mp h.1 j.val i.val j.isLt i.isLt hji
      omega
  have hcard := Fintype.card_le_of_injective f hinj
  simpa [xs] using hcard

/-- Octahedral Tucker. For positive dimension `d`, an odd labelling by the signed
magnitudes `1, …, d - 1` has a comparable pair of opposite labels. -/
theorem exists_complementary_pair (hd : 0 < d) (L : Labelling d (d - 1)) (ho : Odd L) :
    ∃ x y : Vertex d, x.val ⊆ y.val ∧ L x = opposite (L y) := by
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ n =>
    by_contra h
    have hc : NoComplement L := fun x y hxy he => h ⟨x, y, hxy, he⟩
    let : IsEmpty (AlternatingNorth L) :=
      ⟨fun F => by
        have hle := (forgetNorth F.val).dimension_le_of_alternating L F.property
        omega⟩
    have hp := alternating_north_parity n L ho hc
    rw [Nat.card_of_isEmpty, Nat.cast_zero] at hp
    exact zero_ne_one hp

end

end OctahedralTucker
