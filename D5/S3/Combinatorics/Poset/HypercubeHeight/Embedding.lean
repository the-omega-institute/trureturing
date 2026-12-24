/- GID: D5/S3/Combinatorics/Poset/HypercubeHeight/Embedding
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/HypercubeHeight/Embedding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minimum induced Boolean embedding height and dimension, ordinal sums, and chain suffixes. -/

import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Sum.Order

open Finset

namespace Hyperheight

/-- The finite Boolean cube on `n` coordinates, ordered by inclusion. -/
abbrev Cube (n : ℕ) := Finset (Fin n)

/-- An induced embedding into some finite Boolean cube using only layers through `h`. -/
def AdmitsHeight (α : Type*) [PartialOrder α] (h : ℕ) : Prop :=
  ∃ n, ∃ e : α ↪o Cube n, ∀ a, (e a).card ≤ h

/-- An induced embedding into the finite Boolean cube on `n` coordinates. -/
def AdmitsDimension (α : Type*) [PartialOrder α] (n : ℕ) : Prop :=
  Nonempty (α ↪o Cube n)

variable {α β ι : Type*} [PartialOrder α] [PartialOrder β]

private noncomputable def downsets (α : Type*) [Fintype α] [PartialOrder α] :
    α ↪o Finset α := by
  classical
  exact OrderEmbedding.ofMapLEIff (fun a => univ.filter (· ≤ a)) fun a b => by
    change univ.filter (· ≤ a) ⊆ univ.filter (· ≤ b) ↔ a ≤ b
    simp only [Finset.subset_iff, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h le_rfl, fun h _ hxa => hxa.trans h⟩

private noncomputable def reindex [Fintype ι] (e : α ↪o Finset ι) :
    α ↪o Cube (Fintype.card ι) :=
  e.trans (Finset.mapEmbedding (Fintype.equivFin ι).toEmbedding)

@[simp] private theorem card_reindex [Fintype ι] (e : α ↪o Finset ι) (a : α) :
    (reindex e a).card = (e a).card := by simp [reindex]

private theorem admitsDimension_card [Fintype α] : AdmitsDimension α (Fintype.card α) :=
  ⟨reindex (downsets α)⟩

private theorem admitsHeight_of_embedding [Fintype ι] {h : ℕ}
    (e : α ↪o Finset ι) (he : ∀ a, (e a).card ≤ h) : AdmitsHeight α h :=
  ⟨_, reindex e, by simpa using he⟩

private theorem admitsHeight_card [Fintype α] : AdmitsHeight α (Fintype.card α) :=
  admitsHeight_of_embedding (downsets α) fun _ => Finset.card_le_univ _

noncomputable def hStar (α : Type*) [Fintype α] [PartialOrder α] : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card α, admitsHeight_card⟩

noncomputable def dim₂ (α : Type*) [Fintype α] [PartialOrder α] : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card α, admitsDimension_card⟩

private theorem admitsHeight_hStar [Fintype α] : AdmitsHeight α (hStar α) := by
  classical
  exact Nat.find_spec _

theorem admitsDimension_dim₂ [Fintype α] : AdmitsDimension α (dim₂ α) := by
  classical
  exact Nat.find_spec _

private theorem hStar_le [Fintype α] {h : ℕ} (hh : AdmitsHeight α h) : hStar α ≤ h := by
  classical
  exact Nat.find_min' _ hh

theorem dim₂_le [Fintype α] {n : ℕ} (hn : AdmitsDimension α n) : dim₂ α ≤ n := by
  classical
  exact Nat.find_min' _ hn

theorem dim₂_le_iff [Fintype α] {n : ℕ} : dim₂ α ≤ n ↔ AdmitsDimension α n := by
  constructor
  · intro hn
    obtain ⟨e⟩ := admitsDimension_dim₂ (α := α)
    let i : Fin (dim₂ α) ↪ Fin n := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
    exact ⟨e.trans (Finset.mapEmbedding i)⟩
  · exact dim₂_le

private theorem hStar_mono [Fintype α] [Fintype β] (f : α ↪o β) : hStar α ≤ hStar β := by
  obtain ⟨n, g, hg⟩ := admitsHeight_hStar (α := β)
  exact hStar_le ⟨n, f.trans g, fun a => hg (f a)⟩

theorem hStar_congr [Fintype α] [Fintype β] (e : α ≃o β) : hStar α = hStar β :=
  le_antisymm (hStar_mono e.toOrderEmbedding) (hStar_mono e.symm.toOrderEmbedding)

private theorem dim₂_mono [Fintype α] [Fintype β] (f : α ↪o β) : dim₂ α ≤ dim₂ β := by
  obtain ⟨g⟩ := admitsDimension_dim₂ (α := β)
  exact dim₂_le ⟨f.trans g⟩

theorem dim₂_congr [Fintype α] [Fintype β] (e : α ≃o β) : dim₂ α = dim₂ β :=
  le_antisymm (dim₂_mono e.toOrderEmbedding) (dim₂_mono e.symm.toOrderEmbedding)

theorem dim₂_le_card [Fintype α] : dim₂ α ≤ Fintype.card α :=
  dim₂_le admitsDimension_card

private noncomputable def restrictCoordinates [DecidableEq ι] (e : α ↪o Finset ι)
    (U : Finset ι) (he : ∀ a, e a ⊆ U) : α ↪o Finset U :=
  OrderEmbedding.ofMapLEIff (fun a => (e a).subtype (· ∈ U)) fun a b => by
    rw [← e.le_iff_le]
    constructor
    · intro h x hx
      let y : U := ⟨x, he a hx⟩
      have hy : y ∈ (e a).subtype (· ∈ U) := Finset.mem_subtype.mpr hx
      exact Finset.mem_subtype.mp (h hy)
    · intro h x hx
      exact Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hx))

private theorem dim₂_le_support [Fintype α] [DecidableEq ι]
    (e : α ↪o Finset ι) (U : Finset ι) (he : ∀ a, e a ⊆ U) : dim₂ α ≤ U.card :=
  dim₂_le ⟨(restrictCoordinates e U he).trans (Finset.mapEmbedding U.equivFin.toEmbedding)⟩

/-- Every finite family of images uses at least the minimum number of coordinates. -/
theorem dim₂_le_usedCoordinates [Fintype α] {n : ℕ} (e : α ↪o Cube n) :
    dim₂ α ≤ (univ.biUnion e).card :=
  dim₂_le_support e (univ.biUnion e) fun a _ hx => mem_biUnion.mpr ⟨a, mem_univ _, hx⟩

/-- Minimizing ambient dimension is equivalent to minimizing the size of the image union. -/
private noncomputable def removeCommon [DecidableEq ι] (e : β ↪o Finset ι)
    (U : Finset ι) (he : ∀ b, U ⊆ e b) : β ↪o Finset ι :=
  OrderEmbedding.ofMapLEIff (fun b => e b \ U) fun a b => by
    rw [← e.le_iff_le]
    constructor
    · intro h x hx
      by_cases hU : x ∈ U
      · exact he b hU
      · exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨hx, hU⟩))).1
    · intro h x hx
      obtain ⟨hx, hU⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨h hx, hU⟩

private def lexLeft : α ↪o (α ⊕ₗ β) :=
  OrderEmbedding.ofMapLEIff Sum.inlₗ fun _ _ => Sum.Lex.inl_le_inl_iff

private def lexRight : β ↪o (α ⊕ₗ β) :=
  OrderEmbedding.ofMapLEIff Sum.inrₗ fun _ _ => Sum.Lex.inr_le_inr_iff

private theorem disjSum_subset_iff {ι κ : Type*} {s s' : Finset ι} {t t' : Finset κ} :
    s.disjSum t ⊆ s'.disjSum t' ↔ s ⊆ s' ∧ t ⊆ t' := by
  constructor
  · intro h
    exact ⟨fun _ hx => inl_mem_disjSum.mp (h (inl_mem_disjSum.mpr hx)),
      fun _ hx => inr_mem_disjSum.mp (h (inr_mem_disjSum.mpr hx))⟩
  · rintro ⟨hs, ht⟩
    exact Finset.disjSum_mono hs ht

private theorem image_ne_univ [Fintype ι] (e : α ↪o Finset ι)
    (noTop : ¬ ∃ a : α, IsTop a) (a : α) : e a ≠ univ := by
  intro h
  apply noTop
  exact ⟨a, fun x => e.le_iff_le.mp (by rw [h]; exact subset_univ _)⟩

private noncomputable def joinEmbeddings [Fintype ι] {κ : Type*}
    (e : α ↪o Finset ι) (f : β ↪o Finset κ) (noTop : ¬ ∃ a : α, IsTop a) :
    (α ⊕ₗ β) ↪o Finset (ι ⊕ κ) := by
  let g : (α ⊕ₗ β) → Finset (ι ⊕ κ) :=
    fun x => (ofLex x).elim (fun a => (e a).disjSum ∅) (fun b => univ.disjSum (f b))
  refine OrderEmbedding.ofMapLEIff g ?_
  change ∀ x y : α ⊕ β, g (toLex x) ≤ g (toLex y) ↔ toLex x ≤ toLex y
  rintro (x | x) (y | y)
  · change (e x).disjSum (∅ : Finset κ) ⊆ (e y).disjSum ∅ ↔ _
    rw [disjSum_subset_iff, Sum.Lex.inl_le_inl_iff]
    exact ⟨fun h => e.le_iff_le.mp h.1, fun h => ⟨e.monotone h, Subset.rfl⟩⟩
  · change (e x).disjSum (∅ : Finset κ) ⊆ univ.disjSum (f y) ↔ _
    exact ⟨fun _ => Sum.Lex.inl_le_inr x y,
      fun _ => disjSum_mono (subset_univ _) (empty_subset _)⟩
  · change univ.disjSum (f x) ⊆ (e y).disjSum ∅ ↔ _
    have hy : ¬ univ ⊆ e y :=
      fun h => image_ne_univ e noTop y (Finset.Subset.antisymm (subset_univ _) h)
    exact ⟨fun h => False.elim (hy (disjSum_subset_iff.mp h).1),
      fun h => False.elim (Sum.Lex.not_inr_le_inl h)⟩
  · change (univ : Finset ι).disjSum (f x) ⊆ univ.disjSum (f y) ↔ _
    rw [disjSum_subset_iff, Sum.Lex.inr_le_inr_iff]
    exact ⟨fun h => f.le_iff_le.mp h.2, fun h => ⟨Subset.rfl, f.monotone h⟩⟩

/-- A nonempty upper summand pays the full used dimension of the lower summand. -/
private theorem height_ordinalSum_lower [Fintype α] [Fintype β] [Nonempty β] :
    dim₂ α + hStar β ≤ hStar (α ⊕ₗ β) := by
  classical
  obtain ⟨n, e, he⟩ := admitsHeight_hStar (α := α ⊕ₗ β)
  let lower : α ↪o Cube n := lexLeft.trans e
  let upper : β ↪o Cube n := lexRight.trans e
  let U : Cube n := univ.biUnion lower
  have hLower (a : α) : lower a ⊆ U :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨a, mem_univ _, hx⟩
  have hUpper (b : β) : U ⊆ upper b := by
    intro x hx
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
    exact e.monotone (Sum.Lex.inl_le_inr a b) ha
  have hDim := dim₂_le_support lower U hLower
  let residual := removeCommon upper U hUpper
  have hCard (b : β) : (residual b).card + U.card = (upper b).card :=
    card_sdiff_add_card_eq_card (hUpper b)
  have hU : U.card ≤ hStar (α ⊕ₗ β) :=
    (card_le_card (hUpper (Classical.choice ‹Nonempty β›))).trans (he _)
  have hResidual : hStar β ≤ hStar (α ⊕ₗ β) - U.card := by
    apply hStar_le
    exact ⟨n, residual, fun b => by
      have hb : (upper b).card ≤ hStar (α ⊕ₗ β) := he _
      have hb' := hCard b
      omega⟩
  omega

/-- An empty lower summand satisfies the same no-greatest-element condition. -/
theorem height_ordinalSum [Fintype α] [Fintype β] [Nonempty β]
    (noTop : ¬ ∃ a : α, IsTop a) :
    hStar (α ⊕ₗ β) = dim₂ α + hStar β := by
  refine le_antisymm ?_ height_ordinalSum_lower
  obtain ⟨e⟩ := admitsDimension_dim₂ (α := α)
  obtain ⟨n, f, hf⟩ := admitsHeight_hStar (α := β)
  apply hStar_le
  apply admitsHeight_of_embedding (joinEmbeddings e f noTop)
  change ∀ x : α ⊕ β, (joinEmbeddings e f noTop (toLex x)).card ≤ _
  rintro (a | b)
  · change ((e a).disjSum (∅ : Cube n)).card ≤ _
    have ha : (e a).card ≤ dim₂ α := by simpa using card_le_univ (e a)
    simpa using ha.trans (Nat.le_add_right (dim₂ α) (hStar β))
  · change ((univ : Cube (dim₂ α)).disjSum (f b)).card ≤ _
    simpa using hf b

/-- The same glued embedding uses at most the sum of the two minimum dimensions. -/
theorem dimension_ordinalSum_upper [Fintype α] [Fintype β]
    (noTop : ¬ ∃ a : α, IsTop a) :
    dim₂ (α ⊕ₗ β) ≤ dim₂ α + dim₂ β := by
  obtain ⟨e⟩ := admitsDimension_dim₂ (α := α)
  obtain ⟨f⟩ := admitsDimension_dim₂ (α := β)
  have h := dim₂_le ⟨reindex (joinEmbeddings e f noTop)⟩
  simpa using h

/-- A minimum dimension embedding avoids the full set when the poset has no greatest point. -/
theorem height_le_dim₂_sub_one [Fintype α] (noTop : ¬ ∃ a : α, IsTop a) :
    hStar α ≤ dim₂ α - 1 := by
  obtain ⟨e⟩ := admitsDimension_dim₂ (α := α)
  apply hStar_le
  refine ⟨_, e, fun a => ?_⟩
  have hlt : (e a).card < (univ : Cube (dim₂ α)).card :=
    card_lt_card (lt_of_le_of_ne (subset_univ _) (image_ne_univ e noTop a))
  simp at hlt
  omega

private theorem fin_rank_bound {k : ℕ} {f : Fin (k + 1) → ℕ} (hf : StrictMono f)
    (i : Fin (k + 1)) : f 0 + i.val ≤ f i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i hi =>
    have h := hf (Fin.castSucc_lt_succ (i := i))
    change f 0 + i.val ≤ f i.castSucc at hi
    change f 0 + (i.val + 1) ≤ f i.succ
    omega

private def chainEmbedding (k : ℕ) : Fin k ↪o Cube k :=
  OrderEmbedding.ofStrictMono Finset.Iio fun _ _ hab => Finset.Iio_ssubset_Iio hab

theorem height_chain (k : ℕ) : hStar (Fin (k + 1)) = k := by
  apply le_antisymm
  · apply hStar_le
    refine ⟨k + 1, chainEmbedding (k + 1), fun i => ?_⟩
    change (Finset.Iio i).card ≤ k
    rw [Fin.card_Iio]
    exact Nat.le_of_lt_succ i.isLt
  · obtain ⟨n, e, he⟩ := admitsHeight_hStar (α := Fin (k + 1))
    have hr := fin_rank_bound (Finset.card_strictMono.comp e.strictMono) (Fin.last k)
    have hh := he (Fin.last k)
    change (e 0).card + k ≤ (e (Fin.last k)).card at hr
    omega

theorem dim₂_empty [Fintype α] [IsEmpty α] : dim₂ α = 0 := by
  have h := dim₂_le_card (α := α)
  simpa using h

/-- Height of an ordinal sum ending in a nonempty chain. -/
private theorem height_chain_suffix [Fintype α] {k : ℕ} (noTop : ¬ ∃ a : α, IsTop a) :
    hStar (α ⊕ₗ Fin (k + 1)) = dim₂ α + k := by
  rw [height_ordinalSum noTop, height_chain]

theorem extremal_height_chain_suffix [Fintype α] {k : ℕ}
    (noTop : ¬ ∃ a : α, IsTop a) :
    hStar (α ⊕ₗ Fin (k + 1)) = Fintype.card (α ⊕ₗ Fin (k + 1)) - 1 ↔
      dim₂ α = Fintype.card α := by
  rw [height_chain_suffix noTop, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- The equality partial order on `Fin n`. -/
def Antichain (n : ℕ) := Fin n

instance (n : ℕ) : Fintype (Antichain n) := inferInstanceAs (Fintype (Fin n))
instance (n : ℕ) : DecidableEq (Antichain n) := inferInstanceAs (DecidableEq (Fin n))
instance (n : ℕ) : PartialOrder (Antichain n) where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ => Eq.trans
  le_antisymm := fun _ _ h _ => h

private def antichainIndex {n : ℕ} (i : Antichain n) : Fin n := i

private def antichainEmbedding (n : ℕ) : Antichain n ↪o Cube n :=
  OrderEmbedding.ofMapLEIff (fun i => ({antichainIndex i} : Cube n)) fun x y => by
    exact Finset.singleton_subset_iff.trans Finset.mem_singleton

private theorem height_antichain (k : ℕ) : hStar (Antichain (k + 2)) = 1 := by
  apply le_antisymm
  · exact hStar_le ⟨_, antichainEmbedding _, fun _ => card_singleton _ |>.le⟩
  · obtain ⟨n, e, he⟩ := admitsHeight_hStar (α := Antichain (k + 2))
    let a : Antichain (k + 2) := (0 : Fin (k + 2))
    let b : Antichain (k + 2) := (1 : Fin (k + 2))
    have hab : a ≠ b := fun h => by
      have hv := congrArg Fin.val h
      change (0 : ℕ) = 1 at hv
      omega
    have ha : (e a).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he0
      apply hab
      exact e.le_iff_le.mp (he0 ▸ empty_subset (e b))
    exact (Finset.card_pos.mpr ha).trans_le (he a)

private def chainAndAntichainEmbedding (k r : ℕ) :
    (Fin k ⊕ Antichain r) ↪o Finset (Fin k ⊕ Fin r) := by
  let g : Fin k ⊕ Antichain r → Finset (Fin k ⊕ Fin r) :=
    Sum.elim (fun i => (Finset.Iic i).disjSum ∅) (fun j => (∅ : Cube k).disjSum {antichainIndex j})
  refine OrderEmbedding.ofMapLEIff g ?_
  rintro (i | i) (j | j)
  · change (Finset.Iic i).disjSum (∅ : Cube r) ⊆ (Finset.Iic j).disjSum ∅ ↔ _
    rw [disjSum_subset_iff, Sum.inl_le_inl_iff]
    simp
  · change (Finset.Iic i).disjSum (∅ : Cube r) ⊆ (∅ : Cube k).disjSum {antichainIndex j} ↔ _
    rw [disjSum_subset_iff]
    exact ⟨fun h => False.elim (notMem_empty i (h.1 (mem_Iic.mpr le_rfl))),
      fun h => False.elim (Sum.not_inl_le_inr h)⟩
  · change (∅ : Cube k).disjSum {antichainIndex i} ⊆ (Finset.Iic j).disjSum ∅ ↔ _
    rw [disjSum_subset_iff]
    exact ⟨fun h => False.elim (notMem_empty (i : Fin r) (h.2 (mem_singleton_self _))),
      fun h => False.elim (Sum.not_inr_le_inl h)⟩
  · change (∅ : Cube k).disjSum {antichainIndex i} ⊆ (∅ : Cube k).disjSum {antichainIndex j} ↔ _
    rw [disjSum_subset_iff, Sum.inr_le_inr_iff]
    exact ⟨fun h => Finset.mem_singleton.mp (Finset.singleton_subset_iff.mp h.2),
      fun h => ⟨Subset.rfl, Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mpr h)⟩⟩

/-- A nonempty isolated antichain forces the first chain image to be nonempty. -/
private theorem height_chainAndAntichain (k r : ℕ) :
    hStar (Fin (k + 1) ⊕ Antichain (r + 1)) = k + 1 := by
  apply le_antisymm
  · apply hStar_le
    apply admitsHeight_of_embedding (chainAndAntichainEmbedding (k + 1) (r + 1))
    rintro (i | j)
    · change ((Finset.Iic i).disjSum (∅ : Cube (r + 1))).card ≤ k + 1
      simp only [Finset.card_disjSum, Fin.card_Iic, Finset.card_empty, Nat.add_zero]
      exact i.isLt
    · change ((∅ : Cube (k + 1)).disjSum ({antichainIndex j} : Cube (r + 1))).card ≤ k + 1
      rw [Finset.card_disjSum, Finset.card_empty, Finset.card_singleton, Nat.zero_add]
      omega
  · obtain ⟨n, e, he⟩ := admitsHeight_hStar (α := Fin (k + 1) ⊕ Antichain (r + 1))
    let c : Fin (k + 1) ↪o Cube n :=
      (OrderEmbedding.ofMapLEIff Sum.inl (fun _ _ => Sum.inl_le_inl_iff)).trans e
    let j : Antichain (r + 1) := (0 : Fin (r + 1))
    have h0 : (c 0).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro h
      have hs : c 0 ⊆ e (Sum.inr j) := h ▸ empty_subset _
      exact Sum.not_inl_le_inr (e.le_iff_le.mp hs)
    have hp := Finset.card_pos.mpr h0
    have hr := fin_rank_bound (Finset.card_strictMono.comp c.strictMono) (Fin.last k)
    have hh : (c (Fin.last k)).card ≤ _ := he (Sum.inl (Fin.last k))
    change (c 0).card + k ≤ (c (Fin.last k)).card at hr
    omega

abbrev L (k : ℕ) := Fin (k + 1) ⊕ Antichain 1
abbrev Z := Fin 2 ⊕ Antichain 2

theorem height_A3 : hStar (Antichain 3) = 1 := height_antichain 1
theorem height_A4 : hStar (Antichain 4) = 1 := height_antichain 2
theorem height_Z : hStar Z = 2 := height_chainAndAntichain 1 1
/-- `L k` is the screen's `L_(k+2)`. -/
theorem height_L (k : ℕ) : hStar (L k) = k + 1 := height_chainAndAntichain k 0

private noncomputable def splitTop {a : α} (ha : IsTop a) :
    ({x : α // x ≠ a} ⊕ₗ Fin 1) ≃o α := by
  classical
  let singletonEquiv : Fin 1 ≃ {x : α // ¬ x ≠ a} :=
    { toFun := fun _ => ⟨a, by simp⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun x => Subtype.ext (not_ne_iff.mp x.property).symm }
  let g : ({x : α // x ≠ a} ⊕ Fin 1) ≃ α :=
    (Equiv.sumCongr (Equiv.refl _) singletonEquiv).trans (Equiv.sumCompl (· ≠ a))
  refine { toEquiv := g, map_rel_iff' := ?_ }
  change ∀ x y : {x : α // x ≠ a} ⊕ Fin 1, g x ≤ g y ↔ toLex x ≤ toLex y
  rintro (x | x) (y | y)
  · exact (Sum.Lex.inl_le_inl_iff (β := Fin 1) (a := x) (b := y)).symm
  · exact ⟨fun _ => Sum.Lex.inl_le_inr x y, fun _ => ha x⟩
  · exact ⟨fun h => False.elim (y.property (le_antisymm (ha y) h)),
      fun h => False.elim (Sum.Lex.not_inr_le_inl h)⟩
  · exact ⟨fun _ => Sum.Lex.inr_le_inr_iff.mpr (le_of_eq (Subsingleton.elim x y)),
      fun _ => le_rfl⟩

private def finOrdinalSum (m n : ℕ) : (Fin m ⊕ₗ Fin n) ≃o Fin (m + n) :=
  (monoEquivOfFin _ (by rw [Fintype.card_lex, Fintype.card_sum]; simp)).symm

universe u

/-- A nonempty final chain whose remainder is empty or has no greatest element. -/
structure ChainSuffix (P : Type u) [PartialOrder P] where
  remainder : Type u
  [order : PartialOrder remainder]
  [finite : Fintype remainder]
  lengthPred : ℕ
  noTop : ¬ ∃ a : remainder, IsTop a
  iso : P ≃o (remainder ⊕ₗ Fin (lengthPred + 1))

attribute [instance] ChainSuffix.order ChainSuffix.finite

/-- Repeatedly peel off a greatest element until the remainder has none. -/
theorem exists_chainSuffix (P : Type u) [PartialOrder P] [Fintype P]
    (hTop : ∃ a : P, IsTop a) : Nonempty (ChainSuffix P) := by
  suffices peel : ∀ n (Q : Type u) [PartialOrder Q] [Fintype Q],
      Fintype.card Q = n → (∃ a : Q, IsTop a) → Nonempty (ChainSuffix Q) from
    peel _ P rfl hTop
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hCard hQ
    obtain ⟨a, ha⟩ := hQ
    classical
    let R := {x : Q // x ≠ a}
    let instR : Fintype R := Fintype.ofFinite R
    let e : Q ≃o (R ⊕ₗ Fin 1) := (splitTop ha).symm
    have hR : Fintype.card R < n := by
      rw [← hCard]
      exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
        (fun h => by
          obtain ⟨x, hx⟩ := h a
          exact x.property hx)
    by_cases hr : ∃ b : R, IsTop b
    · obtain ⟨s⟩ := ih _ hR R rfl hr
      refine ⟨⟨s.remainder, s.lengthPred + 1, s.noTop, ?_⟩⟩
      exact e.trans <| (OrderIso.sumLexCongr s.iso (OrderIso.refl _)).trans <|
        (OrderIso.sumLexAssoc _ _ _).trans <|
          OrderIso.sumLexCongr (OrderIso.refl _) (finOrdinalSum _ _)
    · exact ⟨⟨R, 0, hr, e⟩⟩

theorem ChainSuffix.extremal_iff {P : Type*} [PartialOrder P] [Fintype P] (s : ChainSuffix P) :
    hStar P = Fintype.card P - 1 ↔ dim₂ s.remainder = Fintype.card s.remainder := by
  rw [hStar_congr s.iso, Fintype.card_congr s.iso.toEquiv, extremal_height_chain_suffix s.noTop]

end Hyperheight
