/- GID: D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/HypercubeHeight/DimensionBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boolean 2-dimension of ordinal sums and of the extremal blocks. -/

import D5.S3.Combinatorics.Poset.HypercubeHeight.Embedding
import Mathlib.Data.List.Basic
import Mathlib.Combinatorics.SetFamily.LYM

open Finset

namespace Hyperheight

/-- The possible blocks in the extremal Boolean-dimension classification. -/
inductive Block
  | a3
  | a4
  | z
  | ell (k : ℕ)

def Block.Poset : Block → Type
  | .a3 => Antichain 3
  | .a4 => Antichain 4
  | .z => Z
  | .ell k => L k

instance (b : Block) : PartialOrder b.Poset :=
  match b with
  | .a3 => inferInstanceAs (PartialOrder (Antichain 3))
  | .a4 => inferInstanceAs (PartialOrder (Antichain 4))
  | .z => inferInstanceAs (PartialOrder Z)
  | .ell k => inferInstanceAs (PartialOrder (L k))

instance (b : Block) : Fintype b.Poset :=
  match b with
  | .a3 => inferInstanceAs (Fintype (Antichain 3))
  | .a4 => inferInstanceAs (Fintype (Antichain 4))
  | .z => inferInstanceAs (Fintype Z)
  | .ell k => inferInstanceAs (Fintype (L k))

instance (b : Block) : Nonempty b.Poset := by
  cases b with
  | a3 => exact ⟨(0 : Fin 3)⟩
  | a4 => exact ⟨(0 : Fin 4)⟩
  | z => exact ⟨(Sum.inl 0 : Z)⟩
  | ell k => exact ⟨(Sum.inl 0 : L k)⟩

def BlockStack : List Block → Type
  | [] => PEmpty
  | b :: bs => b.Poset ⊕ₗ BlockStack bs

instance stackOrder : (bs : List Block) → PartialOrder (BlockStack bs)
  | [] => inferInstanceAs (PartialOrder PEmpty)
  | b :: bs => by
    letI := stackOrder bs
    exact inferInstanceAs (PartialOrder (b.Poset ⊕ₗ BlockStack bs))

instance stackFintype : (bs : List Block) → Fintype (BlockStack bs)
  | [] => inferInstanceAs (Fintype PEmpty)
  | b :: bs => by
    letI := stackFintype bs
    exact inferInstanceAs (Fintype (b.Poset ⊕ₗ BlockStack bs))


variable {A B : Type*} [PartialOrder A] [PartialOrder B] [Fintype A] [Fintype B]

/-- The two summands need disjoint coordinates even when the ordinal cut has endpoints. -/
private theorem dimension_ordinalSum_lower : dim₂ A + dim₂ B ≤ dim₂ (A ⊕ₗ B) := by
  classical
  obtain ⟨e⟩ := admitsDimension_dim₂ (α := A ⊕ₗ B)
  let n := dim₂ (A ⊕ₗ B)
  let left : A ↪o Cube n :=
    OrderEmbedding.ofMapLEIff (fun a => e (Sum.inlₗ a))
      fun _ _ => e.le_iff_le.trans Sum.Lex.inl_le_inl_iff
  let U : Cube n := univ.biUnion left
  have hLeft : dim₂ A ≤ U.card := dim₂_le_usedCoordinates left
  have hCommon (b : B) : U ⊆ e (Sum.inrₗ b) := by
    intro x hx
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    exact e.monotone (Sum.Lex.inl_le_inr a b) ha
  let right : B ↪o Finset (Uᶜ : Cube n) :=
    OrderEmbedding.ofMapLEIff (fun b => (e (Sum.inrₗ b)).subtype (· ∈ Uᶜ)) fun b c => by
      have reflect : e (Sum.inrₗ b) ≤ e (Sum.inrₗ c) ↔ b ≤ c :=
        e.le_iff_le.trans Sum.Lex.inr_le_inr_iff
      rw [← reflect]
      constructor
      · intro h x hx
        by_cases hU : x ∈ U
        · exact hCommon c hU
        · let y : (Uᶜ : Cube n) := ⟨x, mem_compl.mpr hU⟩
          have hy : y ∈ (e (Sum.inrₗ b)).subtype (· ∈ Uᶜ) := mem_subtype.mpr hx
          exact mem_subtype.mp (h hy)
      · intro h _ hy
        exact mem_subtype.mpr (h (mem_subtype.mp hy))
  have hRight := dim₂_le ⟨right.trans
    (Finset.mapEmbedding (Uᶜ : Cube n).equivFin.toEmbedding)⟩
  rw [card_compl, Fintype.card_fin] at hRight
  have hU : U.card ≤ n := by simpa using card_le_univ U
  omega

/-- BHLT Proposition 12(2) at a cut whose lower side has no greatest element. -/
theorem dimension_ordinalSum (noTop : ¬ ∃ a : A, IsTop a) :
    dim₂ (A ⊕ₗ B) = dim₂ A + dim₂ B :=
  le_antisymm (dimension_ordinalSum_upper noTop) dimension_ordinalSum_lower

/-- BHLT Proposition 22(1) at the same cut. -/
theorem dimension_ordinalSum_extremal_iff (noTop : ¬ ∃ a : A, IsTop a) :
    dim₂ (A ⊕ₗ B) = Fintype.card (A ⊕ₗ B) ↔
      dim₂ A = Fintype.card A ∧ dim₂ B = Fintype.card B := by
  rw [dimension_ordinalSum noTop, Fintype.card_lex, Fintype.card_sum]
  have hA := dim₂_le_card (α := A)
  have hB := dim₂_le_card (α := B)
  omega

/-- Sperner's bound applied to the image of the equality order. -/
private theorem antichain_card_le_choose {r n : ℕ} (e : Antichain r ↪o Cube n) :
    r ≤ n.choose (n / 2) := by
  let family : Finset (Cube n) := univ.map e.toEmbedding
  have h : IsAntichain (· ⊆ ·) (family : Set (Cube n)) := by
    intro x hx y hy hne hxy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := mem_map.mp hy
    have hab : a = b := e.le_iff_le.mp hxy
    exact hne (congrArg e hab)
  simpa [family, show Fintype.card (Antichain r) = r from Fintype.card_fin r] using h.sperner

/-- The middle layer attains Sperner's bound as a supply of incomparable images. -/
theorem admitsDimension_antichain_iff {r n : ℕ} :
    AdmitsDimension (Antichain r) n ↔ r ≤ n.choose (n / 2) := by
  constructor
  · rintro ⟨e⟩
    exact antichain_card_le_choose e
  · intro h
    let layer : Finset (Cube n) := (univ : Cube n).powersetCard (n / 2)
    have hCard : layer.card = n.choose (n / 2) := by simp [layer, card_powersetCard]
    let index (a : Antichain r) : Fin r := a
    let f : Antichain r → layer := fun a => layer.equivFin.symm (Fin.castLE (hCard ▸ h) (index a))
    have hf : Function.Injective f := fun a b hab =>
      Fin.castLE_injective _ (layer.equivFin.symm.injective hab)
    refine ⟨OrderEmbedding.ofMapLEIff (fun a => (f a).val) fun a b => ?_⟩
    change (f a).val ⊆ (f b).val ↔ a = b
    have hRank (a : Antichain r) : (f a).val.card = n / 2 :=
      (mem_powersetCard.mp (f a).property).2
    exact ⟨fun hs => hf (Subtype.ext (eq_of_subset_of_card_le hs (by rw [hRank, hRank]))),
      fun he => he ▸ Subset.rfl⟩

theorem dimension_A2 : dim₂ (Antichain 2) = 2 := by
  have hUpper := dim₂_le_card (α := Antichain 2)
  change dim₂ (Antichain 2) ≤ 2 at hUpper
  by_contra h
  obtain ⟨e⟩ := (dim₂_le_iff (n := 1)).mp (show dim₂ (Antichain 2) ≤ 1 by omega)
  exact (by decide : ¬ 2 ≤ Nat.choose 1 (1 / 2)) (antichain_card_le_choose e)

theorem dimension_antichain_lt_card {r : ℕ} (hr : 5 ≤ r) : dim₂ (Antichain r) < r := by
  let n := r - 1
  have hn : 4 ≤ n := by omega
  have hTwo : r ≤ n.choose 2 := by
    rw [Nat.choose_two_right]
    have hProd : n * 3 ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have h := dim₂_le (admitsDimension_antichain_iff.mpr (hTwo.trans (Nat.choose_le_middle 2 n)))
  omega

theorem dimension_A3 : dim₂ (Antichain 3) = 3 := by
  have hUpper := dim₂_le_card (α := Antichain 3)
  change dim₂ (Antichain 3) ≤ 3 at hUpper
  by_contra h
  obtain ⟨e⟩ := (dim₂_le_iff (n := 2)).mp (show dim₂ (Antichain 3) ≤ 2 by omega)
  exact (by decide : ¬ 3 ≤ Nat.choose 2 (2 / 2)) (antichain_card_le_choose e)

theorem dimension_A4 : dim₂ (Antichain 4) = 4 := by
  have hUpper := dim₂_le_card (α := Antichain 4)
  change dim₂ (Antichain 4) ≤ 4 at hUpper
  by_contra h
  obtain ⟨e⟩ := (dim₂_le_iff (n := 3)).mp (show dim₂ (Antichain 4) ≤ 3 by omega)
  exact (by decide : ¬ 4 ≤ Nat.choose 3 (3 / 2)) (antichain_card_le_choose e)

private theorem no_Z_in_three :
    ∀ a b c d : Cube 3, a ⊂ b →
      ¬ a ⊆ c → ¬ c ⊆ b → ¬ a ⊆ d → ¬ d ⊆ b → ¬ c ⊆ d → ¬ d ⊆ c → False := by
  intro a b c d hab hac hcb had hdb hcd hdc
  obtain ⟨x, hxa, hxc⟩ := Finset.not_subset.mp hac
  obtain ⟨y, hyc, hyb⟩ := Finset.not_subset.mp hcb
  obtain ⟨z, hzb, hza⟩ := Finset.exists_of_ssubset hab
  have hxb := hab.subset hxa
  have hxy : x ≠ y := fun h => hyb (h ▸ hxb)
  have hxz : x ≠ z := fun h => hza (h ▸ hxa)
  have hyz : y ≠ z := fun h => hyb (h.symm ▸ hzb)
  have hcoords : ({x, y, z} : Finset (Fin 3)) = univ :=
    Finset.eq_univ_of_card _ (by simp [hxy, hxz, hyz])
  have coord (w : Fin 3) : w = x ∨ w = y ∨ w = z := by
    have hw : w ∈ ({x, y, z} : Finset (Fin 3)) := hcoords.symm ▸ mem_univ w
    simpa using hw
  -- Of the three coordinates, only x is in a and only y is outside b.
  obtain ⟨v, hva, hvd⟩ := Finset.not_subset.mp had
  have hxd : x ∉ d := by
    rcases coord v with rfl | rfl | rfl
    · exact hvd
    · exact (hyb (hab.subset hva)).elim
    · exact (hza hva).elim
  obtain ⟨w, hwd, hwb⟩ := Finset.not_subset.mp hdb
  have hyd : y ∈ d := by
    rcases coord w with rfl | rfl | rfl
    · exact (hwb hxb).elim
    · exact hwd
    · exact (hwb hzb).elim
  -- Both c and d omit x and contain y. They can only differ on z.
  obtain ⟨i, hic, hid⟩ := Finset.not_subset.mp hcd
  have hzd : z ∉ d := by
    rcases coord i with rfl | rfl | rfl
    · exact (hxc hic).elim
    · exact (hid hyd).elim
    · exact hid
  obtain ⟨j, hjd, hjc⟩ := Finset.not_subset.mp hdc
  rcases coord j with rfl | rfl | rfl
  · exact hxd hjd
  · exact hjc hyc
  · exact hzd hjd

theorem dimension_Z : dim₂ Z = 4 := by
  have hUpper := dim₂_le_card (α := Z)
  change dim₂ Z ≤ Fintype.card (Fin 2 ⊕ Fin 2) at hUpper
  simp at hUpper
  by_contra h
  obtain ⟨e⟩ := (dim₂_le_iff (n := 3)).mp (show dim₂ Z ≤ 3 by omega)
  let a : Z := Sum.inl 0
  let b : Z := Sum.inl 1
  let c : Z := Sum.inr (0 : Fin 2)
  let d : Z := Sum.inr (1 : Fin 2)
  refine no_Z_in_three (e a) (e b) (e c) (e d)
    (e.strictMono (Sum.inl_lt_inl_iff.mpr (by decide))) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h => Sum.not_inl_le_inr (e.le_iff_le.mp h)
  · exact fun h => Sum.not_inr_le_inl (e.le_iff_le.mp h)
  · exact fun h => Sum.not_inl_le_inr (e.le_iff_le.mp h)
  · exact fun h => Sum.not_inr_le_inl (e.le_iff_le.mp h)
  · exact fun h => (by decide : (0 : Fin 2) ≠ 1)
      (Sum.inr_le_inr_iff.mp (e.le_iff_le.mp h))
  · exact fun h => (by decide : (1 : Fin 2) ≠ 0)
      (Sum.inr_le_inr_iff.mp (e.le_iff_le.mp h))

theorem dimension_L (k : ℕ) : dim₂ (L k) = k + 2 := by
  have hNoTop : ¬ ∃ x : L k, IsTop x := by
    rintro ⟨a | b, h⟩
    · exact Sum.not_inr_le_inl (h (Sum.inr (0 : Fin 1)))
    · exact Sum.not_inl_le_inr (h (Sum.inl 0))
  have hLower := height_le_dim₂_sub_one hNoTop
  rw [height_L] at hLower
  have hUpper := dim₂_le_card (α := L k)
  have hCard : Fintype.card (L k) = k + 2 := by
    change Fintype.card (Fin (k + 1) ⊕ Fin 1) = _
    simp
  omega

private theorem Block.dimension_eq_card (b : Block) : dim₂ b.Poset = Fintype.card b.Poset := by
  cases b with
  | a3 => exact dimension_A3
  | a4 => exact dimension_A4
  | z =>
    change dim₂ Z = Fintype.card (Fin 2 ⊕ Fin 2)
    simpa using dimension_Z
  | ell k =>
    change dim₂ (L k) = Fintype.card (Fin (k + 1) ⊕ Fin 1)
    simpa using dimension_L k

theorem dimension_blockStack (bs : List Block) : dim₂ (BlockStack bs) = Fintype.card (BlockStack bs) := by
  induction bs with
  | nil =>
    change dim₂ PEmpty = Fintype.card PEmpty
    simp [dim₂_empty]
  | cons b bs ih =>
    change dim₂ (b.Poset ⊕ₗ BlockStack bs) = Fintype.card (b.Poset ⊕ₗ BlockStack bs)
    have hl : Fintype.card b.Poset + Fintype.card (BlockStack bs) ≤
        dim₂ (b.Poset ⊕ₗ BlockStack bs) := by
      rw [← b.dimension_eq_card, ← ih]
      exact dimension_ordinalSum_lower
    apply le_antisymm dim₂_le_card
    simpa only [Fintype.card_lex, Fintype.card_sum] using hl

theorem extremalDimension_of_blockStack {P : Type*} [Fintype P] [PartialOrder P]
    (h : ∃ bs : List Block, Nonempty (P ≃o BlockStack bs)) : dim₂ P = Fintype.card P := by
  obtain ⟨bs, ⟨e⟩⟩ := h
  rw [dim₂_congr e, Fintype.card_congr e.toEquiv, dimension_blockStack]

end Hyperheight
