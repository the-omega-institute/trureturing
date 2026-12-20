/- GID: D5/S3/Combinatorics/Poset/HypercubeHeight/Classification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/HypercubeHeight/Classification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact extremal hypercube-height classification for nonempty finite posets. -/

import D5.S3.Combinatorics.Poset.HypercubeHeight.DimensionClassification

open Finset

namespace Hyperheight

private def stackAppend (bs : List Block) (b : Block) :
    BlockStack (bs ++ [b]) ≃o (BlockStack bs ⊕ₗ b.Poset) := by
  induction bs with
  | nil =>
    change (b.Poset ⊕ₗ PEmpty) ≃o (PEmpty ⊕ₗ b.Poset)
    exact (OrderIso.sumLexEmpty (α := b.Poset) (β := PEmpty)).trans
      (OrderIso.emptySumLex (α := b.Poset) (β := PEmpty)).symm
  | cons a as ih =>
    exact (OrderIso.sumLexCongr (OrderIso.refl a.Poset) ih).trans
      (OrderIso.sumLexAssoc _ _ _).symm

private theorem noTop_antichain (k : ℕ) : ¬ ∃ a : Antichain (k + 2), IsTop a := by
  rintro ⟨a, ha⟩
  have h0 : (0 : Fin (k + 2)) = a := ha (0 : Fin (k + 2))
  have h1 : (1 : Fin (k + 2)) = a := ha (1 : Fin (k + 2))
  have h := congrArg Fin.val (h0.trans h1.symm)
  change (0 : ℕ) = 1 at h
  omega

private theorem noTop_disjoint {A B : Type*} [PartialOrder A] [PartialOrder B]
    [Nonempty A] [Nonempty B] : ¬ ∃ a : A ⊕ B, IsTop a := by
  rintro ⟨a | b, h⟩
  · exact Sum.not_inr_le_inl (h (Sum.inr (Classical.choice ‹Nonempty B›)))
  · exact Sum.not_inl_le_inr (h (Sum.inl (Classical.choice ‹Nonempty A›)))

private instance (k : ℕ) : Nonempty (Antichain (k + 1)) := ⟨(0 : Fin (k + 1))⟩

private theorem Block.noTop (b : Block) : ¬ ∃ a : b.Poset, IsTop a := by
  cases b with
  | a3 => exact noTop_antichain 1
  | a4 => exact noTop_antichain 2
  | z => exact noTop_disjoint (A := Fin 2) (B := Antichain 2)
  | ell k => exact noTop_disjoint (A := Fin (k + 1)) (B := Antichain 1)

private theorem noTop_sumLex {A B : Type*} [PartialOrder A] [PartialOrder B]
    (hA : ¬ ∃ a : A, IsTop a) (hB : ¬ ∃ b : B, IsTop b) :
    ¬ ∃ c : A ⊕ₗ B, IsTop c := by
  change ¬ ∃ c : A ⊕ B, IsTop (toLex c)
  rintro ⟨a | b, h⟩
  · exact hA ⟨a, fun x => Sum.Lex.inl_le_inl_iff.mp (h (Sum.inlₗ x))⟩
  · exact hB ⟨b, fun x => Sum.Lex.inr_le_inr_iff.mp (h (Sum.inrₗ x))⟩

private theorem stack_noTop (bs : List Block) : ¬ ∃ a : BlockStack bs, IsTop a := by
  induction bs with
  | nil => exact fun ⟨a, _⟩ => PEmpty.elim a
  | cons b bs ih => exact noTop_sumLex b.noTop ih

private theorem block_height_extremal_iff (b : Block) :
    hStar b.Poset = Fintype.card b.Poset - 1 ↔ ∃ k, b = .ell k := by
  cases b with
  | a3 =>
    change hStar (Antichain 3) = Fintype.card (Fin 3) - 1 ↔ _
    simp [height_A3]
  | a4 =>
    change hStar (Antichain 4) = Fintype.card (Fin 4) - 1 ↔ _
    simp [height_A4]
  | z =>
    change hStar Z = Fintype.card (Fin 2 ⊕ Fin 2) - 1 ↔ _
    simp [height_Z]
  | ell k =>
    change hStar (L k) = Fintype.card (Fin (k + 1) ⊕ Fin 1) - 1 ↔ _
    simp [height_L]

/-- Terminals in the height classification. -/
inductive Terminal
  | chain (k : ℕ)
  | ell (k : ℕ)

def Terminal.Poset : Terminal → Type
  | .chain k => Fin (k + 1)
  | .ell k => L k

instance (t : Terminal) : PartialOrder t.Poset :=
  match t with
  | .chain k => inferInstanceAs (PartialOrder (Fin (k + 1)))
  | .ell k => inferInstanceAs (PartialOrder (L k))

/-- A finite ordinal stack followed by a nonempty chain or a chain with one isolated point. -/
def HasExtremalHeightShape (P : Type*) [PartialOrder P] : Prop :=
  ∃ (bs : List Block) (t : Terminal), Nonempty (P ≃o (BlockStack bs ⊕ₗ t.Poset))

private theorem classifyDimAll (classify : ExtremalDimensionClassification)
    (P : Type) [Fintype P] [PartialOrder P] :
    dim₂ P = Fintype.card P ↔ ∃ bs : List Block, Nonempty (P ≃o BlockStack bs) := by
  cases isEmpty_or_nonempty P with
  | inl h =>
    let emptyIso : P ≃o BlockStack [] :=
      { toEquiv := Equiv.equivOfIsEmpty P PEmpty
        map_rel_iff' := fun {a} => isEmptyElim a }
    exact ⟨fun _ => ⟨[], ⟨emptyIso⟩⟩, fun _ => by simp [dim₂_empty]⟩
  | inr h => exact classify P

private theorem extremal_terminal_of_noTop {P : Type} [Fintype P] [PartialOrder P]
    [Nonempty P] (classify : ExtremalDimensionClassification)
    (noTop : ¬ ∃ a : P, IsTop a) (h : hStar P = Fintype.card P - 1) :
    HasExtremalHeightShape P := by
  have hCard : 1 < Fintype.card P := by
    by_contra! hSmall
    have hs := Fintype.card_le_one_iff_subsingleton.mp hSmall
    exact noTop ⟨Classical.choice ‹Nonempty P›, fun _ => le_of_eq (hs.elim _ _)⟩
  have hLower := height_le_dim₂_sub_one noTop
  have hUpper := dim₂_le_card (α := P)
  have hDim : dim₂ P = Fintype.card P := by omega
  obtain ⟨bs, ⟨e⟩⟩ := (classify P).mp hDim
  rcases List.eq_nil_or_concat' bs with rfl | ⟨initial, b, rfl⟩
  · exact (PEmpty.elim (e (Classical.choice ‹Nonempty P›)) : HasExtremalHeightShape P)
  · let f := e.trans (stackAppend initial b)
    have hp : dim₂ (BlockStack initial) = Fintype.card (BlockStack initial) := by
      have hSum := dimension_ordinalSum_upper (β := b.Poset) (stack_noTop initial)
      have hB := dim₂_le_card (α := b.Poset)
      have hP := dim₂_le_card (α := BlockStack initial)
      rw [← dim₂_congr f, hDim, Fintype.card_congr f.toEquiv,
        Fintype.card_lex, Fintype.card_sum] at hSum
      omega
    have ht := h
    rw [hStar_congr f, height_ordinalSum (stack_noTop initial), hp,
      Fintype.card_congr f.toEquiv, Fintype.card_lex, Fintype.card_sum] at ht
    have hB := Fintype.card_pos (α := b.Poset)
    obtain ⟨k, rfl⟩ := (block_height_extremal_iff b).mp (by omega)
    exact ⟨initial, .ell k, ⟨f⟩⟩

/-- Both directions of Question 6, conditional on the extremal dimension theorem. -/
private theorem question6_small
    (classify : ExtremalDimensionClassification) (P : Type) [Fintype P] [PartialOrder P]
    [Nonempty P] :
    hStar P = Fintype.card P - 1 ↔ HasExtremalHeightShape P := by
  constructor
  · intro h
    by_cases hTop : ∃ a : P, IsTop a
    · obtain ⟨s⟩ := exists_chainSuffix P hTop
      obtain ⟨bs, ⟨e⟩⟩ := (classifyDimAll classify s.remainder).mp (s.extremal_iff.mp h)
      exact ⟨bs, .chain s.lengthPred, ⟨s.iso.trans (OrderIso.sumLexCongr e (OrderIso.refl _))⟩⟩
    · exact extremal_terminal_of_noTop classify hTop h
  · rintro ⟨bs, t, ⟨e⟩⟩
    have hDim := (classifyDimAll classify (BlockStack bs)).mpr ⟨bs, ⟨OrderIso.refl _⟩⟩
    cases t with
    | chain k =>
      let f : P ≃o (BlockStack bs ⊕ₗ Fin (k + 1)) := e
      rw [hStar_congr f, Fintype.card_congr f.toEquiv]
      exact (extremal_height_chain_suffix (stack_noTop bs)).mpr hDim
    | ell k =>
      let f : P ≃o (BlockStack bs ⊕ₗ L k) := e
      have : Nonempty (L k) := ⟨Sum.inl 0⟩
      rw [hStar_congr f, height_ordinalSum (stack_noTop bs), hDim, height_L,
        Fintype.card_congr f.toEquiv, Fintype.card_lex, Fintype.card_sum]
      change Fintype.card (BlockStack bs) + (k + 1) =
        Fintype.card (BlockStack bs) + Fintype.card (Fin (k + 1) ⊕ Fin 1) - 1
      simp

-- This type keeps the transported order separate from the usual order on `Fin`.
private def Relabeled (n : ℕ) := Fin n

private instance (n : ℕ) : Fintype (Relabeled n) := inferInstanceAs (Fintype (Fin n))

/-- The exact extremal hypercube-height classification for a nonempty finite poset. -/
theorem question6 (Q : Type*) [Fintype Q] [PartialOrder Q]
    [Nonempty Q] :
    hStar Q = Fintype.card Q - 1 ↔ HasExtremalHeightShape Q := by
  let coords := Relabeled (Fintype.card Q)
  let e : Q ≃ coords := Fintype.equivFin Q
  let order : PartialOrder coords := PartialOrder.lift e.symm e.symm.injective
  let f : coords ≃o Q :=
    { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  have populated : Nonempty coords := ⟨f.symm (Classical.choice ‹Nonempty Q›)⟩
  have h := question6_small extremalDimensionClassification coords
  rw [hStar_congr f, Fintype.card_congr f.toEquiv] at h
  refine h.trans ?_
  constructor
  · rintro ⟨bs, t, ⟨g⟩⟩
    exact ⟨bs, t, ⟨f.symm.trans g⟩⟩
  · rintro ⟨bs, t, ⟨g⟩⟩
    exact ⟨bs, t, ⟨f.trans g⟩⟩

end Hyperheight
