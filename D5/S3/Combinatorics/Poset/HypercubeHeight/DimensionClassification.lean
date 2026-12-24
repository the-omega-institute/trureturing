/- GID: D5/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/HypercubeHeight/DimensionClassification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extremal Boolean 2-dimension via vertical cuts and compression of maximal labels. -/

import D5.S3.Combinatorics.Poset.HypercubeHeight.DimensionBlocks
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Comparable
import Mathlib.Data.Finset.Sort

open Finset

namespace Hyperheight

/-- The type-zero form of BHLT Theorem 20 for nonempty finite posets. -/
def ExtremalDimensionClassification : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] [Nonempty P],
    dim₂ P = Fintype.card P ↔ ∃ bs : List Block, Nonempty (P ≃o BlockStack bs)

section

variable {P : Type*} [PartialOrder P]

private theorem dim₂_lt_card_of_omitted_coordinate [Fintype P] (a : P)
    (e : P ↪o Finset {i : P // i ≠ a}) : dim₂ P < Fintype.card P := by
  classical
  let instSubtype : Fintype {i : P // i ≠ a} := Fintype.ofFinite _
  have hDim := dim₂_le ⟨e.trans (Finset.mapEmbedding (Fintype.equivFin _).toEmbedding)⟩
  have hCard : Fintype.card {i : P // i ≠ a} < Fintype.card P :=
    Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      (fun surj => by
        obtain ⟨i, hi⟩ := surj a
        exact i.property hi)
  exact hDim.trans_lt hCard

/-- A point comparable with every point gives a representation using the other coordinates. -/
private theorem dimension_lt_card_of_comparable_point [Fintype P] (p : P)
    (comparable : ∀ x : P, x ≤ p ∨ p ≤ x) : dim₂ P < Fintype.card P := by
  classical
  apply dim₂_lt_card_of_omitted_coordinate p
  let label (a : P) : Finset {i : P // i ≠ p} :=
    univ.filter fun i => (i.val < p ∧ ¬ a ≤ i.val) ∨ (p < i.val ∧ i.val ≤ a)
  refine OrderEmbedding.ofMapLEIff label fun a b => ?_
  simp only [label, subset_iff, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra hab
    by_cases hpa : p < a
    · have hi := h (x := ⟨a, ne_of_gt hpa⟩) (Or.inr ⟨hpa, le_rfl⟩)
      exact hi.elim (fun h' => (not_lt_of_ge hpa.le) h'.1) (fun h' => hab h'.2)
    · have hap : a ≤ p := (comparable a).elim id fun h => by
        by_contra hn
        exact hpa (lt_of_le_not_ge h hn)
      have hbp : b < p := (comparable b).elim
        (fun h => lt_of_le_not_ge h (fun h' => hab (hap.trans h')))
        (fun h => False.elim (hab (hap.trans h)))
      have hi := h (x := ⟨b, ne_of_lt hbp⟩) (Or.inl ⟨hbp, hab⟩)
      exact hi.elim (fun h' => h'.2 le_rfl) (fun h' => (not_lt_of_ge hbp.le) h'.1)
  · intro h _ hi
    exact hi.elim
      (fun ⟨hi, hn⟩ => Or.inl ⟨hi, fun hb => hn (h.trans hb)⟩)
      (fun ⟨hi, ha⟩ => Or.inr ⟨hi, ha.trans h⟩)

/-- The Parallel Pair Property from BHLT. -/
def ParallelPairProperty (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
    (∃ z : P, y ≤ z ∧ ¬ x ≤ z ∧ ∀ t : P, t < x → t < z) ∨
    (∃ z : P, x ≤ z ∧ ¬ y ≤ z ∧ ∀ t : P, t < y → t < z)

/-- BHLT Lemma 15's parallel-pair condition, directly for maximum 2-dimension. -/
private theorem parallelPairProperty_of_extremalDimension [Fintype P]
    (extremal : dim₂ P = Fintype.card P) : ParallelPairProperty P := by
  classical
  intro x y hxy hyx
  by_contra missing
  have forcesX (b : P) (hy : y ≤ b) (hx : ¬ x ≤ b) :
      ∃ t : P, t < x ∧ ¬ t ≤ b := by
    by_contra! h
    apply missing
    exact Or.inl ⟨b, hy, hx, fun t ht => lt_of_le_not_ge (h t ht)
      (fun hbt => hyx (hy.trans (hbt.trans ht.le)))⟩
  have forcesY (b : P) (hx : x ≤ b) (hy : ¬ y ≤ b) :
      ∃ t : P, t < y ∧ ¬ t ≤ b := by
    by_contra! h
    apply missing
    exact Or.inr ⟨b, hx, hy, fun t ht => lt_of_le_not_ge (h t ht)
      (fun hbt => hxy (hx.trans (hbt.trans ht.le)))⟩
  have hlt : dim₂ P < Fintype.card P := by
    apply dim₂_lt_card_of_omitted_coordinate y
    let label (a : P) : Finset {i : P // i ≠ y} :=
      univ.filter fun i => i.val ≤ a ∨ (i.val = x ∧ y ≤ a)
    refine OrderEmbedding.ofMapLEIff label fun a b => ?_
    simp only [label, subset_iff, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_contra hab
      by_cases hay : a = y
      · subst a
        have hx := h (x := ⟨x, fun he => hxy he.le⟩) (Or.inr ⟨rfl, le_rfl⟩)
        obtain ⟨t, ht, htb⟩ := forcesY b (hx.resolve_right (fun hh => hab hh.2)) hab
        have hi := h (x := ⟨t, ne_of_lt ht⟩) (Or.inl ht.le)
        exact hi.elim htb (fun hh => hxy (hh.1 ▸ ht.le))
      · have ha := h (x := ⟨a, hay⟩) (Or.inl le_rfl)
        obtain ⟨rfl, hyb⟩ := ha.resolve_left hab
        obtain ⟨t, ht, htb⟩ := forcesX b hyb hab
        have hi := h (x := ⟨t, fun he => hyx (he ▸ ht.le)⟩) (Or.inl ht.le)
        exact hi.elim htb (fun hh => (ne_of_lt ht) hh.1)
    · intro h _ hi
      exact hi.elim (fun ha => Or.inl (ha.trans h))
        (fun ⟨hi, hy⟩ => Or.inr ⟨hi, hy.trans h⟩)
  exact (ne_of_lt hlt) extremal

/-- Strict downsets of distinct maximal elements are nested in an extremal poset. -/
theorem maximal_strictDownsets_comparable_of_extremalDimension [Fintype P]
    (extremal : dim₂ P = Fintype.card P) {x y : P} (hx : IsMax x) (hy : IsMax y) :
    (∀ t : P, t < x → t < y) ∨ (∀ t : P, t < y → t < x) := by
  by_cases h : x = y
  · subst y
    exact Or.inl fun _ ht => ht
  · have hxy : ¬ x ≤ y := fun hle => h (le_antisymm hle (hx hle))
    have hyx : ¬ y ≤ x := fun hle => h (le_antisymm (hy hle) hle)
    rcases parallelPairProperty_of_extremalDimension extremal x y hxy hyx with
      ⟨z, hyz, _, hDown⟩ | ⟨z, hxz, _, hDown⟩
    · have hz : z = y := le_antisymm (hy hyz) hyz
      exact Or.inl (hz ▸ hDown)
    · have hz : z = x := le_antisymm (hx hxz) hxz
      exact Or.inr (hz ▸ hDown)

/-- BHLT's two-down condition obtained by dropping the coordinate of the covered point. -/
private theorem twoDown_of_extremalDimension [Fintype P] (extremal : dim₂ P = Fintype.card P)
    {a b y : P} (ha : a ⋖ y) (hb : b ⋖ y) (hne : a ≠ b) :
    ∃ z : P, ¬ y ≤ z ∧ ¬ z ≤ y ∧ ∀ t : P, t < y → t < z := by
  classical
  by_contra missing
  have hlt : dim₂ P < Fintype.card P := by
    apply dim₂_lt_card_of_omitted_coordinate y
    let label (a : P) : Finset {i : P // i ≠ y} := univ.filter fun i => i.val ≤ a
    refine OrderEmbedding.ofMapLEIff label fun u v => ?_
    simp only [label, subset_iff, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      by_cases hu : u = y
      · subst u
        by_contra hn
        have below (t : P) (ht : t < y) : t ≤ v :=
          h (x := ⟨t, ne_of_lt ht⟩) ht.le
        have hnv : ¬ v ≤ y := by
          intro hv
          have hvy := lt_of_le_not_ge hv hn
          have hav := below a ha.lt
          have hbv := below b hb.lt
          have hva : v ≤ a := by
            by_contra h'
            exact ha.2 (lt_of_le_not_ge hav h') hvy
          have hvb : v ≤ b := by
            by_contra h'
            exact hb.2 (lt_of_le_not_ge hbv h') hvy
          exact hne (le_antisymm (hav.trans hvb) (hbv.trans hva))
        exact missing ⟨v, hn, hnv, fun t ht =>
          lt_of_le_not_ge (below t ht) (fun hvt => hnv (hvt.trans ht.le))⟩
      · exact h (x := ⟨u, hu⟩) le_rfl
    · exact fun h _ hi => hi.trans h
  exact (ne_of_lt hlt) extremal

/-- A nonempty antichain is dimension-extremal exactly at sizes two, three and four. -/
private theorem dimension_antichain_extremal_iff {r : ℕ} (hr : 0 < r) :
    dim₂ (Antichain r) = r ↔ r = 2 ∨ r = 3 ∨ r = 4 := by
  constructor
  · intro h
    have hLow : 2 ≤ r := by
      by_contra! hSmall
      have he : r = 1 := by omega
      subst r
      have hZero : dim₂ (Antichain 1) ≤ 0 :=
        dim₂_le (admitsDimension_antichain_iff.mpr (by decide : 1 ≤ Nat.choose 0 (0 / 2)))
      omega
    have hHigh : r ≤ 4 := by
      by_contra! hLarge
      have hlt := dimension_antichain_lt_card (show 5 ≤ r by omega)
      omega
    omega
  · rintro (rfl | rfl | rfl)
    · exact dimension_A2
    · exact dimension_A3
    · exact dimension_A4

private noncomputable def antichainOrderIso {Q : Type*} [Fintype Q] [PartialOrder Q]
    (discrete : ∀ x y : Q, x ≤ y → x = y) : Q ≃o Antichain (Fintype.card Q) := by
  let equiv : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  refine { toEquiv := equiv, map_rel_iff' := ?_ }
  intro x y
  change equiv x = equiv y ↔ x ≤ y
  exact ⟨fun h => le_of_eq (equiv.injective h), fun h => congrArg equiv (discrete x y h)⟩

private noncomputable def antichainTwoIso : L 0 ≃o Antichain 2 :=
  antichainOrderIso <| by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim (show Fin 1 from a) (show Fin 1 from b))
    · exact False.elim (Sum.not_inl_le_inr h)
    · exact False.elim (Sum.not_inr_le_inl h)
    · exact congrArg Sum.inr (Subsingleton.elim (show Fin 1 from a) b)

/-- The antichain branch of Theorem 25(S1), expressed in the existing block type. -/
private theorem block_of_extremalDimension_of_antichain [Fintype P] [Nonempty P]
    (discrete : ∀ x y : P, x ≤ y → x = y) (h : dim₂ P = Fintype.card P) :
    ∃ b : Block, Nonempty (P ≃o b.Poset) := by
  let e := antichainOrderIso discrete
  have h' : dim₂ (Antichain (Fintype.card P)) = Fintype.card P := (dim₂_congr e).symm.trans h
  have ht : ∀ {r : ℕ}, Fintype.card P = r → P ≃o Antichain r := fun eq => eq ▸ e
  rcases (dimension_antichain_extremal_iff Fintype.card_pos).mp h' with h2 | h3 | h4
  · exact ⟨.ell 0, ⟨(ht h2).trans antichainTwoIso.symm⟩⟩
  · exact ⟨.a3, ⟨ht h3⟩⟩
  · exact ⟨.a4, ⟨ht h4⟩⟩

end

/-- The existence of a nontrivial vertical cut, in the ground-set universe of the bridge. -/
def HasOrdinalCut (P : Type) [PartialOrder P] : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (_ : PartialOrder A) (_ : PartialOrder B) (_ : Nonempty A) (_ : Nonempty B),
    Nonempty (P ≃o (A ⊕ₗ B))

/-- The remaining local implication of BHLT Theorem 25(S1). -/
def ExtremalVerticalPrimeClassification : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] [Nonempty P],
    ¬ HasOrdinalCut P → dim₂ P = Fintype.card P →
      ∃ b : Block, Nonempty (P ≃o b.Poset)

private def stackAppendIso (as bs : List Block) :
    (BlockStack as ⊕ₗ BlockStack bs) ≃o BlockStack (as ++ bs) := by
  induction as with
  | nil => exact OrderIso.emptySumLex (α := BlockStack bs) (β := PEmpty)
  | cons a as ih =>
    exact (OrderIso.sumLexAssoc _ _ _).trans (OrderIso.sumLexCongr (OrderIso.refl a.Poset) ih)

/-- The local vertical-prime classification suffices for the exact global bridge. -/
private theorem extremalDimensionClassification_of_verticalPrimes
    (classify : ExtremalVerticalPrimeClassification) : ExtremalDimensionClassification := by
  classical
  suffices forward : ∀ n (Q : Type) [Fintype Q] [PartialOrder Q] [Nonempty Q],
      Fintype.card Q = n → dim₂ Q = Fintype.card Q →
        ∃ bs : List Block, Nonempty (Q ≃o BlockStack bs) from
    fun Q => ⟨forward _ Q rfl, extremalDimension_of_blockStack⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ _ hCard hDim
    by_cases hCut : HasOrdinalCut Q
    · obtain ⟨A, B, _, _, _, _, _, _, ⟨e⟩⟩ := hCut
      have hDim' : dim₂ (A ⊕ₗ B) = Fintype.card (A ⊕ₗ B) := by
        rw [← dim₂_congr e, ← Fintype.card_congr e.toEquiv, hDim]
      have noTop : ¬ ∃ a : A, IsTop a := by
        rintro ⟨a, ha⟩
        have hlt := dimension_lt_card_of_comparable_point (Sum.inlₗ a : A ⊕ₗ B) (by
          change ∀ x : A ⊕ B, toLex x ≤ Sum.inlₗ a ∨ Sum.inlₗ a ≤ toLex x
          rintro (x | x)
          · exact Or.inl (Sum.Lex.inl_le_inl_iff.mpr (ha x))
          · exact Or.inr (Sum.Lex.inl_le_inr _ _))
        exact (ne_of_lt hlt) hDim'
      obtain ⟨hA, hB⟩ := (dimension_ordinalSum_extremal_iff noTop).mp hDim'
      have hSum : Fintype.card A + Fintype.card B = n := by
        rw [← Fintype.card_sum, ← Fintype.card_lex, ← Fintype.card_congr e.toEquiv, hCard]
      have hPosA := Fintype.card_pos (α := A)
      have hPosB := Fintype.card_pos (α := B)
      obtain ⟨as, ⟨ea⟩⟩ := ih _ (by omega) A rfl hA
      obtain ⟨bs, ⟨eb⟩⟩ := ih _ (by omega) B rfl hB
      exact ⟨as ++ bs, ⟨e.trans ((OrderIso.sumLexCongr ea eb).trans (stackAppendIso as bs))⟩⟩
    · obtain ⟨b, ⟨e⟩⟩ := classify Q hCut hDim
      exact ⟨[b], ⟨e.trans (OrderIso.sumLexEmpty (α := b.Poset) (β := PEmpty)).symm⟩⟩

/-- The non-antichain branch of Theorem 25(S1) has at least one comparable pair of distinct points. -/
def ExtremalNonAntichainVerticalPrimeClassification : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] [Nonempty P],
    ¬ HasOrdinalCut P → (∃ x y : P, x < y) → dim₂ P = Fintype.card P →
      ∃ b : Block, Nonempty (P ≃o b.Poset)

private theorem extremalDimensionClassification_of_nonAntichainVerticalPrimes
    (classify : ExtremalNonAntichainVerticalPrimeClassification) :
    ExtremalDimensionClassification := by
  apply extremalDimensionClassification_of_verticalPrimes
  intro Q _ _ _ hCut hDim
  by_cases hPair : ∃ x y : Q, x < y
  · exact classify Q hCut hPair hDim
  · exact block_of_extremalDimension_of_antichain
      (fun x y h => by
        by_contra hne
        exact hPair ⟨x, y, lt_of_le_of_ne h hne⟩) hDim

variable {P : Type} [Fintype P] [PartialOrder P]

private theorem lt_dim_card_of_label (missing : P) (label : P → Finset P)
    (omits : ∀ x, missing ∉ label x)
    (represents : ∀ x y, label x ⊆ label y ↔ x ≤ y) :
    dim₂ P < Fintype.card P := by
  classical
  let : Fintype {i : P // i ≠ missing} := Fintype.ofFinite _
  let e : P ↪o Finset {i : P // i ≠ missing} :=
    OrderEmbedding.ofMapLEIff (fun x => (label x).subtype (· ≠ missing)) (fun x y => by
      rw [← represents x y]
      constructor
      · intro h i hi
        have hne : i ≠ missing := fun eq => omits x (eq ▸ hi)
        exact Finset.mem_subtype.mp (h (Finset.mem_subtype.mpr hi : ⟨i, hne⟩ ∈ _))
      · intro h i hi
        exact Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hi)))
  have hDim := dim₂_le ⟨e.trans (Finset.mapEmbedding (Fintype.equivFin _).toEmbedding)⟩
  exact hDim.trans_lt (Fintype.card_lt_of_injective_not_surjective
    Subtype.val Subtype.val_injective (fun surj => by
      obtain ⟨i, hi⟩ := surj missing
      exact i.property hi))

private noncomputable def strictDown (a : P) : Finset P := by
  classical exact univ.filter (· < a)

private noncomputable def down (a : P) : Finset P := by
  classical exact univ.filter (· ≤ a)

@[simp] private theorem mem_strictDown {a x : P} : x ∈ strictDown a ↔ x < a := by
  classical simp [strictDown]

@[simp] private theorem mem_down {a x : P} : x ∈ down a ↔ x ≤ a := by
  classical simp [down]

private theorem down_subset_iff {x y : P} : down x ⊆ down y ↔ x ≤ y :=
  ⟨fun h => mem_down.mp (h (mem_down.mpr le_rfl)),
    fun h _ hi => mem_down.mpr ((mem_down.mp hi).trans h)⟩

omit [Fintype P] in
private theorem eq_of_max_le {x y : P} (hx : IsMax x) (hxy : x ≤ y) : x = y :=
  le_antisymm hxy (hx hxy)

private theorem exists_max_above (x : P) : ∃ m : P, IsMax m ∧ x ≤ m := by
  obtain ⟨m, hx, hm⟩ := Finite.exists_le_maximal (p := fun _ : P => True) (a := x) trivial
  exact ⟨m, fun _ h => hm.2 trivial h, hx⟩

private theorem hasOrdinalCut_of_cross (lower : P → Prop)
    (h₁ : ∃ x, lower x) (h₂ : ∃ y, ¬ lower y)
    (cross : ∀ x y, lower x → ¬ lower y → x < y) : HasOrdinalCut P := by
  classical
  let A := {x : P // lower x}
  let B := {x : P // ¬ lower x}
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  have hA : Nonempty A := h₁.elim fun x hx => ⟨⟨x, hx⟩⟩
  have hB : Nonempty B := h₂.elim fun y hy => ⟨⟨y, hy⟩⟩
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, hA, hB, ⟨?_⟩⟩
  have iso : (A ⊕ₗ B) ≃o P :=
    { toEquiv := (ofLex : (A ⊕ₗ B) ≃ A ⊕ B).trans (Equiv.sumCompl lower)
      map_rel_iff' := by
        change ∀ {a b : A ⊕ B}, Equiv.sumCompl lower a ≤ Equiv.sumCompl lower b ↔
          toLex a ≤ toLex b
        rintro (x | x) (y | y)
        · exact (Sum.Lex.inl_le_inl_iff (a := x) (b := y) (β := B)).symm
        · exact ⟨fun _ => Sum.Lex.inl_le_inr _ _, fun _ => (cross x y x.2 y.2).le⟩
        · exact ⟨fun h => False.elim ((cross y x y.2 x.2).not_ge h),
            fun h => False.elim (Sum.Lex.not_inr_le_inl h)⟩
        · exact (Sum.Lex.inr_le_inr_iff (a := x) (b := y) (α := A)).symm }
  exact iso.symm

/-- A maximal element with strictly smaller downset than two others can be removed
from the coordinate ground set. -/
private theorem dimension_lt_card_of_two_larger_maximal_downsets {a b c : P}
    (ha : IsMax a) (hb : IsMax b) (hc : IsMax c) (hbc : b ≠ c)
    (hab : strictDown a ⊂ strictDown b) (hac : strictDown a ⊂ strictDown c) :
    dim₂ P < Fintype.card P := by
  classical
  have hab' : a ≠ b := fun h => (ne_of_lt hab) (congrArg strictDown h)
  have hac' : a ≠ c := fun h => (ne_of_lt hac) (congrArg strictDown h)
  let special := insert b (insert c (strictDown a))
  have memSpecial (x : P) : x ∈ special ↔ x = b ∨ x = c ∨ x < a := by
    simp [special]
  apply lt_dim_card_of_label a (fun x => if x = a then special else down x)
  · intro x
    by_cases h : x = a
    · simp [h, memSpecial, hab', hac']
    · simpa [h] using fun hx : a ≤ x => h (eq_of_max_le ha hx).symm
  intro x y
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · simp [hy]
    · simp only [ite_eq_right hy]
      refine ⟨fun h => ?_, fun h => (hy (eq_of_max_le ha h).symm).elim⟩
      have hb' := eq_of_max_le hb (mem_down.mp (h ((memSpecial b).mpr (Or.inl rfl))))
      have hc' := eq_of_max_le hc (mem_down.mp (h ((memSpecial c).mpr (Or.inr (Or.inl rfl)))))
      exact (hbc (hb'.trans hc'.symm)).elim
  · by_cases hy : y = a
    · subst y
      simp only [ite_eq_right hx]
      constructor
      · intro h
        rcases (memSpecial x).mp (h (mem_down.mpr le_rfl)) with rfl | rfl | hxa
        · obtain ⟨t, ht, ht'⟩ := Finset.exists_of_ssubset hab
          have htb := mem_strictDown.mp ht
          have htc : t ≠ c := by
            rintro rfl
            exact htb.not_ge (hc htb.le)
          exact (ht' (mem_strictDown.mpr (((memSpecial t).mp
            (h (mem_down.mpr htb.le))).resolve_left (ne_of_lt htb) |>.resolve_left htc))).elim
        · obtain ⟨t, ht, ht'⟩ := Finset.exists_of_ssubset hac
          have htc := mem_strictDown.mp ht
          have htb : t ≠ b := by
            rintro rfl
            exact htc.not_ge (hb htc.le)
          exact (ht' (mem_strictDown.mpr (((memSpecial t).mp
            (h (mem_down.mpr htc.le))).resolve_left htb |>.resolve_left (ne_of_lt htc)))).elim
        · exact hxa.le
      · intro h t ht
        exact (memSpecial t).mpr (Or.inr (Or.inr
          (lt_of_le_of_ne ((mem_down.mp ht).trans h)
            (fun eq => hx (le_antisymm h (eq ▸ mem_down.mp ht)))) ))
    · simpa only [ite_eq_right hx, ite_eq_right hy] using (down_subset_iff (x := x) (y := y))

private theorem exists_covering_branch_in_cone {c : P}
    (h : ¬ ∀ x y : P, x ≤ c → y ≤ c → x ≤ y ∨ y ≤ x) :
    ∃ y : P, y ≤ c ∧ (∀ x : P, x ≤ c → x ≤ y ∨ y ≤ x) ∧
      ∃ a b : P, a ⋖ y ∧ b ⋖ y ∧ a ≠ b := by
  classical
  suffices aux : ∀ y : P, y ≤ c → (∀ x : P, x ≤ c → x ≤ y ∨ y ≤ x) →
      (¬ ∀ x z : P, x ≤ y → z ≤ y → x ≤ z ∨ z ≤ x) →
      ∃ v : P, v ≤ c ∧ (∀ x : P, x ≤ c → x ≤ v ∨ v ≤ x) ∧
        ∃ a b : P, a ⋖ v ∧ b ⋖ v ∧ a ≠ b from aux c le_rfl (fun _ hx => Or.inl hx) h
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hy hComparable hBranch
    by_cases hTwo : ∃ a b : P, a ⋖ y ∧ b ⋖ y ∧ a ≠ b
    · exact ⟨y, hy, hComparable, hTwo⟩
    · push Not at hBranch
      obtain ⟨u, v, hu, hv, huv, hvu⟩ := hBranch
      have huy := lt_of_le_not_ge hu (fun hyu => hvu (hv.trans hyu))
      have hvy := lt_of_le_not_ge hv (fun hyv => huv (hu.trans hyv))
      obtain ⟨a, hua, hay⟩ := exists_le_covBy_of_lt huy
      have below : ∀ x : P, x < y → x ≤ a := by
        intro x hxy
        obtain ⟨b, hxb, hby⟩ := exists_le_covBy_of_lt hxy
        have eq : b = a := by
          by_contra hn
          exact hTwo ⟨b, a, hby, hay, hn⟩
        exact eq ▸ hxb
      apply ih a hay.lt (hay.lt.le.trans hy)
      · intro x hxc
        rcases hComparable x hxc with hxy | hyx
        · rcases hxy.lt_or_eq with hxy | rfl
          · exact Or.inl (below x hxy)
          · exact Or.inr hay.lt.le
        · exact Or.inr (hay.lt.le.trans hyx)
      · exact fun hTotal => (hTotal u v hua (below v hvy)).elim huv hvu

/-- Outside the principal ideal of the sole nonisolated maximal point, every point
is isolated. The principal ideal is a chain. -/
theorem chain_with_isolated_points_of_extremal_vertical_prime
    (hCut : ¬ HasOrdinalCut P) (hPair : ∃ u v : P, u < v)
    (hDim : dim₂ P = Fintype.card P) :
    ∃ c : P, (∃ u : P, u < c) ∧
      (∀ x y : P, x ≤ c → y ≤ c → x ≤ y ∨ y ≤ x) ∧
      (∀ z : P, ¬ z ≤ c → IsMax z ∧ IsMin z) ∧
      (∃ z : P, ¬ z ≤ c) := by
  classical
  obtain ⟨u, v, huv⟩ := hPair
  obtain ⟨d, hd, hvd⟩ := exists_max_above v
  have hud : u < d := huv.trans_le hvd
  have nested {a b : P} (ha : IsMax a) (hb : IsMax b) :
      strictDown a ⊆ strictDown b ∨ strictDown b ⊆ strictDown a := by
    rcases maximal_strictDownsets_comparable_of_extremalDimension hDim ha hb with h | h
    · exact Or.inl fun _ hx => mem_strictDown.mpr (h _ (mem_strictDown.mp hx))
    · exact Or.inr fun _ hx => mem_strictDown.mpr (h _ (mem_strictDown.mp hx))
  have forbidden {a b c : P} (ha : IsMax a) (hb : IsMax b) (hc : IsMax c) (hbc : b ≠ c)
      (hab : strictDown a ⊂ strictDown b) (hac : strictDown a ⊂ strictDown c) : False :=
    (ne_of_lt (dimension_lt_card_of_two_larger_maximal_downsets ha hb hc hbc hab hac)) hDim
  have sole : ∀ b : P, IsMax b → (∃ x : P, x < b) → b = d := by
    intro b hb hBelow
    by_contra hbd
    obtain ⟨w, hwb⟩ := hBelow
    have nonisolated (m : P) (hm : IsMax m) : ∃ x, x < m := by
      by_contra hNone
      have empty : strictDown m = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hNone ⟨x, mem_strictDown.mp hx⟩
      have strict (t : P) (ht : ∃ x, x < t) : strictDown m ⊂ strictDown t := by
        rw [empty]
        exact Finset.empty_ssubset.mpr (ht.elim fun x hx => ⟨x, mem_strictDown.mpr hx⟩)
      exact forbidden hm hb hd hbd (strict b ⟨w, hwb⟩) (strict d ⟨u, hud⟩)
    let maxima := univ.filter (IsMax : P → Prop)
    obtain ⟨a, ha⟩ := Finset.exists_minimalFor strictDown maxima
      ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩⟩
    have haMax : IsMax a := (mem_filter.mp ha.1).2
    have least (m : P) (hm : IsMax m) : strictDown a ⊆ strictDown m :=
      (nested haMax hm).elim id (ha.2 (mem_filter.mpr ⟨mem_univ _, hm⟩))
    obtain ⟨r, hra⟩ := nonisolated a haMax
    have larger : ∃ c, IsMax c ∧ strictDown a ⊂ strictDown c := by
      by_contra hn
      have equal (m : P) (hm : IsMax m) : strictDown m = strictDown a := by
        by_contra hne
        exact hn ⟨m, hm, lt_of_le_of_ne (least m hm) (Ne.symm hne)⟩
      apply hCut
      refine hasOrdinalCut_of_cross (fun x => ¬ IsMax x)
        ⟨r, fun hr => hra.not_ge (hr hra.le)⟩ ⟨a, not_not_intro haMax⟩ ?_
      intro x y hx hy
      have hyMax := not_not.mp hy
      obtain ⟨m, hm, hxm⟩ := exists_max_above x
      have hxm' := lt_of_le_of_ne hxm (fun eq => hx (eq ▸ hm))
      have hxMem := mem_strictDown.mpr hxm'
      rw [equal m hm, ← equal y hyMax] at hxMem
      exact mem_strictDown.mp hxMem
    obtain ⟨c, hc, hac⟩ := larger
    have equal (m : P) (hm : IsMax m) (hne : m ≠ c) : strictDown m = strictDown a := by
      by_contra hne'
      exact forbidden haMax hm hc hne (lt_of_le_of_ne (least m hm) (Ne.symm hne')) hac
    have outside (x : P) (hx : ¬ x ≤ c) : IsMax x ∧ strictDown x = strictDown a := by
      obtain ⟨m, hm, hxm⟩ := exists_max_above x
      have hmc : m ≠ c := fun e => hx (e ▸ hxm)
      have hEq := equal m hm hmc
      have hEq' : x = m := by
        by_contra hn
        have hMem := mem_strictDown.mpr (lt_of_le_of_ne hxm hn)
        rw [hEq] at hMem
        exact hx (mem_strictDown.mp (hac.1 hMem)).le
      exact hEq' ▸ ⟨hm, hEq⟩
    by_cases hChain : ∀ x y : P, x ≤ c → y ≤ c → x ≤ y ∨ y ≤ x
    · apply (ne_of_lt (dimension_lt_card_of_comparable_point r ?_)) hDim
      have hrc := (mem_strictDown.mp (hac.1 (mem_strictDown.mpr hra))).le
      intro x
      by_cases hxc : x ≤ c
      · exact hChain x r hxc hrc
      · have hrMem := mem_strictDown.mpr hra
        rw [← (outside x hxc).2] at hrMem
        exact Or.inr (mem_strictDown.mp hrMem).le
    · obtain ⟨y, hyc, hComparable, i, j, hi, hj, hij⟩ :=
        exists_covering_branch_in_cone hChain
      obtain ⟨z, hyz, hzy, hBelow⟩ := twoDown_of_extremalDimension hDim hi hj hij
      have hzc : ¬ z ≤ c := fun hz => (hComparable z hz).elim hzy hyz
      have hEq := (outside z hzc).2
      have hLower : ∀ x, x < y → x ∈ strictDown a := fun x hx =>
        hEq ▸ mem_strictDown.mpr (hBelow x hx)
      apply hCut
      refine hasOrdinalCut_of_cross (fun x => x < y) ⟨i, hi.lt⟩ ⟨y, lt_irrefl y⟩ ?_
      intro x t hx ht
      by_cases htc : t ≤ c
      · have hyt : y ≤ t := (hComparable t htc).elim
          (fun h => le_of_eq (h.lt_or_eq.resolve_left ht).symm) id
        exact hx.trans_le hyt
      · have hMem := hLower x hx
        rw [← (outside t htc).2] at hMem
        exact mem_strictDown.mp hMem
  have hOutside (x : P) (hx : ¬ x ≤ d) : IsMax x ∧ IsMin x := by
    obtain ⟨m, hm, hxm⟩ := exists_max_above x
    have he : x = m := by
      by_contra hn
      have hmd := sole m hm ⟨x, lt_of_le_of_ne hxm hn⟩
      exact hx (hmd ▸ hxm)
    subst m
    refine ⟨hm, fun y hy => ?_⟩
    by_contra hny
    have hxd := sole x hm ⟨y, lt_of_le_not_ge hy hny⟩
    exact hx (le_of_eq hxd)
  refine ⟨d, ⟨u, hud⟩, ?_, hOutside, ?_⟩
  · by_contra hChain
    obtain ⟨y, hy, hComparable, i, j, hi, hj, hij⟩ := exists_covering_branch_in_cone hChain
    obtain ⟨z, hyz, hzy, hBelow⟩ := twoDown_of_extremalDimension hDim hi hj hij
    have hzd : ¬ z ≤ d := fun hz => (hComparable z hz).elim hzy hyz
    have hiz := hBelow i hi.lt
    exact hiz.not_ge ((hOutside z hzd).2 hiz.le)
  · by_contra! hTop
    exact (ne_of_lt (dimension_lt_card_of_comparable_point d
      (fun x => Or.inl (hTop x)))) hDim

/-- Replace the labels of selected isolated points by equal-sized distinct codes.
An outside coordinate in such a code has a predecessor whose coordinate the code omits. -/
private theorem compress_isolated [DecidableEq P] (selected : Finset P) (missing : P)
    (code : P → Finset P) (missingSelected : missing ∈ selected)
    (isolated : ∀ i ∈ selected, IsMax i ∧ IsMin i)
    (omits : ∀ i ∈ selected, missing ∉ code i)
    (anchor : ∀ i ∈ selected, ∃ j ∈ selected, j ∈ code i)
    (belowOutside : ∀ i ∈ selected, ∀ t ∈ code i, t ∉ selected →
      ∃ r : P, r < t ∧ r ∉ code i)
    (sameSize : ∀ i ∈ selected, (code i).card = 2)
    (injective : ∀ i ∈ selected, ∀ j ∈ selected, code i = code j → i = j) :
    dim₂ P < Fintype.card P := by
  apply lt_dim_card_of_label missing (fun x => if x ∈ selected then code x else down x)
  · intro x
    by_cases hx : x ∈ selected
    · simpa [hx] using omits x hx
    · simpa [hx] using fun h : missing ≤ x =>
        hx (eq_of_max_le (isolated missing missingSelected).1 h ▸ missingSelected)
  intro x y
  by_cases hx : x ∈ selected
  · by_cases hy : y ∈ selected
    · simp only [ite_eq_left hx, ite_eq_left hy]
      refine ⟨fun h => le_of_eq (injective x hx y hy
        (Finset.eq_of_subset_of_card_le h (by rw [sameSize x hx, sameSize y hy]))), ?_⟩
      intro h
      rw [eq_of_max_le (isolated x hx).1 h]
    · simp only [ite_eq_left hx, ite_eq_right hy]
      refine ⟨fun h => ?_, fun h =>
        (hy (eq_of_max_le (isolated x hx).1 h ▸ hx)).elim⟩
      obtain ⟨j, hj, hjCode⟩ := anchor x hx
      have eq := eq_of_max_le (isolated j hj).1 (mem_down.mp (h hjCode))
      exact (hy (eq ▸ hj)).elim
  · by_cases hy : y ∈ selected
    · simp only [ite_eq_right hx, ite_eq_left hy]
      refine ⟨fun h => ?_, fun h => (hx (le_antisymm h ((isolated y hy).2 h) ▸ hy)).elim⟩
      obtain ⟨r, hrx, hr⟩ := belowOutside y hy x (h (mem_down.mpr le_rfl)) hx
      exact (hr (h (mem_down.mpr hrx.le))).elim
    · simpa only [ite_eq_right hx, ite_eq_right hy] using (down_subset_iff (x := x) (y := y))

private theorem dimension_lt_card_of_three_isolated {a b c t p : P}
    (ha : IsMax a ∧ IsMin a) (hb : IsMax b ∧ IsMin b) (hc : IsMax c ∧ IsMin c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hpt : p < t) :
    dim₂ P < Fintype.card P := by
  classical
  have notMin {i : P} (hi : IsMin i) : t ≠ i :=
    fun eq => hpt.not_ge (eq ▸ hi (show p ≤ i from eq ▸ hpt.le))
  have notMax {i : P} (hi : IsMax i) : p ≠ i :=
    fun eq => hpt.not_ge (eq ▸ hi (show i ≤ t from eq ▸ hpt.le))
  have hta := notMin ha.2
  have htb := notMin hb.2
  have htc := notMin hc.2
  have hpb := notMax hb.1
  have hpc := notMax hc.1
  have hpt' := ne_of_lt hpt
  let code : P → Finset P := fun i =>
    if i = a then {b, c} else if i = b then {b, t} else {c, t}
  have ca : code a = {b, c} := by simp [code]
  have cb : code b = {b, t} := by simp [code, hab.symm]
  have cc : code c = {c, t} := by simp [code, hac.symm, hbc.symm]
  refine compress_isolated {a, b, c} a code (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi | hi <;> subst i <;> assumption
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi | hi <;> subst i <;> simp [ca, cb, cc, hab, hac, hta.symm]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi | hi <;> subst i
    · exact ⟨b, by simp, by simp [ca]⟩
    · exact ⟨b, by simp, by simp [cb]⟩
    · exact ⟨c, by simp, by simp [cc]⟩
  · intro i hi x hx hxOutside
    simp only [mem_insert, mem_singleton, not_or] at hi hxOutside
    rcases hi with hi | hi | hi <;> subst i
    · simp [ca, hxOutside] at hx
    · have eq : x = t := by simpa [cb, hxOutside] using hx
      exact ⟨p, eq ▸ hpt, by simp [cb, hpb, hpt']⟩
    · have eq : x = t := by simpa [cc, hxOutside] using hx
      exact ⟨p, eq ▸ hpt, by simp [cc, hpc, hpt']⟩
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi | hi <;> subst i <;> simp [ca, cb, cc, hbc, htb.symm, htc.symm]
  · intro i hi j hj he
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with hi | hi | hi <;> subst i <;> rcases hj with hj | hj | hj <;> subst j <;> try rfl
    all_goals
      simp only [ca, cb, cc, Finset.ext_iff, mem_insert, mem_singleton] at he
      exfalso
      first
      | simpa [htb, htc] using he t
      | simpa [hbc, htb.symm] using he b

private theorem dimension_lt_card_of_two_isolated_and_three_chain {a b p t u : P}
    (ha : IsMax a ∧ IsMin a) (hb : IsMax b ∧ IsMin b) (hab : a ≠ b)
    (hpt : p < t) (htu : t < u) :
    dim₂ P < Fintype.card P := by
  classical
  have hpu := hpt.trans htu
  have notMin {i v : P} (hi : IsMin i) (hv : p < v) : v ≠ i :=
    fun eq => hv.not_ge (eq ▸ hi (show p ≤ i from eq ▸ hv.le))
  have hta := notMin ha.2 hpt
  have htb := notMin hb.2 hpt
  have hua := notMin ha.2 hpu
  have hub := notMin hb.2 hpu
  have hpb : p ≠ b := fun eq => hpt.not_ge (eq ▸ hb.1 (show b ≤ t from eq ▸ hpt.le))
  have htu' := ne_of_lt htu
  let code : P → Finset P := fun i => if i = a then {b, t} else {b, u}
  have ca : code a = {b, t} := by simp [code]
  have cb : code b = {b, u} := by simp [code, hab.symm]
  refine compress_isolated {a, b} a code (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> subst i <;> assumption
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> subst i <;> simp [ca, cb, hab, hta.symm, hua.symm]
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> subst i
    · exact ⟨b, by simp, by simp [ca]⟩
    · exact ⟨b, by simp, by simp [cb]⟩
  · intro i hi x hx hxOutside
    simp only [mem_insert, mem_singleton, not_or] at hi hxOutside
    rcases hi with hi | hi <;> subst i
    · have eq : x = t := by simpa [ca, hxOutside] using hx
      exact ⟨p, eq ▸ hpt, by simp [ca, hpb, ne_of_lt hpt]⟩
    · have eq : x = u := by simpa [cb, hxOutside] using hx
      exact ⟨p, eq ▸ hpu, by simp [cb, hpb, ne_of_lt hpu]⟩
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with hi | hi <;> subst i <;> simp [ca, cb, htb.symm, hub.symm]
  · intro i hi j hj he
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with hi | hi <;> subst i <;> rcases hj with hj | hj <;> subst j <;> try rfl
    all_goals
      simp only [ca, cb, Finset.ext_iff, mem_insert, mem_singleton] at he
      have h := he t
      simp [htb, htu'] at h

/-- Exact non-antichain vertical-prime branch of BHLT Theorem 25(S1). -/
private theorem extremalNonAntichainVerticalPrimeClassification :
    ExtremalNonAntichainVerticalPrimeClassification := by
  classical
  intro Q _ _ _ hCut hPair hDim
  obtain ⟨c, ⟨p, hpc⟩, hChain, hOutside, ⟨z, hz⟩⟩ :=
    chain_with_isolated_points_of_extremal_vertical_prime hCut hPair hDim
  let A := {x : Q // x ≤ c}
  let B := {x : Q // ¬ x ≤ c}
  let : Fintype A := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  let : LinearOrder A := Relation.linearOrderOfSymmGen (fun x y : A => hChain x y x.2 y.2)
  have split : (A ⊕ B) ≃o Q :=
    { toEquiv := Equiv.sumCompl (· ≤ c)
      map_rel_iff' := by
        rintro (x | x) (y | y)
        · exact (Sum.inl_le_inl_iff (a := x) (b := y) (β := B)).symm
        · exact ⟨fun h => False.elim (y.2 (le_of_eq (le_antisymm h
              ((hOutside y y.2).2 h)).symm |>.trans x.2)),
            fun h => False.elim (Sum.not_inl_le_inr h)⟩
        · exact ⟨fun h => False.elim (x.2 (h.trans y.2)),
            fun h => False.elim (Sum.not_inr_le_inl h)⟩
        · exact (Sum.inr_le_inr_iff (a := x) (b := y) (α := A)).symm }
  have isolate (r : ℕ) (h : Fintype.card B = r) : Nonempty (B ≃o Antichain r) := by
    let e : B ≃ Antichain r := (Fintype.equivFin B).trans (finCongr h)
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro x y
    change e x = e y ↔ x.val ≤ y.val
    exact ⟨fun eq => le_of_eq (congrArg Subtype.val (e.injective eq)),
      fun hxy => congrArg e (Subtype.ext (eq_of_max_le (hOutside x x.2).1 hxy))⟩
  have bPos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨z, hz⟩⟩
  have bBound : Fintype.card B ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, d, hab, had, hbd⟩ := Fintype.two_lt_card_iff.mp h
    exact (ne_of_lt (dimension_lt_card_of_three_isolated
      (hOutside a a.2) (hOutside b b.2) (hOutside d d.2)
      (fun eq => hab (Subtype.ext eq)) (fun eq => had (Subtype.ext eq))
      (fun eq => hbd (Subtype.ext eq)) hpc)) hDim
  have aBound : 1 < Fintype.card A := Fintype.one_lt_card_iff.mpr
    ⟨⟨p, hpc.le⟩, ⟨c, le_rfl⟩, fun eq => hpc.ne (congrArg Subtype.val eq)⟩
  by_cases bOne : Fintype.card B = 1
  · obtain ⟨eB⟩ := isolate 1 bOne
    let k := Fintype.card A - 1
    have eA := Fintype.orderIsoFinOfCardEq A (show Fintype.card A = k + 1 by dsimp [k]; omega)
    exact ⟨.ell k, ⟨split.symm.trans (OrderIso.sumCongr eA.symm eB)⟩⟩
  · have bTwo : Fintype.card B = 2 := by omega
    obtain ⟨eB⟩ := isolate 2 bTwo
    have aTwo : Fintype.card A = 2 := by
      by_contra hne
      have hThree : 2 < Fintype.card A := by omega
      let e := Fintype.orderIsoFinOfCardEq A rfl
      let i : Fin (Fintype.card A) := ⟨0, by omega⟩
      let j : Fin (Fintype.card A) := ⟨1, by omega⟩
      let k : Fin (Fintype.card A) := ⟨2, hThree⟩
      have hij : i < j := by change (0 : ℕ) < 1; decide
      have hjk : j < k := by change (1 : ℕ) < 2; decide
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card B by omega)
      have h₁ : (e i).val < (e j).val := e.strictMono hij
      have h₂ : (e j).val < (e k).val := e.strictMono hjk
      exact (ne_of_lt (dimension_lt_card_of_two_isolated_and_three_chain
        (hOutside a a.2) (hOutside b b.2) (fun eq => hab (Subtype.ext eq)) h₁ h₂)) hDim
    let eA := Fintype.orderIsoFinOfCardEq A aTwo
    exact ⟨.z, ⟨split.symm.trans (OrderIso.sumCongr eA.symm eB)⟩⟩

/-- The exact global extremal 2-dimension theorem for nonempty finite posets. -/
theorem extremalDimensionClassification : ExtremalDimensionClassification :=
  extremalDimensionClassification_of_nonAntichainVerticalPrimes
    extremalNonAntichainVerticalPrimeClassification

end Hyperheight
