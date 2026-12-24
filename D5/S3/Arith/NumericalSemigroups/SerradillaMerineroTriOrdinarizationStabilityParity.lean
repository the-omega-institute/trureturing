/- GID: D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStabilityParity
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStabilityParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parity of small members of a numerical semigroup from a prefix count bound. -/
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Minimal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Preimage
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Fintype.Powerset

/-!
# Parity from small residue sumsets

Fold the small nongaps modulo their largest element. The subgroup and fiber
bounds below force the folded set into the even residue classes.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability.Internal

open Finset
open scoped Pointwise BigOperators

/-- Nongaps up to and including the endpoint. -/
noncomputable def nongapsUpTo (S : AddSubmonoid ℕ) (L : ℕ) : Finset ℕ := by
  classical
  exact (range (L + 1)).filter fun a => a ∈ S

theorem mem_nongapsUpTo {S : AddSubmonoid ℕ} {a L : ℕ} :
    a ∈ nongapsUpTo S L ↔ a ≤ L ∧ a ∈ S := by
  classical
  simp [nongapsUpTo]

/-- The finite residue statement needed to discharge the parity hypothesis.
The premise uses the truncated semigroup itself, folded modulo one of its nongaps. -/
private def FoldedParity : Prop :=
  ∀ (S : AddSubmonoid ℕ) (a : ℕ), 0 < a → a ∈ S →
    let B := nongapsUpTo S (a - 1)
    let C := (B + B).image (· % a)
    a < 3 * B.card → C.card + 2 ≤ 2 * B.card → C.card < a →
      2 ∣ a ∧ ∀ n ∈ B, 2 ∣ n

/-- A proper sumset admits a subgroup with at most the same expansion. -/
private theorem exists_addSubgroup_expansion_le {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (B : Finset G) (hZero : 0 ∈ B) (hProper : B + B ≠ univ) :
    ∃ (H : AddSubgroup G) (X : Finset G), (∀ x, x ∈ X ↔ x ∈ H) ∧
      X + B ≠ univ ∧ (X + B).card + B.card ≤ (B + B).card + X.card := by
  classical
  let valid (W : Finset G) := W.Nonempty ∧ W + B ≠ univ
  let expansion (W : Finset G) := (W + B).card - W.card
  have hB : valid B := ⟨⟨0, hZero⟩, hProper⟩
  have hNonnegative (W : Finset G) : W.card ≤ (W + B).card :=
    card_le_card (subset_add_left W hZero)
  obtain ⟨M, hM⟩ := exists_minimalFor_of_wellFoundedLT valid expansion ⟨B, hB⟩
  let k := expansion M
  have hMin {W : Finset G} (hW : valid W) : k ≤ expansion W := by
    by_contra! h
    exact h.not_ge (hM.2 hW h.le)
  let optimal (W : Finset G) := valid W ∧ expansion W = k
  obtain ⟨X₀, hX₀⟩ := exists_minimalFor_of_wellFoundedLT optimal card ⟨M, hM.1, rfl⟩
  have hSmall {W : Finset G} (hW : optimal W) : X₀.card ≤ W.card := by
    by_contra! h
    exact h.not_ge (hX₀.2 hW h.le)
  let translate (a : G) (W : Finset G) := W.image (a + ·)
  have hCard (a : G) (W : Finset G) : (translate a W).card = W.card :=
    card_image_of_injective _ fun _ _ h => add_left_cancel h
  have hTranslate (a : G) (W : Finset G) : translate a W + B = translate a (W + B) := by
    ext z
    simp only [translate, mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, b, hb, rfl⟩
      exact ⟨w + b, ⟨w, hw, b, hb, rfl⟩, (add_assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨w, hw, b, hb, rfl⟩, rfl⟩
      exact ⟨a + w, ⟨w, hw, rfl⟩, b, hb, add_assoc _ _ _⟩
  have hOptTranslate (a : G) {W : Finset G} (hW : optimal W) :
      optimal (translate a W) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨w, hw⟩ := hW.1.1
      exact ⟨_, mem_image_of_mem _ hw⟩
    · rw [hTranslate]
      intro h
      have hFull : (translate a (W + B)).card = Fintype.card G := by simp [h]
      rw [hCard] at hFull
      exact hW.1.2 (eq_of_subset_of_card_le (subset_univ _) (by simpa using hFull.ge))
    · change (translate a W + B).card - (translate a W).card = k
      rw [hTranslate, hCard, hCard]
      exact hW.2
  obtain ⟨x₀, hx₀⟩ := hX₀.1.1.1
  let X := translate (-x₀) X₀
  have hX : optimal X := hOptTranslate _ hX₀.1
  have hx0 : 0 ∈ X := mem_image.mpr ⟨x₀, hx₀, neg_add_cancel _⟩
  have hXSmall {W : Finset G} (hw : optimal W) : X.card ≤ W.card :=
    (hCard _ _).trans_le (hSmall hw)
  have hExpandX : (X + B).card = X.card + k := by
    have hx := hX.2
    change (X + B).card - X.card = k at hx
    have hn := hNonnegative X
    omega
  let E : Finset G := -((X + B)ᶜ)
  have heCard : E.card = Fintype.card G - (X + B).card := by simp [E, card_compl]
  have hDual : E + B ⊆ -(Xᶜ) := by
    intro z hz
    obtain ⟨e, he, b, hb, rfl⟩ := mem_add.mp hz
    rw [mem_neg', mem_compl] at he
    rw [mem_neg', mem_compl]
    intro h
    apply he
    refine mem_add.mpr ⟨-(e + b), h, b, hb, ?_⟩
    rw [neg_add, add_assoc, neg_add_cancel, add_zero]
  have hDualCard : (E + B).card ≤ Fintype.card G - X.card := by
    simpa only [card_neg, card_compl] using card_le_card hDual
  have hE : valid E := by
    constructor
    · apply card_pos.mp
      rw [heCard]
      exact Nat.sub_pos_of_lt (card_lt_card (ssubset_of_subset_of_ne (subset_univ _) hX.1.2))
    · intro he
      rw [he, card_univ] at hDualCard
      have hn : 0 < X.card := card_pos.mpr hX.1.1
      have hGroupPos := hn.trans_le (card_le_univ (s := X))
      exact (Nat.sub_lt hGroupPos hn).not_ge hDualCard
  have hEMin := hMin hE
  have hEOpt : optimal E := by
    refine ⟨hE, le_antisymm ?_ hEMin⟩
    change (E + B).card - E.card ≤ k
    have hn := card_le_univ (s := X + B)
    omega
  have hSize : 2 * X.card + k ≤ Fintype.card G := by
    have hs : X.card ≤ E.card := hXSmall hEOpt
    rw [heCard, hExpandX] at hs
    have hn := card_le_univ (s := X + B)
    omega
  have hStable {a : G} (ha : a ∈ X) : translate a X = X := by
    let Y := translate a X
    have hY := hOptTranslate a hX
    have hyCard : Y.card = X.card := hCard _ _
    have hExpandY : (Y + B).card = (X + B).card := by rw [hTranslate, hCard]
    let I := X ∩ Y
    let U := X ∪ Y
    have hI₁ : I ⊆ X := inter_subset_left
    have hI₂ : I ⊆ Y := inter_subset_right
    have hICard : (I + B).card ≤ ((X + B) ∩ (Y + B)).card :=
      card_le_card (subset_inter (add_subset_add_right hI₁) (add_subset_add_right hI₂))
    have hI : valid I := ⟨⟨a, mem_inter.mpr ⟨ha, mem_image.mpr ⟨0, hx0, add_zero _⟩⟩⟩,
      fun he => hX.1.2 (Subset.antisymm (subset_univ _) (he ▸ add_subset_add_right hI₁))⟩
    have hIMin : I.card + k ≤ (I + B).card := by
      have h := hMin hI
      change k ≤ (I + B).card - I.card at h
      have hn := hNonnegative I
      omega
    have hSum := card_union_add_card_inter (X + B) (Y + B)
    have hUnion : U + B = (X + B) ∪ (Y + B) := union_add
    have hU : valid U := by
      refine ⟨hX.1.1.mono subset_union_left, ?_⟩
      intro hFull
      rw [hUnion] at hFull
      rw [hFull, card_univ] at hSum
      have hPos := card_pos.mpr hI.1
      omega
    have hUMin : U.card + k ≤ (U + B).card := by
      have h := hMin hU
      change k ≤ (U + B).card - U.card at h
      have hn := hNonnegative U
      omega
    have hXY : U.card + I.card = X.card + Y.card := card_union_add_card_inter _ _
    have hIOpt : optimal I := by
      refine ⟨hI, ?_⟩
      change (I + B).card - I.card = k
      rw [← hUnion] at hSum
      omega
    have hIX := eq_of_subset_of_card_le hI₁ (hXSmall hIOpt)
    have hIY := eq_of_subset_of_card_le hI₂ (hyCard.le.trans (hXSmall hIOpt))
    exact hIY.symm.trans hIX
  let H : AddSubgroup G :=
    { carrier := (X : Set G)
      zero_mem' := hx0
      add_mem' := fun {a b} ha hb => by
        show a + b ∈ X
        rw [← hStable ha]
        exact mem_image_of_mem _ hb
      neg_mem' := fun {a} ha => by
        have hz : 0 ∈ translate a X := (hStable ha).symm ▸ hx0
        obtain ⟨b, hb, hab⟩ := mem_image.mp hz
        have he : b = -a := eq_neg_of_add_eq_zero_right hab
        exact he ▸ hb }
  refine ⟨H, X, fun _ => Iff.rfl, hX.1.2, ?_⟩
  have hm := hMin hB
  change k ≤ (B + B).card - B.card at hm
  have hn := hNonnegative B
  omega

/-- With a total deficit at most `d - 2`, truncated closure for pairs of small
combined deficit gives closure, with only the two-class exception. -/
private theorem occupied_classes_closed_or_pair {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) (δ : G → ℕ) (d : ℕ) (hZero : 0 ∈ T)
    (hDef : (∑ i ∈ T, δ i) + 2 ≤ d)
    (hPair : ∀ i ∈ T, ∀ j ∈ T, δ i + δ j + 2 ≤ d → i + j ∈ T) :
    (∀ i ∈ T, ∀ j ∈ T, i + j ∈ T) ∨
      ∃ b ∈ T, b ≠ 0 ∧ T = {0, b} ∧ b + b ∉ T := by
  have hDistinct {i j : G} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
      δ i + δ j + 2 ≤ d := by
    have hsub : ({i, j} : Finset G) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      exact hx.elim (· ▸ hi) (· ▸ hj)
    have hsum := sum_le_sum_of_subset_of_nonneg hsub
      (f := δ) (fun _ _ _ => Nat.zero_le _)
    simpa [hne] using (Nat.add_le_add_right hsum 2).trans hDef
  have hTranslate {c : G} (hc : c ∈ T) (hcc : δ c + δ c + 2 ≤ d) :
      T.image (fun i => i + c) = T := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      apply hPair i hi c hc
      by_cases h : i = c
      · simpa [h] using hcc
      · exact hDistinct hi hc h
    · rw [card_image_of_injective _ (add_left_injective c)]
  by_cases hBad : ∃ b ∈ T, ¬ δ b + δ b + 2 ≤ d
  · obtain ⟨b, hb, hbb⟩ := hBad
    have hGood {c : G} (hc : c ∈ T) (hcb : c ≠ b) : δ c + δ c + 2 ≤ d := by
      have := hDistinct hc hb hcb
      omega
    by_cases hOther : ∃ c ∈ T, c ≠ b ∧ c ≠ 0
    · obtain ⟨c, hc, hcb, hc0⟩ := hOther
      have hbc : b + c ∈ T :=
        hPair b hb c hc (hDistinct hb hc hcb.symm)
      have hbcb : b + c ≠ b := by
        intro h
        apply hc0
        exact add_left_cancel (h.trans (add_zero b).symm)
      have heq (x : G) : x + b ∈ T ↔ x ∈ T := by
        have hiff {y t : G} (ht : T.image (fun i => i + t) = T) :
            y + t ∈ T ↔ y ∈ T := by
          constructor
          · intro hy
            rw [← ht] at hy
            obtain ⟨w, hw, he⟩ := mem_image.mp hy
            exact (add_right_cancel he : w = y) ▸ hw
          · intro hy
            rw [← ht]
            exact mem_image_of_mem _ hy
        rw [← hiff (hTranslate hc (hGood hc hcb)), add_assoc,
          hiff (hTranslate hbc (hGood hbc hbcb))]
      left
      intro i hi j hj
      by_cases h : j = b
      · exact h ▸ ((heq i).mpr hi)
      · apply hPair i hi j hj
        by_cases hij : i = j
        · simpa [hij] using hGood hj h
        · exact hDistinct hi hj hij
    · push Not at hOther
      have hmem {x : G} (hx : x ∈ T) : x = b ∨ x = 0 := by
        by_cases h : x = b
        · exact Or.inl h
        · exact Or.inr (hOther x hx h)
      by_cases hbbT : b + b ∈ T
      · left
        intro i hi j hj
        rcases hmem hi with rfl | rfl <;> rcases hmem hj with rfl | rfl <;>
          first | simpa using hbbT | simpa using hb | simpa using hZero
      · right
        have hb0 : b ≠ 0 := by
          intro h
          exact hbbT (by simpa [h] using hZero)
        refine ⟨b, hb, hb0, ?_, hbbT⟩
        ext x
        simp only [mem_insert, mem_singleton]
        exact ⟨fun hx => (hmem hx).symm, fun hx => hx.elim (· ▸ hZero) (· ▸ hb)⟩
  · push Not at hBad
    left
    intro i hi j hj
    by_cases h : i = j
    · subst i
      exact hPair j hi j hj (hBad j hj)
    · exact hPair i hi j hj (hDistinct hi hj h)

/-- The fiber's least representative has at most as many preceding positions as
the fiber has missing positions. -/
private theorem exists_small_representative {B : Finset ℕ} {q d : ℕ} [NeZero q]
    (hB : ∀ n ∈ B, n < q * d) (i : ZMod q)
    (hi : (B.filter fun (n : ℕ) => (n : ZMod q) = i).Nonempty) :
    ∃ n ∈ B, (n : ZMod q) = i ∧
      n ≤ i.val + q * (d - (B.filter fun (n : ℕ) => (n : ZMod q) = i).card) := by
  classical
  let F := B.filter fun (n : ℕ) => (n : ZMod q) = i
  let n := F.min' hi
  have hn : n ∈ F := min'_mem F hi
  have hrep (x : ℕ) (hx : x ∈ F) : i.val + q * (x / q) = x := by
    have hm : x % q = i.val := by
      rw [← ZMod.val_natCast, (mem_filter.mp hx).2]
    rw [← hm, Nat.mod_add_div]
  let k := n / q
  have hk : i.val + q * k = n := hrep n hn
  have hcard : F.card ≤ d - k := by
    rw [← Nat.card_Ico]
    apply card_le_card_of_injOn (fun x => x / q)
    · intro x hx
      have hkl : k ≤ x / q := by
        refine Nat.le_of_mul_le_mul_left ?_ (NeZero.pos q)
        have hnx : n ≤ x := min'_le F x hx
        rw [← hk, ← hrep x hx] at hnx
        exact Nat.le_of_add_le_add_left hnx
      apply mem_Ico.mpr
      exact ⟨hkl, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
        (by simpa [Nat.mul_comm] using hB x (mem_filter.mp hx).1)⟩
    · intro x hx y hy hxy
      change x / q = y / q at hxy
      rw [← hrep x hx, ← hrep y hy, hxy]
  refine ⟨n, (mem_filter.mp hn).1, (mem_filter.mp hn).2, ?_⟩
  change n ≤ i.val + q * (d - F.card)
  rw [← hk]
  have hkd : k < d := (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
    (by simpa [Nat.mul_comm] using hB n (mem_filter.mp hn).1)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left q (by omega)) _

/-- The deficit bound guarantees truncated closure for a pair of occupied
residue classes, as long as their combined deficit is at most `d - 2`. -/
private theorem occupied_add_of_deficit (S : AddSubmonoid ℕ) {q d : ℕ} [NeZero q]
    (ha : 0 < q * d) (i j : ZMod q) :
    let B := nongapsUpTo S (q * d - 1)
    let F := fun c : ZMod q => B.filter fun (n : ℕ) => (n : ZMod q) = c
    (F i).Nonempty → (F j).Nonempty →
    (d - (F i).card) + (d - (F j).card) + 2 ≤ d →
    (F (i + j)).Nonempty := by
  classical
  dsimp only
  intro hi hj hδ
  let B := nongapsUpTo S (q * d - 1)
  have hB (n : ℕ) (hn : n ∈ B) : n < q * d :=
    (mem_nongapsUpTo.mp hn).1.trans_lt (by omega)
  obtain ⟨x, hx, hxi, hxle⟩ := exists_small_representative hB i hi
  obtain ⟨y, hy, hyj, hyle⟩ := exists_small_representative hB j hj
  refine ⟨x + y, mem_filter.mpr ⟨mem_nongapsUpTo.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · have hmul := Nat.mul_le_mul_left q hδ
    rw [Nat.mul_add, Nat.mul_add] at hmul
    have hvi := ZMod.val_lt i
    have hvj := ZMod.val_lt j
    rw [Nat.mul_two] at hmul
    dsimp only [B] at hxle hyle hmul
    omega
  · exact S.add_mem (mem_nongapsUpTo.mp hx).2 (mem_nongapsUpTo.mp hy).2
  · rw [Nat.cast_add, hxi, hyj]

section Fibers

variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
  [Fintype G] [DecidableEq G] [DecidableEq Q]

private def fullFiber (f : G →+ Q) (c : Q) : Finset G :=
  univ.filter fun x => f x = c

omit [DecidableEq G] in
@[simp] private theorem mem_fullFiber (f : G →+ Q) (c : Q) (x : G) :
    x ∈ fullFiber f c ↔ f x = c := by simp [fullFiber]

private theorem card_fullFiber_eq (f : G →+ Q) (hf : Function.Surjective f) (c : Q) :
    (fullFiber f c).card = Nat.card f.ker := by
  obtain ⟨z, hz⟩ := hf c
  have heq : (fullFiber f 0).image (fun x => x + z) = fullFiber f c := by
    ext x
    simp only [mem_image, mem_fullFiber]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [hy, hz]
    · intro hx
      exact ⟨x - z, by simp [hx, hz], sub_add_cancel _ _⟩
  rw [← heq, card_image_of_injective _ (add_left_injective z), Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun x => by simp)).symm

private theorem expansion_eq_biUnion (f : G →+ Q) (B X : Finset G)
    (hX : ∀ x, x ∈ X ↔ f x = 0) :
    X + B = (B.image f).biUnion (fullFiber f) := by
  ext x
  simp only [mem_add, mem_biUnion, mem_image, mem_fullFiber]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨f v, ⟨v, hv, rfl⟩, by simp [(hX u).mp hu]⟩
  · rintro ⟨c, ⟨v, hv, rfl⟩, hx⟩
    exact ⟨x - v, (hX _).mpr (by simp [hx]), v, hv, sub_add_cancel _ _⟩

private theorem fullFiber_subset_add_of_card (f : G →+ Q) (hf : Function.Surjective f)
    (B : Finset G) (i j : Q)
    (hCard : Nat.card f.ker <
      (B.filter fun x => f x = i).card + (B.filter fun x => f x = j).card) :
    fullFiber f (i + j) ⊆ B + B := by
  intro x hx
  let U := B.filter fun y => f y = i
  let V := (B.filter fun y => f y = j).image (fun y => x - y)
  have hU : U ⊆ fullFiber f i := fun y hy => (mem_fullFiber _ _ _).mpr (mem_filter.mp hy).2
  have hV : V ⊆ fullFiber f i := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    rw [mem_fullFiber, map_sub, (mem_fullFiber _ _ _).mp hx, (mem_filter.mp hz).2,
      add_sub_cancel_right]
  have hVcard : V.card = (B.filter fun y => f y = j).card :=
    card_image_of_injective _ (sub_right_injective : Function.Injective (fun y => x - y))
  by_contra h
  have hdis : Disjoint U V := by
    refine disjoint_left.mpr fun y hy hyV => h ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hyV
    exact mem_add.mpr ⟨x - z, (mem_filter.mp hy).1, z, (mem_filter.mp hz).1,
      sub_add_cancel _ _⟩
  have hbound := card_le_card (union_subset hU hV)
  rw [card_union_of_disjoint hdis, card_fullFiber_eq f hf, hVcard] at hbound
  exact (not_lt_of_ge hbound) hCard

end Fibers

/-- The least and greatest elements exhibit two translates whose intersection
contains at most the sum of the two endpoints. -/
private theorem twice_card_le_card_self_add_succ (U : Finset ℕ) (hU : U.Nonempty) :
    2 * U.card ≤ (U + U).card + 1 := by
  let lo := U.min' hU
  let hi := U.max' hU
  let L := U.image (fun x => lo + x)
  let R := (U.erase lo).image (fun x => x + hi)
  have hL : L ⊆ U + U := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact mem_add.mpr ⟨lo, min'_mem _ _, x, hx, rfl⟩
  have hR : R ⊆ U + U := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact mem_add.mpr ⟨x, (mem_erase.mp hx).2, hi, max'_mem _ _, rfl⟩
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr fun n hn hm => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    obtain ⟨y, hy, heq⟩ := mem_image.mp hm
    have hxhi : x ≤ hi := le_max' _ _ hx
    have hloy : lo ≤ y := min'_le _ _ (mem_erase.mp hy).2
    exact (mem_erase.mp hy).1 (by omega)
  have hcard := card_le_card (union_subset hL hR)
  rw [card_union_of_disjoint hdis, card_image_of_injective _ (add_right_injective lo),
    card_image_of_injective _ (add_left_injective hi), card_erase_of_mem (min'_mem U hU)] at hcard
  omega

/-- If twice an occupied class is absent, every unwrapped self-sum lies in
the upper interval, where folding preserves the number of distinct sums. -/
private theorem exceptional_self_sum_card (S : AddSubmonoid ℕ) {a q : ℕ} [NeZero q]
    (ha : 0 < a) (b : ZMod q) :
    let B := nongapsUpTo S (a - 1)
    let F := fun c : ZMod q => B.filter fun (n : ℕ) => (n : ZMod q) = c
    (F b).Nonempty → ¬ (F (b + b)).Nonempty →
      2 * (F b).card ≤ ((F b + F b).image (· % a)).card + 1 := by
  dsimp only
  intro hb hbb
  let U := (nongapsUpTo S (a - 1)).filter fun (n : ℕ) => (n : ZMod q) = b
  have hInterval : ∀ n ∈ U + U, a ≤ n ∧ n < a + a := by
    intro n hn
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hn
    obtain ⟨hxle, hxS⟩ := mem_nongapsUpTo.mp (mem_filter.mp hx).1
    obtain ⟨hyle, hyS⟩ := mem_nongapsUpTo.mp (mem_filter.mp hy).1
    constructor
    · by_contra! h
      apply hbb
      refine ⟨x + y, mem_filter.mpr ⟨mem_nongapsUpTo.mpr ⟨by omega, S.add_mem hxS hyS⟩, ?_⟩⟩
      rw [Nat.cast_add, (mem_filter.mp hx).2, (mem_filter.mp hy).2]
    · omega
  change 2 * U.card ≤ ((U + U).image (· % a)).card + 1
  rw [card_image_of_injOn]
  · exact twice_card_le_card_self_add_succ U hb
  · intro x hx y hy he
    have hx' := hInterval x hx
    have hy' := hInterval y hy
    have hmod (n : ℕ) (hn : a ≤ n ∧ n < a + a) : n % a = n - a := by
      rw [Nat.mod_eq_sub_mod hn.1, Nat.mod_eq_of_lt (by omega)]
    change x % a = y % a at he
    rw [hmod x hx', hmod y hy'] at he
    omega

private theorem index_cast_ker {a q : ℕ} (hqa : q ∣ a) :
    ((ZMod.castHom hqa (ZMod q)).toAddMonoidHom).ker.index = q := by
  let f := (ZMod.castHom hqa (ZMod q)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective hqa
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hf]
  exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans (Nat.card_zmod q)

set_option maxHeartbeats 2000000 in
/-- The exact finite residue proposition used by the high-depth reduction. -/
private theorem foldedParity : FoldedParity := by
  classical
  intro S a ha haS B C hDensity hSmall hProper
  let : NeZero a := ⟨ha.ne'⟩
  let cast : ℕ → ZMod a := fun n => (n : ZMod a)
  let A := B.image cast
  have hB (n : ℕ) (hn : n ∈ B) : n < a :=
    (mem_nongapsUpTo.mp hn).1.trans_lt (by omega)
  have hInjective : Set.InjOn cast (range a : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := ZMod.val_natCast_of_lt (mem_range.mp hx)
    have hy' := ZMod.val_natCast_of_lt (mem_range.mp hy)
    exact hx'.symm.trans ((congrArg ZMod.val hxy).trans hy')
  have hCardA : A.card = B.card :=
    card_image_of_injOn (hInjective.mono fun n hn => mem_range.mpr (hB n hn))
  have hCeq : C.image cast = A + A := by
    ext z
    simp only [C, A, mem_image, mem_add]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨cast x, ⟨x, hx, rfl⟩, cast y, ⟨y, hy, rfl⟩, by
        change (x : ZMod a) + (y : ZMod a) = (((x + y) % a : ℕ) : ZMod a)
        rw [ZMod.natCast_mod, Nat.cast_add]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(x+y)%a, ⟨x+y, ⟨x, hx, y, hy, rfl⟩, rfl⟩, by
        change (((x + y) % a : ℕ) : ZMod a) = (x : ZMod a) + (y : ZMod a)
        rw [ZMod.natCast_mod, Nat.cast_add]⟩
  have hCardC : (A + A).card = C.card := by
    rw [← hCeq]
    apply card_image_of_injOn
    apply hInjective.mono
    intro n hn
    obtain ⟨m, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.mod_lt _ ha)
  have hA0 : 0 ∈ A := by
    exact mem_image.mpr ⟨0, mem_nongapsUpTo.mpr ⟨Nat.zero_le _, S.zero_mem⟩, Nat.cast_zero⟩
  have hAA : A + A ≠ univ := by
    intro h
    have hc : (A + A).card = a := by rw [h, card_univ, ZMod.card]
    omega
  obtain ⟨H, X, hX, hXB, hExpansion⟩ := exists_addSubgroup_expansion_le A hA0 hAA
  let q := H.index
  let d := Nat.card H
  have hqa : q ∣ a := by simpa only [Nat.card_zmod] using H.index_dvd_card
  have hqd : q * d = a := by simpa only [Nat.card_zmod] using H.index_mul_card
  have : NeZero q := ⟨by intro h; simp [h] at hqd; omega⟩
  let f := (ZMod.castHom hqa (ZMod q)).toAddMonoidHom
  have hf : Function.Surjective f := ZMod.castHom_surjective hqa
  have hH : f.ker = H :=
    IsAddCyclic.addSubgroup_eq_iff_index_eq.mpr (index_cast_ker hqa)
  have hcast (n : ℕ) : f (cast n) = (n : ZMod q) := map_natCast (ZMod.castHom hqa _) n
  let T := A.image f
  let F := fun c : ZMod q => B.filter fun (n : ℕ) => (n : ZMod q) = c
  let U := fun c : ZMod q => A.filter fun x => f x = c
  have hT (c : ZMod q) : c ∈ T ↔ (F c).Nonempty := by
    constructor
    · intro hc
      obtain ⟨_, hz, rfl⟩ := mem_image.mp hc
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
      exact ⟨n, mem_filter.mpr ⟨hn, (hcast n).symm⟩⟩
    · rintro ⟨n, hn⟩
      exact mem_image.mpr ⟨cast n, mem_image_of_mem cast (mem_filter.mp hn).1,
        (hcast n).trans (mem_filter.mp hn).2⟩
  have hT0 : 0 ∈ T := mem_image.mpr ⟨0, hA0, map_zero f⟩
  have hU (c : ZMod q) : (F c).image cast = U c := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_image_of_mem cast (mem_filter.mp hn).1,
        (hcast n).trans (mem_filter.mp hn).2⟩
    · intro hz
      obtain ⟨hzA, hzc⟩ := mem_filter.mp hz
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hzA
      exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn, (hcast n).symm.trans hzc⟩, rfl⟩
  have hUF (c : ZMod q) : (U c).card = (F c).card := by
    rw [← hU]
    exact card_image_of_injOn (hInjective.mono fun n hn =>
      mem_range.mpr (hB n (mem_filter.mp hn).1))
  have hFull (c : ZMod q) : (fullFiber f c).card = d := by
    rw [card_fullFiber_eq f hf, hH]
  have hUd (c : ZMod q) : (U c).card ≤ d := by
    rw [← hFull c]
    exact card_le_card fun x hx => (mem_fullFiber _ _ _).mpr (mem_filter.mp hx).2
  have hX0 (x : ZMod a) : x ∈ X ↔ f x = 0 := by
    rw [hX, ← hH, AddMonoidHom.mem_ker]
  have hXBset : X + A = T.biUnion (fullFiber f) := expansion_eq_biUnion f A X hX0
  have hXBcard : (X + A).card = T.card * d := by
    rw [hXBset, card_biUnion]
    · simp [hFull, Nat.mul_comm]
    · intro i _ j _ hij
      exact disjoint_left.mpr fun x hx hy =>
        hij (((mem_fullFiber _ _ _).mp hx).symm.trans ((mem_fullFiber _ _ _).mp hy))
  have hXd : X.card = d := by
    have heq : X = fullFiber f 0 := by ext x; rw [hX0, mem_fullFiber]
    rw [heq, hFull]
  have hSum : (∑ c ∈ T, (U c).card) = A.card := (card_eq_sum_card_image f A).symm
  let δ := fun c => d - (U c).card
  have hDef : (∑ c ∈ T, δ c) + 2 ≤ d := by
    have hsum : (∑ c ∈ T, δ c) + (∑ c ∈ T, (U c).card) = T.card * d := by
      rw [← sum_add_distrib]
      have heq (c : ZMod q) : δ c + (U c).card = d :=
        Nat.sub_add_cancel (hUd c)
      simp [heq, Nat.mul_comm]
    rw [hXBcard, hXd, hCardA, hCardC] at hExpansion
    rw [hSum, hCardA] at hsum
    omega
  have hGood {i j : ZMod q} (hi : i ∈ T) (hj : j ∈ T) (hδ : δ i + δ j + 2 ≤ d) :
      i + j ∈ T := by
    apply (hT _).mpr
    have hpos : 0 < q * d := hqd ▸ ha
    have h := occupied_add_of_deficit S hpos i j
    rw [hqd] at h
    exact h ((hT _).mp hi) ((hT _).mp hj) (by simpa [δ, hUF] using hδ)
  have hSaturate {i j : ZMod q} (hδ : δ i + δ j + 2 ≤ d) :
      fullFiber f (i + j) ⊆ A + A := by
    apply fullFiber_subset_add_of_card f hf
    rw [hH]
    change d < (U i).card + (U j).card
    have hi := hUd i
    have hj := hUd j
    dsimp [δ] at hδ
    omega
  have hClosed : ∀ i ∈ T, ∀ j ∈ T, i + j ∈ T := by
    rcases occupied_classes_closed_or_pair T δ d hT0 hDef (fun _ hi _ hj => hGood hi hj) with
      h | ⟨b, hb, hb0, heq, hbb⟩
    · exact h
    · exfalso
      have hD : δ 0 + δ b + 2 ≤ d := by simpa [heq, Ne.symm hb0] using hDef
      have h00 : fullFiber f 0 ⊆ A + A := by
        -- The zero class has a representative at zero. The exceptional
        -- class must be the only class with a large self-deficit.
        have h00 : δ 0 + δ 0 + 2 ≤ d := by
          by_contra! h
          have hbsmall : δ b + δ b + 2 ≤ d := by omega
          exact hbb (hGood hb hb hbsmall)
        simpa using hSaturate h00
      have h0b : fullFiber f b ⊆ A + A := by simpa using hSaturate hD
      let V := ((F b + F b).image (· % a)).image cast
      have hVsub : V ⊆ A + A := by
        rw [← hCeq]
        apply image_subset_image
        exact image_subset_image (add_subset_add (filter_subset _ _) (filter_subset _ _))
      have hVfiber : V ⊆ fullFiber f (b + b) := by
        intro z hz
        obtain ⟨n, hn, hzn⟩ := mem_image.mp hz
        obtain ⟨m, hm, hnm⟩ := mem_image.mp hn
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hm
        apply (mem_fullFiber _ _ _).mpr
        rw [← hzn, ← hnm]
        change f (((x + y) % a : ℕ) : ZMod a) = b + b
        rw [ZMod.natCast_mod, Nat.cast_add, map_add, hcast x, hcast y,
          (mem_filter.mp hx).2, (mem_filter.mp hy).2]
      have hVcard : 2 * (F b).card ≤ V.card + 1 := by
        dsimp only [V]
        rw [card_image_of_injOn (hInjective.mono ?_)]
        · exact exceptional_self_sum_card S ha b ((hT _).mp hb) (fun h => hbb ((hT _).mpr h))
        · intro n hn
          obtain ⟨m, _, rfl⟩ := mem_image.mp hn
          exact mem_range.mpr (Nat.mod_lt _ ha)
      have hDis {i j : ZMod q} (hne : i ≠ j) : Disjoint (fullFiber f i) (fullFiber f j) :=
        disjoint_left.mpr fun x hx hy =>
          hne (((mem_fullFiber _ _ _).mp hx).symm.trans ((mem_fullFiber _ _ _).mp hy))
      have hDisV : Disjoint (fullFiber f 0 ∪ fullFiber f b) V := by
        rw [disjoint_union_left]
        exact ⟨(hDis (i := 0) (j := b+b) (fun h => hbb (h ▸ hT0))).mono_right hVfiber,
          (hDis (i := b) (j := b+b) (fun h => hbb (h ▸ hb))).mono_right hVfiber⟩
      have hCard := card_le_card (union_subset (union_subset h00 h0b) hVsub)
      rw [card_union_of_disjoint hDisV, card_union_of_disjoint (hDis hb0.symm), hFull, hFull,
        hCardC] at hCard
      have hAcard : A.card = (U 0).card + (U b).card := by
        simpa [heq, Ne.symm hb0] using hSum.symm
      rw [hCardA, hUF, hUF] at hAcard
      have h0d := hUd 0
      rw [hUF] at h0d
      omega
  let P : AddSubgroup (ZMod q) :=
    { carrier := T
      zero_mem' := hT0
      add_mem' := by
        intro x y hx hy
        exact hClosed x hx y hy
      neg_mem' := by
        intro x hx
        have heq : T.image (fun y => y + x) = T := by
          apply eq_of_subset_of_card_le
          · intro z hz
            obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
            exact hClosed y hy x hx
          · rw [card_image_of_injective _ (add_left_injective x)]
        obtain ⟨y, hy, h⟩ := mem_image.mp (heq.symm ▸ hT0)
        exact (eq_neg_of_add_eq_zero_left h) ▸ hy }
  let K := P.comap f
  have hAK (x : ZMod a) (hx : x ∈ A) : x ∈ K := by
    change f x ∈ T
    exact mem_image_of_mem f hx
  have hKproper : K ≠ ⊤ := by
    intro htop
    apply hXB
    rw [hXBset]
    apply eq_univ_of_forall
    intro x
    have hx : x ∈ K := htop ▸ AddSubgroup.mem_top x
    change f x ∈ T at hx
    exact mem_biUnion.mpr ⟨f x, hx, (mem_fullFiber _ _ _).mpr rfl⟩
  have hKcard : A.card ≤ Nat.card K := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe A]
    apply Fintype.card_le_of_injective (fun x : A => (⟨x, hAK x x.property⟩ : K))
    intro x y h
    exact Subtype.ext (congrArg (fun z : K => z.val) h)
  have hKi : K.index = 2 := by
    have hlt : 1 < K.index := AddSubgroup.one_lt_index_of_ne_top hKproper
    have hprod : K.index * Nat.card K = a := by simpa only [Nat.card_zmod] using K.index_mul_card
    by_contra! h
    have hm := Nat.mul_le_mul_right (Nat.card K) (show 3 ≤ K.index by omega)
    omega
  have h2a : 2 ∣ a := by simpa only [hKi, Nat.card_zmod] using K.index_dvd_card
  have hK2 : K = ((ZMod.castHom h2a (ZMod 2)).toAddMonoidHom).ker :=
    IsAddCyclic.addSubgroup_eq_iff_index_eq.mpr (hKi.trans (index_cast_ker h2a).symm)
  refine ⟨h2a, fun n hn => ?_⟩
  have hm := hAK (cast n) (mem_image_of_mem cast hn)
  rw [hK2, AddMonoidHom.mem_ker] at hm
  change ZMod.castHom h2a (ZMod 2) (n : ZMod a) = 0 at hm
  rw [map_natCast] at hm
  exact (ZMod.natCast_eq_zero_iff n 2).mp hm

/-- A positive top element folds the small nongaps injectively below its endpoint. -/
theorem parity_of_high_ordinarization (S : AddSubmonoid ℕ) {g : ℕ}
    (hCount : (nongapsUpTo S (2 * g)).card = g + 1)
    (hOrd : g + 5 ≤ 3 * (nongapsUpTo S g).card) :
    ∀ n, n ≤ g → n ∈ S → 2 ∣ n := by
  classical
  let A := nongapsUpTo S g
  have hA : A.Nonempty := ⟨0, mem_nongapsUpTo.mpr ⟨Nat.zero_le _, S.zero_mem⟩⟩
  let a := A.max' hA
  have ha : a ∈ A := max'_mem A hA
  obtain ⟨hag, haS⟩ := mem_nongapsUpTo.mp ha
  have hMax {n : ℕ} (hn : n ≤ g) (hS : n ∈ S) : n ≤ a :=
    le_max' A _ (mem_nongapsUpTo.mpr ⟨hn, hS⟩)
  have haPos : 0 < a := by
    by_contra! h
    have hSub : A ⊆ {0} := fun n hn => by
      obtain ⟨hnG, hnS⟩ := mem_nongapsUpTo.mp hn
      have := hMax hnG hnS
      simp only [mem_singleton]
      omega
    have hc := card_le_card hSub
    simp only [card_singleton] at hc
    change g + 5 ≤ 3 * A.card at hOrd
    omega
  let B := nongapsUpTo S (a - 1)
  let C := (B + B).image (· % a)
  have hB {n : ℕ} : n ∈ B ↔ n < a ∧ n ∈ S := by
    change n ∈ nongapsUpTo S (a - 1) ↔ _
    rw [mem_nongapsUpTo]
    exact and_congr_left' ⟨fun h => by omega, fun h => by omega⟩
  have hAeq : A = insert a B := by
    ext n
    change n ∈ nongapsUpTo S g ↔ n ∈ insert a B
    rw [mem_nongapsUpTo, mem_insert, hB]
    constructor
    · intro ⟨hn, hS⟩
      have := hMax hn hS
      exact (lt_or_eq_of_le this).elim (fun h => Or.inr ⟨h, hS⟩) (fun h => Or.inl h)
    · rintro (rfl | ⟨hn, hS⟩)
      · exact ⟨hag, haS⟩
      · exact ⟨hn.le.trans hag, hS⟩
  have haB : a ∉ B := fun h => (hB.mp h).1.false
  have hAB : A.card = B.card + 1 := by rw [hAeq, card_insert_of_notMem haB]
  have hR : g + 2 ≤ 3 * B.card := by
    change g + 5 ≤ 3 * A.card at hOrd
    omega
  have hLift {c : ℕ} (hc : c ∈ C) : c < a ∧ a + c ∈ S := by
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hc
    have hm := Nat.mod_lt s haPos
    refine ⟨hm, ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
    obtain ⟨hxL, hxS⟩ := hB.mp hx
    obtain ⟨hyL, hyS⟩ := hB.mp hy
    have hSum := S.add_mem hxS hyS
    by_cases h : x + y < a
    · rw [Nat.mod_eq_of_lt h]
      exact S.add_mem haS hSum
    · have hEq : (x + y) % a = x + y - a := by
        rw [Nat.mod_eq_sub_mod (by omega : a ≤ x + y), Nat.mod_eq_of_lt (by omega)]
      rw [hEq]
      have hLiftEq : a + (x + y - a) = x + y := by omega
      rwa [hLiftEq]
  let D := C.image (a + ·)
  have hDC : D.card = C.card := card_image_of_injective _ fun _ _ h => Nat.add_left_cancel h
  have hD {n : ℕ} (hn : n ∈ D) : a ≤ n ∧ n < 2 * a ∧ n ∈ S := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hn
    obtain ⟨hcL, hcS⟩ := hLift hc
    exact ⟨by omega, by omega, hcS⟩
  have hDis : Disjoint B D :=
    disjoint_left.mpr fun n hn hd => (not_lt_of_ge (hD hd).1) (hB.mp hn).1
  have hEnd : 2 * a ∉ B ∪ D := by
    rw [mem_union]
    rintro (hb | hd)
    · have := (hB.mp hb).1
      omega
    · exact (hD hd).2.1.false
  have hPacked : insert (2 * a) (B ∪ D) ⊆ nongapsUpTo S (2 * g) := by
    intro n hn
    rw [mem_insert, mem_union] at hn
    apply mem_nongapsUpTo.mpr
    rcases hn with rfl | hb | hd
    · have hSum : 2 * a = a + a := by omega
      exact ⟨by omega, hSum ▸ S.add_mem haS haS⟩
    · obtain ⟨hbL, hbS⟩ := hB.mp hb
      exact ⟨by omega, hbS⟩
    · obtain ⟨_, hdL, hdS⟩ := hD hd
      exact ⟨by omega, hdS⟩
  have hBudget := card_le_card hPacked
  rw [card_insert_of_notMem hEnd, card_union_of_disjoint hDis, hDC, hCount] at hBudget
  have hCproper : C.card < a := by
    by_contra! hc
    have hPosSub : B.erase 0 ⊆ Icc (g - a + 1) (a - 1) := by
      intro n hn
      obtain ⟨hn0, hnB⟩ := mem_erase.mp hn
      obtain ⟨hnL, hnS⟩ := hB.mp hnB
      have hAbove : g < a + n := by
        by_contra! h
        have := hMax h (S.add_mem haS hnS)
        omega
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hZeroB : 0 ∈ B := hB.mpr ⟨haPos, S.zero_mem⟩
    have hPosCard := card_le_card hPosSub
    rw [card_erase_of_mem hZeroB, Nat.card_Icc] at hPosCard
    omega
  have hThree : a < 3 * B.card := by omega
  have hSmall : C.card + 2 ≤ 2 * B.card := by omega
  obtain ⟨haEven, hBEven⟩ := foldedParity S a haPos haS hThree hSmall hCproper
  intro n hn hS
  rcases (hMax hn hS).lt_or_eq with h | rfl
  · exact hBEven n (hB.mpr ⟨h, hS⟩)
  · exact haEven

end D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability.Internal
