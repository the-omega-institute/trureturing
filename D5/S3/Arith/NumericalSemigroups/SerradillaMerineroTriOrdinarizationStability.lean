/- GID: D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Stabilization of tri-ordinarization depth counts from genus 6j + 20. -/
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
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Stabilization of tri-ordinarization counts

Question 8.1, second clause, of Serradilla-Merinero (arXiv:2612.26281v1).
The proof translates the odd members by two while fixing the even members.
The two families have the same depth deficit and their genera differ by one.
-/

set_option autoImplicit false

namespace D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability

open Finset
open scoped Pointwise BigOperators

private noncomputable def gapsUpTo (S : AddSubmonoid ℕ) (L : ℕ) : Finset ℕ := by
  classical
  exact (range (L + 1)).filter fun a => a ∉ S

private noncomputable def nongapsUpTo (S : AddSubmonoid ℕ) (L : ℕ) : Finset ℕ := by
  classical
  exact (range (L + 1)).filter fun a => a ∈ S

@[simp] private theorem mem_gapsUpTo {S : AddSubmonoid ℕ} {a L : ℕ} :
    a ∈ gapsUpTo S L ↔ a ≤ L ∧ a ∉ S := by
  classical
  simp [gapsUpTo]

@[simp] private theorem mem_nongapsUpTo {S : AddSubmonoid ℕ} {a L : ℕ} :
    a ∈ nongapsUpTo S L ↔ a ≤ L ∧ a ∈ S := by
  classical
  simp [nongapsUpTo]

private theorem card_nongaps_add_card_gaps (S : AddSubmonoid ℕ) (L : ℕ) :
    (nongapsUpTo S L).card + (gapsUpTo S L).card = L + 1 := by
  classical
  simpa only [gapsUpTo, nongapsUpTo, card_range] using
    (range (L + 1)).card_filter_add_card_filter_not (fun a => a ∈ S)

private def half (S : AddSubmonoid ℕ) : AddSubmonoid ℕ where
  carrier := {a | 2 * a ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change 2 * (a + b) ∈ S
    rw [Nat.mul_add]
    exact S.add_mem ha hb

/-- The intervals of lower and upper endpoints are disjoint except at the midpoint. -/
private theorem mem_of_gap_count_le (S : AddSubmonoid ℕ) {h L v a : ℕ}
    (hGaps : (gapsUpTo S L).card ≤ h)
    (hLower : 2 * (a + h) ≤ v) (hUpper : v - a ≤ L) : v ∈ S := by
  classical
  by_contra hv
  let chooseGap (i : ℕ) : ℕ := if a + i ∈ S then v - (a + i) else a + i
  have hEnds {i : ℕ} (hi : i < h + 1) :
      a + i + (v - (a + i)) = v ∧ 2 * (a + i) ≤ v := by omega
  have hCard : (range (h + 1)).card ≤ (gapsUpTo S L).card := by
    apply card_le_card_of_injOn chooseGap
    · intro i hi
      have hi' := mem_range.mp hi
      simp only [SetLike.mem_coe, mem_gapsUpTo, chooseGap]
      obtain ⟨hsum, hhalf⟩ := hEnds hi'
      split_ifs with hiS
      · refine ⟨by omega, fun hOther => hv ?_⟩
        rw [← hsum]
        exact S.add_mem hiS hOther
      · exact ⟨by omega, hiS⟩
    · intro i hi j hj hij
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      obtain ⟨hisum, hihalf⟩ := hEnds hi'
      obtain ⟨hjsum, hjhalf⟩ := hEnds hj'
      dsimp [chooseGap] at hij
      split_ifs at hij <;> omega
  rw [card_range] at hCard
  omega

/-- A prefix through at least `2*h+1` with at most `h` gaps forces the tail from `2*h`. -/
private theorem tail_of_gap_count_le (S : AddSubmonoid ℕ) {h L : ℕ}
    (hGaps : (gapsUpTo S L).card ≤ h) (hL : 2 * h + 1 ≤ L) :
    ∀ v, 2 * h ≤ v → v ∈ S := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    by_cases hSmall : v ≤ L
    · exact mem_of_gap_count_le S (a := 0) (v := v) hGaps (by omega) (by omega)
    · have hPrefix : gapsUpTo S (v - 1) ⊆ gapsUpTo S L := by
        intro x hx
        rw [mem_gapsUpTo] at hx ⊢
        exact ⟨by_contra fun hxL => hx.2 (ih x (by omega) (by omega)), hx.2⟩
      exact mem_of_gap_count_le S (a := 1) (v := v) ((card_le_card hPrefix).trans hGaps)
        (by omega) (by omega)

private theorem even_tail_of_high_depth (S : AddSubmonoid ℕ) {g h : ℕ}
    (hGenusBound : 6 * h + 14 ≤ g)
    (hDepth : (nongapsUpTo S (g - 2)).card = g / 2 - h)
    (hParity : ∀ n, n ≤ g - 2 → n ∈ S → 2 ∣ n) :
    (gapsUpTo (half S) (g / 2 - 1)).card = h ∧
      (∀ v, v ∉ half S → v ≤ g / 2 - 1) ∧
      (∀ n, 4 * h ≤ n → 2 ∣ n → n ∈ S) := by
  classical
  let L := g / 2 - 1
  have hCard : (nongapsUpTo (half S) L).card = (nongapsUpTo S (g - 2)).card := by
    let double : ℕ → ℕ := fun a => 2 * a
    have hImage : (nongapsUpTo (half S) L).image double = nongapsUpTo S (g - 2) := by
      ext n
      constructor
      · intro hn
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
        obtain ⟨haL, haS⟩ := mem_nongapsUpTo.mp ha
        exact mem_nongapsUpTo.mpr ⟨by dsimp [double]; dsimp [L] at haL; omega, haS⟩
      · intro hn
        obtain ⟨hnG, hnS⟩ := mem_nongapsUpTo.mp hn
        obtain ⟨a, rfl⟩ := hParity n hnG hnS
        exact mem_image.mpr ⟨a, mem_nongapsUpTo.mpr ⟨by dsimp [L]; omega, hnS⟩, rfl⟩
    have hInjective : Function.Injective double := by
      intro a b hab
      dsimp [double] at hab
      omega
    rw [← hImage, card_image_of_injective _ hInjective]
  have hGaps : (gapsUpTo (half S) L).card = h := by
    have hc := card_nongaps_add_card_gaps (half S) L
    have hLength : L + 1 = g / 2 := by dsimp [L]; omega
    rw [hCard, hDepth, hLength] at hc
    omega
  have hL : 2 * h + 1 ≤ L := by dsimp [L]; omega
  have hTail := tail_of_gap_count_le (half S) hGaps.le hL
  refine ⟨hGaps, fun v hv => by_contra fun hvL => hv (hTail v (by omega)), ?_⟩
  intro n hn he
  obtain ⟨a, rfl⟩ := he
  exact hTail a (by omega)

private theorem high_ordinarization_of_high_depth (S : AddSubmonoid ℕ) {g h : ℕ}
    (hGenusBound : 6 * h + 14 ≤ g)
    (hDepth : (nongapsUpTo S (g - 2)).card = g / 2 - h) :
    g + 5 ≤ 3 * (nongapsUpTo S g).card := by
  have hPrefix : nongapsUpTo S (g - 2) ⊆ nongapsUpTo S g := by
    intro a ha
    rw [mem_nongapsUpTo] at ha ⊢
    exact ⟨by omega, ha.2⟩
  have hCard := card_le_card hPrefix
  omega

private theorem even_tail_of_question_8_1_depth (S : AddSubmonoid ℕ) {g j : ℕ}
    (hGenusBound : 6 * j + 20 ≤ g)
    (hDepth : (nongapsUpTo S (g - 2)).card = (g / 2 - 2 - j) + 1)
    (hParity : ∀ n, n ≤ g → n ∈ S → 2 ∣ n) :
    (gapsUpTo (half S) (g / 2 - 1)).card = j + 1 ∧
      (∀ v, v ∉ half S → v ≤ g / 2 - 1) ∧
      (∀ n, 4 * (j + 1) ≤ n → 2 ∣ n → n ∈ S) := by
  exact even_tail_of_high_depth S (by omega) (by omega) fun n hn =>
    hParity n (by omega)

/-- The finite residue statement needed to discharge the parity hypothesis.
The premise uses the truncated semigroup itself, folded modulo one of its nongaps. -/
private def FoldedParity : Prop :=
  ∀ (S : AddSubmonoid ℕ) (a : ℕ), 0 < a → a ∈ S →
    let B := nongapsUpTo S (a - 1)
    let C := (B + B).image (· % a)
    a < 3 * B.card → C.card + 2 ≤ 2 * B.card → C.card < a →
      2 ∣ a ∧ ∀ n ∈ B, 2 ∣ n

private theorem card_nongaps_twice_of_genus (S : AddSubmonoid ℕ) {g : ℕ}
    (G : Finset ℕ) (hG : ∀ n, n ∈ G ↔ n ∉ S) (hg : G.card = g) :
    (nongapsUpTo S (2 * g)).card = g + 1 := by
  have hConductor {n : ℕ} (hn : 2 * g ≤ n) : n ∈ S :=
    mem_of_gap_count_le S (a := 0) (v := n) (L := n)
      (hg ▸ card_le_card (fun i hi => (hG i).mpr (mem_gapsUpTo.mp hi).2))
      (by omega) (by omega)
  have heq : gapsUpTo S (2 * g) = G := by
    ext n
    rw [mem_gapsUpTo, hG]
    constructor
    · exact And.right
    · intro hn
      refine ⟨?_, hn⟩
      by_contra! h
      exact hn (hConductor h.le)
  have hc := card_nongaps_add_card_gaps S (2 * g)
  rw [heq, hg] at hc
  omega

/-- A positive top element folds the small nongaps injectively below its endpoint. -/
private theorem parity_of_folded_parity (folded : FoldedParity) (S : AddSubmonoid ℕ) {g : ℕ}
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
  obtain ⟨haEven, hBEven⟩ := folded S a haPos haS hThree hSmall hCproper
  intro n hn hS
  rcases (hMax hn hS).lt_or_eq with h | rfl
  · exact hBEven n (hB.mpr ⟨h, hS⟩)
  · exact haEven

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

/-- Fix even naturals and send each odd natural to the next odd natural. -/
private def oddShift (n : ℕ) : ℕ := n + 2 * (n % 2)

private theorem oddShift_even (n : ℕ) (hn : 2 ∣ n) : oddShift n = n := by
  unfold oddShift
  omega

private theorem oddShift_odd (n : ℕ) (hn : ¬ 2 ∣ n) : oddShift n = n + 2 := by
  unfold oddShift
  omega

private theorem oddShift_mod_two (n : ℕ) : oddShift n % 2 = n % 2 := by
  unfold oddShift
  omega

private theorem oddShift_injective : Function.Injective oddShift := by
  intro a b hab
  have hp : a % 2 = b % 2 := by
    rw [← oddShift_mod_two a, ← oddShift_mod_two b, hab]
  unfold oddShift at hab
  omega

private theorem oddShift_ne_one (n : ℕ) : oddShift n ≠ 1 := by
  unfold oddShift
  omega

private theorem exists_oddShift_eq (n : ℕ) (hn : n ≠ 1) : ∃ a, oddShift a = n := by
  by_cases he : 2 ∣ n
  · exact ⟨n, oddShift_even n he⟩
  · exact ⟨n - 2, by unfold oddShift; omega⟩

private theorem oddShift_add (a b : ℕ) (h : 2 ∣ a ∨ 2 ∣ b) :
    oddShift (a + b) = oddShift a + oddShift b := by
  unfold oddShift
  rcases h with ha | hb <;> omega

/-- The cofinal even part starts by `evenStart`. Every member below `oddLower`
is even. Finiteness of the complement is independent of these two conditions. -/
private def EvenTailAndParity (S : AddSubmonoid ℕ) (evenStart oddLower : ℕ) : Prop :=
  (∀ n : ℕ, evenStart ≤ n → 2 ∣ n → n ∈ S) ∧
  (∀ n : ℕ, n < oddLower → n ∈ S → 2 ∣ n)

private def shiftUp (S : AddSubmonoid ℕ) (evenStart oddLower : ℕ)
    (hS : EvenTailAndParity S evenStart oddLower)
    (hBound : evenStart ≤ 2 * oddLower) : AddSubmonoid ℕ where
  carrier := oddShift '' (S : Set ℕ)
  zero_mem' := ⟨0, S.zero_mem, rfl⟩
  add_mem' := by
    change ∀ {x y : ℕ}, x ∈ oddShift '' (S : Set ℕ) →
      y ∈ oddShift '' (S : Set ℕ) → x + y ∈ oddShift '' (S : Set ℕ)
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    by_cases he : 2 ∣ a ∨ 2 ∣ b
    · exact ⟨a + b, S.add_mem ha hb, oddShift_add a b he⟩
    · have haOdd : ¬ 2 ∣ a := fun h => he (Or.inl h)
      have hbOdd : ¬ 2 ∣ b := fun h => he (Or.inr h)
      have haLower : oddLower ≤ a := by
        by_contra h
        exact haOdd (hS.2 a (by omega) ha)
      have hbLower : oddLower ≤ b := by
        by_contra h
        exact hbOdd (hS.2 b (by omega) hb)
      have hSumEven : 2 ∣ oddShift a + oddShift b := by
        rw [oddShift_odd a haOdd, oddShift_odd b hbOdd]
        omega
      refine ⟨oddShift a + oddShift b, hS.1 _ ?_ hSumEven, oddShift_even _ hSumEven⟩
      rw [oddShift_odd a haOdd, oddShift_odd b hbOdd]
      omega

private def shiftDown (T : AddSubmonoid ℕ) (evenStart oddLower : ℕ)
    (hT : EvenTailAndParity T evenStart (oddLower + 2))
    (hBound : evenStart ≤ 2 * oddLower) : AddSubmonoid ℕ where
  carrier := oddShift ⁻¹' (T : Set ℕ)
  zero_mem' := T.zero_mem
  add_mem' := by
    change ∀ {a b : ℕ}, oddShift a ∈ T → oddShift b ∈ T → oddShift (a + b) ∈ T
    intro a b ha hb
    by_cases he : 2 ∣ a ∨ 2 ∣ b
    · rw [oddShift_add a b he]
      exact T.add_mem ha hb
    · have haOdd : ¬ 2 ∣ a := fun h => he (Or.inl h)
      have hbOdd : ¬ 2 ∣ b := fun h => he (Or.inr h)
      have haLower : oddLower ≤ a := by
        by_contra h
        rw [oddShift_odd a haOdd] at ha
        have haEven := hT.2 (a + 2) (by omega) ha
        exact haOdd (by omega)
      have hbLower : oddLower ≤ b := by
        by_contra h
        rw [oddShift_odd b hbOdd] at hb
        have hbEven := hT.2 (b + 2) (by omega) hb
        exact hbOdd (by omega)
      have hSumEven : 2 ∣ a + b := by omega
      rw [oddShift_even _ hSumEven]
      exact hT.1 _ (by omega) hSumEven

/-- Odd membership shifts up by two. The inverse subtracts two from odd members.
Both carriers are additive submonoids with the same even tail. The first
possible odd member moves from the bound `oddLower` to `oddLower + 2`. -/
private def oddMembershipShift (evenStart oddLower : ℕ) (hBound : evenStart ≤ 2 * oddLower) :
    {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower} ≃
      {T : AddSubmonoid ℕ // EvenTailAndParity T evenStart (oddLower + 2)} where
  toFun S := ⟨shiftUp S.val evenStart oddLower S.property hBound, by
    constructor
    · intro n hn he
      exact ⟨n, S.property.1 n hn he, oddShift_even n he⟩
    · rintro n hn ⟨a, ha, rfl⟩
      by_cases he : 2 ∣ a
      · simpa only [oddShift_even a he] using he
      · rw [oddShift_odd a he] at hn
        exact (he (S.property.2 a (by omega) ha)).elim⟩
  invFun T := ⟨shiftDown T.val evenStart oddLower T.property hBound, by
    constructor
    · intro n hn he
      change oddShift n ∈ T.val
      rw [oddShift_even n he]
      exact T.property.1 n hn he
    · intro n hn hmem
      change oddShift n ∈ T.val at hmem
      by_contra he
      rw [oddShift_odd n he] at hmem
      have hnEven := T.property.2 (n + 2) (by omega) hmem
      exact he (by omega)⟩
  left_inv S := by
    apply Subtype.ext
    ext n
    change (∃ a, a ∈ S.val ∧ oddShift a = oddShift n) ↔ n ∈ S.val
    constructor
    · rintro ⟨a, ha, he⟩
      rwa [oddShift_injective he] at ha
    · exact fun hn => ⟨n, hn, rfl⟩
  right_inv T := by
    apply Subtype.ext
    ext n
    change (∃ a, oddShift a ∈ T.val ∧ oddShift a = n) ↔ n ∈ T.val
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hn
      have hne : n ≠ 1 := by
        rintro rfl
        have := T.property.2 1 (by omega) hn
        omega
      obtain ⟨a, rfl⟩ := exists_oddShift_eq n hne
      exact ⟨a, hn, rfl⟩

private theorem mem_oddMembershipShift (evenStart oddLower : ℕ) (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower}) (n : ℕ) :
    oddShift n ∈ (oddMembershipShift evenStart oddLower hBound S).val ↔ n ∈ S.val := by
  change (∃ a, a ∈ S.val ∧ oddShift a = oddShift n) ↔ n ∈ S.val
  constructor
  · rintro ⟨a, ha, he⟩
    rwa [oddShift_injective he] at ha
  · exact fun hn => ⟨n, hn, rfl⟩

private theorem one_not_mem_oddMembershipShift (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower}) :
    1 ∉ (oddMembershipShift evenStart oddLower hBound S).val := by
  rintro ⟨n, _, he⟩
  exact oddShift_ne_one n he

private theorem mem_oddMembershipShift_symm (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (T : {T : AddSubmonoid ℕ // EvenTailAndParity T evenStart (oddLower + 2)}) (n : ℕ) :
    n ∈ ((oddMembershipShift evenStart oddLower hBound).symm T).val ↔
      oddShift n ∈ T.val := Iff.rfl

private theorem even_mem_oddMembershipShift (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower})
    (n : ℕ) (hn : 2 ∣ n) :
    n ∈ (oddMembershipShift evenStart oddLower hBound S).val ↔ n ∈ S.val := by
  simpa only [oddShift_even n hn] using mem_oddMembershipShift evenStart oddLower hBound S n

private theorem odd_add_two_mem_oddMembershipShift (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower})
    (n : ℕ) (hn : ¬ 2 ∣ n) :
    n + 2 ∈ (oddMembershipShift evenStart oddLower hBound S).val ↔ n ∈ S.val := by
  simpa only [oddShift_odd n hn] using mem_oddMembershipShift evenStart oddLower hBound S n

/-- The finite gap set of the shifted monoid consists of the images of the old
gaps together with the new gap 1. -/
private theorem gaps_oddMembershipShift (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower})
    (G : Finset ℕ) (hG : ∀ n : ℕ, n ∈ G ↔ n ∉ S.val) :
    let shiftedGaps := insert 1 (G.map ⟨oddShift, oddShift_injective⟩)
    (∀ n : ℕ, n ∈ shiftedGaps ↔ n ∉ (oddMembershipShift evenStart oddLower hBound S).val) ∧
      shiftedGaps.card = G.card + 1 := by
  have hOne : 1 ∉ G.map ⟨oddShift, oddShift_injective⟩ := by
    intro h
    obtain ⟨n, _, hn⟩ := Finset.mem_map.mp h
    exact oddShift_ne_one n hn
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hOne, Finset.card_map]⟩
  intro n
  by_cases hn : n = 1
  · subst n
    simp [one_not_mem_oddMembershipShift evenStart oddLower hBound S]
  · obtain ⟨a, rfl⟩ := exists_oddShift_eq n hn
    rw [Finset.mem_insert, or_iff_right hn, Finset.mem_map_mk, hG,
      mem_oddMembershipShift evenStart oddLower hBound S]

/-- The inverse removes exactly one gap. Both the input and output finite
gap sets are specified by their membership equivalences. -/
private theorem gaps_oddMembershipShift_symm (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (T : {T : AddSubmonoid ℕ // EvenTailAndParity T evenStart (oddLower + 2)})
    (G : Finset ℕ) (hG : ∀ n : ℕ, n ∈ G ↔ n ∉ T.val) :
    ∃ H : Finset ℕ,
      (∀ n : ℕ, n ∈ H ↔ n ∉ ((oddMembershipShift evenStart oddLower hBound).symm T).val) ∧
      H.card + 1 = G.card := by
  let H := G.preimage oddShift oddShift_injective.injOn
  have hH (n : ℕ) :
      n ∈ H ↔ n ∉ ((oddMembershipShift evenStart oddLower hBound).symm T).val := by
    change n ∈ G.preimage oddShift oddShift_injective.injOn ↔ _
    rw [Finset.mem_preimage, hG, mem_oddMembershipShift_symm]
  refine ⟨H, hH, ?_⟩
  obtain ⟨hNew, hCard⟩ := gaps_oddMembershipShift evenStart oddLower hBound
    ((oddMembershipShift evenStart oddLower hBound).symm T) H hH
  rw [Equiv.apply_symm_apply] at hNew
  have hEq : insert 1 (H.map ⟨oddShift, oddShift_injective⟩) = G := by
    ext n
    exact (hNew n).trans (hG n).symm
  rw [hEq] at hCard
  exact hCard.symm

/-- The three largest gaps in decreasing order, as in Definition 2.2. -/
private def ThreeLargestGaps (S : AddSubmonoid ℕ) (F1 F2 F3 : ℕ) : Prop :=
  F3 < F2 ∧ F2 < F1 ∧ F1 ∉ S ∧ F2 ∉ S ∧ F3 ∉ S ∧
    ∀ n : ℕ, F3 < n → n ∉ S → n = F1 ∨ n = F2

/-- The raw swap in Definition 2.2. Cofiniteness and zero membership follow
from removing a positive nongap and inserting a gap. -/
private def thirdGapSwap (S : AddSubmonoid ℕ) (m F3 : ℕ) : Set ℕ :=
  insert F3 ((S : Set ℕ) \ {m})

private theorem mem_thirdGapSwap (S : AddSubmonoid ℕ) (m F3 n : ℕ) :
    n ∈ thirdGapSwap S m F3 ↔ n = F3 ∨ (n ∈ S ∧ n ≠ m) := Iff.rfl

/-- The swap criterion with both gaps above the third retained as tests.
The criterion concerns closure of the exact raw swap in Definition 2.2. -/
private theorem thirdGapSwap_closed_iff (S : AddSubmonoid ℕ) (m F1 F2 F3 : ℕ)
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m) (hF : ThreeLargestGaps S F1 F2 F3) :
    (∀ a b : ℕ, a ∈ thirdGapSwap S m F3 → b ∈ thirdGapSwap S m F3 →
      a + b ∈ thirdGapSwap S m F3) ↔
    (2 * F3 ∈ S ∧ 2 * F3 ≠ m) ∧
      (F1 - F3 ∉ S ∨ F1 - F3 = m) ∧ (F2 - F3 ∉ S ∨ F2 - F3 = m) := by
  obtain ⟨h32, h21, h1, h2, h3, hAbove⟩ := hF
  have hF3Pos : 0 < F3 := by
    by_contra h
    have hZero : F3 = 0 := by omega
    exact h3 (hZero ▸ S.zero_mem)
  have hF3Mem : F3 ∈ thirdGapSwap S m F3 := (mem_thirdGapSwap S m F3 F3).mpr (Or.inl rfl)
  constructor
  · intro hClosed
    have hDouble := (mem_thirdGapSwap S m F3 (F3 + F3)).mp (hClosed F3 F3 hF3Mem hF3Mem)
    have hDoubleNe : F3 + F3 ≠ F3 := by omega
    have hGapDiff (F : ℕ) (hLt : F3 < F) (hGap : F ∉ S) :
        F - F3 ∉ S ∨ F - F3 = m := by
      by_cases hEq : F - F3 = m
      · exact Or.inr hEq
      · refine Or.inl fun hn => hGap ?_
        have hMem := hClosed F3 (F - F3) hF3Mem
          ((mem_thirdGapSwap S m F3 _).mpr (Or.inr ⟨hn, hEq⟩))
        have hSum : F3 + (F - F3) = F := by omega
        rw [hSum] at hMem
        exact ((mem_thirdGapSwap S m F3 F).mp hMem).resolve_left (by omega) |>.1
    exact ⟨by simpa [Nat.two_mul] using hDouble.resolve_left hDoubleNe,
      hGapDiff F1 (by omega) h1, hGapDiff F2 h32 h2⟩
  · rintro ⟨hDouble, hDiff1, hDiff2⟩ a b ha hb
    have hMixed (x : ℕ) (hx : x ∈ S) (hxNe : x ≠ m) :
        F3 + x ∈ thirdGapSwap S m F3 := by
      by_cases hxZero : x = 0
      · simpa [hxZero] using hF3Mem
      · have hxPos : 0 < x := by omega
        have hSumNe : F3 + x ≠ m := by
          have hLe := hm.2 (show x ∈ {n : ℕ | 0 < n ∧ n ∈ S} from ⟨hxPos, hx⟩)
          omega
        refine (mem_thirdGapSwap S m F3 _).mpr (Or.inr ⟨?_, hSumNe⟩)
        by_contra hGap
        have hGt : F3 < F3 + x := by omega
        have hSub : F3 + x - F3 = x := by omega
        rcases hAbove _ hGt hGap with hEq | hEq
        · rw [← hEq, hSub] at hDiff1
          exact hxNe (hDiff1.resolve_left (fun h => h hx))
        · rw [← hEq, hSub] at hDiff2
          exact hxNe (hDiff2.resolve_left (fun h => h hx))
    rcases (mem_thirdGapSwap S m F3 a).mp ha with haEq | ⟨haS, haNe⟩
    · subst a
      rcases (mem_thirdGapSwap S m F3 b).mp hb with hbEq | ⟨hbS, hbNe⟩
      · subst b
        apply (mem_thirdGapSwap S m F3 _).mpr
        exact Or.inr (by simpa [Nat.two_mul] using hDouble)
      · exact hMixed b hbS hbNe
    · rcases (mem_thirdGapSwap S m F3 b).mp hb with hbEq | ⟨hbS, hbNe⟩
      · subst b
        simpa [Nat.add_comm] using hMixed a haS haNe
      · refine (mem_thirdGapSwap S m F3 _).mpr (Or.inr ⟨S.add_mem haS hbS, ?_⟩)
        by_cases hbZero : b = 0
        · simpa [hbZero] using haNe
        · by_cases haZero : a = 0
          · simpa [haZero] using hbNe
          · have haLe := hm.2 (show a ∈ {n : ℕ | 0 < n ∧ n ∈ S} from ⟨by omega, haS⟩)
            omega

/-- With all three largest gaps odd and the third at or above the even tail,
their ranks are unchanged after shifting their values by two. -/
private theorem threeLargestGaps_oddMembershipShift (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower})
    (F1 F2 F3 : ℕ) (hF : ThreeLargestGaps S.val F1 F2 F3)
    (h1Odd : ¬ 2 ∣ F1) (h2Odd : ¬ 2 ∣ F2) (h3Odd : ¬ 2 ∣ F3)
    (hF3Tail : evenStart ≤ F3) :
    ThreeLargestGaps (oddMembershipShift evenStart oddLower hBound S).val
      (F1 + 2) (F2 + 2) (F3 + 2) := by
  let T := (oddMembershipShift evenStart oddLower hBound S).val
  change ThreeLargestGaps T (F1 + 2) (F2 + 2) (F3 + 2)
  obtain ⟨h32, h21, h1, h2, h3, hAbove⟩ := hF
  have hShiftOdd (n : ℕ) (hn : ¬ 2 ∣ n) : n + 2 ∈ T ↔ n ∈ S.val :=
    odd_add_two_mem_oddMembershipShift evenStart oddLower hBound S n hn
  refine ⟨by omega, by omega, fun h => h1 ((hShiftOdd F1 h1Odd).mp h),
    fun h => h2 ((hShiftOdd F2 h2Odd).mp h),
    fun h => h3 ((hShiftOdd F3 h3Odd).mp h), ?_⟩
  intro n hGt hGap
  obtain ⟨a, rfl⟩ := exists_oddShift_eq n (by omega)
  have haGap : a ∉ S.val := fun ha =>
    hGap ((mem_oddMembershipShift evenStart oddLower hBound S a).mpr ha)
  have haOdd : ¬ 2 ∣ a := by
    intro haEven
    rw [oddShift_even a haEven] at hGt
    exact haGap (S.property.1 a (by omega) haEven)
  rw [oddShift_odd a haOdd] at hGt ⊢
  rcases hAbove a (by omega) haGap with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The even multiplicity is the least positive member on both sides. -/
private theorem multiplicity_oddMembershipShift (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower})
    (m : ℕ) (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S.val} m) (hmEven : 2 ∣ m) :
    IsLeast {n : ℕ | 0 < n ∧ n ∈ (oddMembershipShift evenStart oddLower hBound S).val} m := by
  refine ⟨⟨hm.1.1, (even_mem_oddMembershipShift evenStart oddLower hBound S m hmEven).mpr
    hm.1.2⟩, ?_⟩
  intro n hn
  obtain ⟨hnPos, hnMem⟩ := hn
  have hnNe : n ≠ 1 := fun h =>
    one_not_mem_oddMembershipShift evenStart oddLower hBound S (h ▸ hnMem)
  obtain ⟨a, rfl⟩ := exists_oddShift_eq n hnNe
  have haMem := (mem_oddMembershipShift evenStart oddLower hBound S a).mp hnMem
  have haPos : 0 < a := by unfold oddShift at hnPos; omega
  have hmLe := hm.2 (show a ∈ {n : ℕ | 0 < n ∧ n ∈ S.val} from ⟨haPos, haMem⟩)
  unfold oddShift
  omega

/-- Additive closure of the raw T3 swap is equivalent across the odd shift.
The input gives the three largest gaps and the bounds ensuring they are
above the even gaps and that their doubles are above the multiplicity. -/
private theorem t3_closed_oddMembershipShift_iff (evenStart oddLower : ℕ)
    (hBound : evenStart ≤ 2 * oddLower)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S evenStart oddLower})
    (m F1 F2 F3 : ℕ)
    (hm : IsLeast {n : ℕ | 0 < n ∧ n ∈ S.val} m) (hmEven : 2 ∣ m)
    (hmBound : m ≤ evenStart)
    (hF : ThreeLargestGaps S.val F1 F2 F3)
    (h1Odd : ¬ 2 ∣ F1) (h2Odd : ¬ 2 ∣ F2) (h3Odd : ¬ 2 ∣ F3)
    (hF3Tail : evenStart ≤ F3) :
    let T := (oddMembershipShift evenStart oddLower hBound S).val
    (∀ a b : ℕ, a ∈ thirdGapSwap T m (F3 + 2) → b ∈ thirdGapSwap T m (F3 + 2) →
      a + b ∈ thirdGapSwap T m (F3 + 2)) ↔
    (∀ a b : ℕ, a ∈ thirdGapSwap S.val m F3 → b ∈ thirdGapSwap S.val m F3 →
      a + b ∈ thirdGapSwap S.val m F3) := by
  dsimp only
  have hmT := multiplicity_oddMembershipShift evenStart oddLower hBound S m hm hmEven
  have hFT := threeLargestGaps_oddMembershipShift evenStart oddLower hBound
    S F1 F2 F3 hF h1Odd h2Odd h3Odd hF3Tail
  have hTailT := (oddMembershipShift evenStart oddLower hBound S).property.1
  have hmPos := hm.1.1
  have hDoubleS : 2 * F3 ∈ S.val ∧ 2 * F3 ≠ m :=
    ⟨S.property.1 _ (by omega) (by omega), by omega⟩
  have hDoubleT : 2 * (F3 + 2) ∈ (oddMembershipShift evenStart oddLower hBound S).val ∧
      2 * (F3 + 2) ≠ m :=
    ⟨hTailT _ (by omega) (by omega), by omega⟩
  have hDiff (F : ℕ) (hOdd : ¬ 2 ∣ F) :
      F - F3 ∈ (oddMembershipShift evenStart oddLower hBound S).val ↔ F - F3 ∈ S.val :=
    even_mem_oddMembershipShift evenStart oddLower hBound S _ (by omega)
  have hDiff1 := hDiff F1 h1Odd
  have hDiff2 := hDiff F2 h2Odd
  have hSub1 : F1 + 2 - (F3 + 2) = F1 - F3 := by omega
  have hSub2 : F2 + 2 - (F3 + 2) = F2 - F3 := by omega
  rw [thirdGapSwap_closed_iff _ m (F1 + 2) (F2 + 2) (F3 + 2) hmT hFT,
    thirdGapSwap_closed_iff _ m F1 F2 F3 hm hF, hSub1, hSub2, hDiff1, hDiff2]
  exact ⟨fun h => ⟨hDoubleS, h.2⟩, fun h => ⟨hDoubleT, h.2⟩⟩

/-- The complement of the monoid has exactly `g` elements. -/
private def HasGenus (S : AddSubmonoid ℕ) (g : ℕ) : Prop :=
  ∃ G : Finset ℕ, (∀ n : ℕ, n ∈ G ↔ n ∉ S) ∧ G.card = g

/-- Section 6 counts positive nongaps up to and including `g - 2`. -/
private noncomputable def t3Depth (S : AddSubmonoid ℕ) (g : ℕ) : ℕ :=
  ((nongapsUpTo S (g - 2)).erase 0).card

private theorem t3Depth_add_one (S : AddSubmonoid ℕ) (g : ℕ) :
    t3Depth S g + 1 = (nongapsUpTo S (g - 2)).card :=
  card_erase_add_one (mem_nongapsUpTo.mpr ⟨Nat.zero_le _, S.zero_mem⟩)

private theorem tail_parity_of_high_t3Depth {S : AddSubmonoid ℕ} {g j : ℕ}
    (hBound : 6 * j + 20 ≤ g) (hGenus : HasGenus S g)
    (hDepth : t3Depth S g = g / 2 - 2 - j) :
    EvenTailAndParity S (4 * (j + 1)) (g + 1) := by
  obtain ⟨G, hG, hCard⟩ := hGenus
  have hPrefix := t3Depth_add_one S g
  rw [hDepth] at hPrefix
  have hOrd := high_ordinarization_of_high_depth S (h := j + 1) (by omega) (by omega)
  have hParity := parity_of_folded_parity foldedParity S
    (card_nongaps_twice_of_genus S G hG hCard) hOrd
  exact ⟨(even_tail_of_question_8_1_depth S hBound hPrefix.symm hParity).2.2,
    fun n hn => hParity n (by omega)⟩

private theorem genus_shift_iff {e l g : ℕ} (hBound : e ≤ 2 * l)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S e l}) :
    HasGenus S.val g ↔ HasGenus (oddMembershipShift e l hBound S).val (g + 1) := by
  constructor
  · rintro ⟨G, hG, hCard⟩
    obtain ⟨hMem, hShiftCard⟩ := gaps_oddMembershipShift e l hBound S G hG
    exact ⟨insert 1 (G.map ⟨oddShift, oddShift_injective⟩), hMem, by omega⟩
  · rintro ⟨G, hG, hCard⟩
    obtain ⟨H, hH, hShiftCard⟩ := gaps_oddMembershipShift_symm e l hBound
      (oddMembershipShift e l hBound S) G hG
    rw [Equiv.symm_apply_apply] at hH
    exact ⟨H, hH, by omega⟩

private theorem depth_shift_iff {g j : ℕ} (hBound : 6 * j + 20 ≤ g)
    (hb : 4 * (j + 1) ≤ 2 * g)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S (4 * (j + 1)) g}) :
    t3Depth S.val g = g / 2 - 2 - j ↔
      t3Depth (oddMembershipShift (4 * (j + 1)) g hb S).val (g + 1) =
        (g + 1) / 2 - 2 - j := by
  classical
  let T := oddMembershipShift (4 * (j + 1)) g hb S
  have hMem (n : ℕ) (hn : n ≤ g - 2) : n ∈ T.val ↔ n ∈ S.val := by
    by_cases he : 2 ∣ n
    · exact even_mem_oddMembershipShift _ _ hb S n he
    · exact iff_of_false
        (fun hm => he (T.property.2 n (by omega) hm))
        (fun hm => he (S.property.2 n (by omega) hm))
  have hOld : nongapsUpTo T.val (g - 2) = nongapsUpTo S.val (g - 2) := by
    ext n
    simp only [mem_nongapsUpTo]
    exact and_congr_right (hMem n)
  have hNew (n : ℕ) :
      n ∈ nongapsUpTo T.val (g + 1 - 2) ↔
        n ∈ nongapsUpTo T.val (g - 2) ∨ n = g - 1 ∧ n ∈ T.val := by
    simp only [mem_nongapsUpTo]
    constructor
    · intro hn
      by_cases hOldCut : n ≤ g - 2
      · exact Or.inl ⟨hOldCut, hn.2⟩
      · exact Or.inr ⟨by omega, hn.2⟩
    · rintro (⟨hn, hm⟩ | ⟨rfl, hm⟩)
      · exact ⟨by omega, hm⟩
      · exact ⟨by omega, hm⟩
  have hMissing : g - 1 ∉ nongapsUpTo S.val (g - 2) := by
    simp only [mem_nongapsUpTo]
    omega
  have hDepthS := t3Depth_add_one S.val g
  have hDepthT := t3Depth_add_one T.val (g + 1)
  change _ ↔ t3Depth T.val (g + 1) = _
  by_cases he : 2 ∣ g - 1
  · have hMember := T.property.1 (g - 1) (by omega) he
    have hEq : nongapsUpTo T.val (g + 1 - 2) =
        insert (g - 1) (nongapsUpTo S.val (g - 2)) := by
      ext n
      rw [hNew, hOld, mem_insert, or_comm]
      exact or_congr (and_iff_left_of_imp (fun h => h ▸ hMember)) Iff.rfl
    rw [hEq, card_insert_of_notMem hMissing] at hDepthT
    omega
  · have hNotMember : g - 1 ∉ T.val := fun h => he (T.property.2 _ (by omega) h)
    have hEq : nongapsUpTo T.val (g + 1 - 2) = nongapsUpTo S.val (g - 2) := by
      ext n
      rw [hNew, hOld, or_iff_left]
      rintro ⟨rfl, h⟩
      exact hNotMember h
    rw [hEq] at hDepthT
    omega

private theorem exists_threeLargestGaps_above {S : AddSubmonoid ℕ} {g e : ℕ}
    (hGenus : HasGenus S g) (h : EvenTailAndParity S e g)
    (heEven : 2 ∣ e) (he : e + 5 < g) :
    ∃ F1 F2 F3 : ℕ, ThreeLargestGaps S F1 F2 F3 ∧ e ≤ F3 := by
  classical
  obtain ⟨G, hG, _⟩ := hGenus
  let H := G.filter (e ≤ ·)
  have hH (n : ℕ) : n ∈ H ↔ n ∉ S ∧ e ≤ n := by
    simp only [H, mem_filter, hG]
  have hTriple : ({e + 1, e + 3, e + 5} : Finset ℕ) ⊆ H := by
    intro n hn
    simp only [mem_insert, mem_singleton] at hn
    have hne : ¬ 2 ∣ n := by omega
    exact (hH n).mpr ⟨fun hm => hne (h.2 n (by omega) hm), by omega⟩
  have hCard : 3 ≤ H.card := by
    have hc := card_le_card hTriple
    have hn1 : e + 1 ∉ ({e + 3, e + 5} : Finset ℕ) := by simp
    have hn3 : e + 3 ∉ ({e + 5} : Finset ℕ) := by simp
    rwa [card_insert_of_notMem hn1, card_insert_of_notMem hn3, card_singleton] at hc
  have hNonempty : H.Nonempty := card_pos.mp (by omega)
  let F1 := H.max' hNonempty
  have h1 : F1 ∈ H := max'_mem _ _
  let H2 := H.erase F1
  have hc2 : H2.card + 1 = H.card := card_erase_add_one h1
  have hNonempty2 : H2.Nonempty := card_pos.mp (by omega)
  let F2 := H2.max' hNonempty2
  obtain ⟨h21, h2⟩ := mem_erase.mp (max'_mem H2 hNonempty2)
  let H3 := H2.erase F2
  have hc3 : H3.card + 1 = H2.card := card_erase_add_one (max'_mem H2 hNonempty2)
  have hNonempty3 : H3.Nonempty := card_pos.mp (by omega)
  let F3 := H3.max' hNonempty3
  obtain ⟨h32, h3in2⟩ := mem_erase.mp (max'_mem H3 hNonempty3)
  have h3 : F3 ∈ H := (mem_erase.mp h3in2).2
  have h21le : F2 ≤ F1 := le_max' H _ h2
  have h32le : F3 ≤ F2 := le_max' H2 _ h3in2
  refine ⟨F1, F2, F3, ⟨by omega, by omega, ((hH _).mp h1).1,
    ((hH _).mp h2).1, ((hH _).mp h3).1, ?_⟩, ((hH _).mp h3).2⟩
  intro n hn hGap
  by_contra! hne
  have hnH := (hH n).mpr ⟨hGap, ((hH _).mp h3).2.trans hn.le⟩
  have hnH3 : n ∈ H3 := mem_erase.mpr ⟨hne.2, mem_erase.mpr ⟨hne.1, hnH⟩⟩
  exact (not_le_of_gt hn) (le_max' H3 _ hnH3)

private theorem thirdLargestGap_unique {S : AddSubmonoid ℕ} {a b c x y z : ℕ}
    (h : ThreeLargestGaps S a b c) (k : ThreeLargestGaps S x y z) : c = z := by
  obtain ⟨hcb, hba, ha, hb, hc, hAbove⟩ := h
  obtain ⟨hzy, hyx, hx, hy, hz, kAbove⟩ := k
  rcases lt_trichotomy c z with hcz | heq | hzc
  · have h₁ := hAbove x (by omega) hx
    have h₂ := hAbove y (by omega) hy
    have h₃ := hAbove z hcz hz
    omega
  · exact heq
  · have h₁ := kAbove a (by omega) ha
    have h₂ := kAbove b (by omega) hb
    have h₃ := kAbove c hzc hc
    omega

/-- The genus and depth are as in Section 6, including its natural-domain
bound and additive closure of the third-gap swap. -/
private def T3Eligible (g r : ℕ) (S : AddSubmonoid ℕ) : Prop :=
  HasGenus S g ∧ t3Depth S g = r ∧
    ∃ m F1 F2 F3 : ℕ, IsLeast {n : ℕ | 0 < n ∧ n ∈ S} m ∧ m ≤ g - 2 ∧
      ThreeLargestGaps S F1 F2 F3 ∧
      ∀ a b : ℕ, a ∈ thirdGapSwap S m F3 → b ∈ thirdGapSwap S m F3 →
        a + b ∈ thirdGapSwap S m F3

private theorem t3Eligible_shift_iff {g j : ℕ} (hBound : 6 * j + 20 ≤ g)
    (hb : 4 * (j + 1) ≤ 2 * g)
    (S : {S : AddSubmonoid ℕ // EvenTailAndParity S (4 * (j + 1)) g}) :
    T3Eligible g (g / 2 - 2 - j) S.val ↔
      T3Eligible (g + 1) ((g + 1) / 2 - 2 - j)
        (oddMembershipShift (4 * (j + 1)) g hb S).val := by
  let e := 4 * (j + 1)
  let T := oddMembershipShift e g hb S
  have hGenus := genus_shift_iff (g := g) hb S
  have hDepth := depth_shift_iff hBound hb S
  have hLocal (hG : HasGenus S.val g) :
      ∃ m F1 F2 F3 : ℕ,
        IsLeast {n : ℕ | 0 < n ∧ n ∈ S.val} m ∧ m ≤ g - 2 ∧
        IsLeast {n : ℕ | 0 < n ∧ n ∈ T.val} m ∧ m ≤ g + 1 - 2 ∧
        ThreeLargestGaps S.val F1 F2 F3 ∧
        ThreeLargestGaps T.val (F1 + 2) (F2 + 2) (F3 + 2) ∧
        ((∀ a b : ℕ, a ∈ thirdGapSwap T.val m (F3 + 2) →
              b ∈ thirdGapSwap T.val m (F3 + 2) → a + b ∈ thirdGapSwap T.val m (F3 + 2)) ↔
          (∀ a b : ℕ, a ∈ thirdGapSwap S.val m F3 →
              b ∈ thirdGapSwap S.val m F3 → a + b ∈ thirdGapSwap S.val m F3)) := by
    classical
    have heEven : 2 ∣ e := by dsimp [e]; omega
    have hePos : 0 < e := by dsimp [e]; omega
    have heMem := S.property.1 e le_rfl heEven
    have hExists : ∃ n : ℕ, 0 < n ∧ n ∈ S.val := ⟨e, hePos, heMem⟩
    obtain ⟨m, hm⟩ := Nat.findX hExists
    have hmLeast : IsLeast {n : ℕ | 0 < n ∧ n ∈ S.val} m :=
      ⟨hm.1, fun n hn => by
        by_contra! h
        exact hm.2 n h hn⟩
    have hmLe : m ≤ e := hmLeast.2 (show e ∈ {n : ℕ | 0 < n ∧ n ∈ S.val} from ⟨hePos, heMem⟩)
    have hmEven := S.property.2 m (by dsimp [e] at hmLe; omega) hmLeast.1.2
    obtain ⟨F1, F2, F3, hF, hF3⟩ :=
      exists_threeLargestGaps_above hG S.property heEven (by omega)
    have hOdd (n : ℕ) (hn : e ≤ n) (hGap : n ∉ S.val) : ¬ 2 ∣ n :=
      fun he => hGap (S.property.1 n hn he)
    have h1 := hOdd F1 (hF3.trans (hF.1.trans hF.2.1).le) hF.2.2.1
    have h2 := hOdd F2 (hF3.trans hF.1.le) hF.2.2.2.1
    have h3 := hOdd F3 hF3 hF.2.2.2.2.1
    have hmT := multiplicity_oddMembershipShift e g hb S m hmLeast hmEven
    have hFT := threeLargestGaps_oddMembershipShift e g hb S F1 F2 F3 hF h1 h2 h3 hF3
    have hClosed := t3_closed_oddMembershipShift_iff e g hb S m F1 F2 F3
      hmLeast hmEven hmLe hF h1 h2 h3 hF3
    dsimp [e] at hmLe
    exact ⟨m, F1, F2, F3, hmLeast, by omega, hmT, by omega, hF, hFT, hClosed⟩
  constructor
  · rintro ⟨hG, hD, m, a, b, c, hm, _, hF, hClosed⟩
    obtain ⟨m', F1, F2, F3, hm', _, hmT, hmTBound, hFS, hFT, hIff⟩ := hLocal hG
    have hme := hm.unique hm'
    have hce := thirdLargestGap_unique hF hFS
    rw [hme, hce] at hClosed
    exact ⟨hGenus.mp hG, hDepth.mp hD, m', F1 + 2, F2 + 2, F3 + 2,
      hmT, hmTBound, hFT, hIff.mpr hClosed⟩
  · rintro ⟨hG, hD, m, a, b, c, hm, _, hF, hClosed⟩
    have hGS := hGenus.mpr hG
    obtain ⟨m', F1, F2, F3, hm', hmBound, hmT, _, hFS, hFT, hIff⟩ := hLocal hGS
    have hme := hm.unique hmT
    have hce := thirdLargestGap_unique hF hFT
    rw [hme, hce] at hClosed
    exact ⟨hGS, hDepth.mpr hD, m', F1, F2, F3, hm', hmBound, hFS, hIff.mp hClosed⟩

/-- The semigroups counted by Section 6 at positive depth. -/
private abbrev T3Family (g r : ℕ) := {S : AddSubmonoid ℕ // T3Eligible g r S}

private def withTailEquiv {e l : ℕ} {p : AddSubmonoid ℕ → Prop}
    (h : ∀ S, p S → EvenTailAndParity S e l) :
    {S // p S} ≃ {S : {S : AddSubmonoid ℕ // EvenTailAndParity S e l} // p S.val} where
  toFun S := ⟨⟨S.val, h S.val S.property⟩, S.property⟩
  invFun S := ⟨S.val.val, S.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Odd membership shifts by two on the eligible families of adjacent genera. -/
private noncomputable def t3FamilyShift {g j : ℕ} (hBound : 6 * j + 20 ≤ g) :
    T3Family g (g / 2 - 2 - j) ≃ T3Family (g + 1) ((g + 1) / 2 - 2 - j) := by
  have hb : 4 * (j + 1) ≤ 2 * g := by omega
  let left := withTailEquiv (e := 4 * (j + 1)) (l := g)
    (p := T3Eligible g (g / 2 - 2 - j)) (fun _ h => by
      obtain ⟨hEven, hParity⟩ := tail_parity_of_high_t3Depth hBound h.1 h.2.1
      exact ⟨hEven, fun n hn => hParity n (by omega)⟩)
  let right := withTailEquiv (e := 4 * (j + 1)) (l := g + 2)
    (p := T3Eligible (g + 1) ((g + 1) / 2 - 2 - j)) (fun _ h =>
      tail_parity_of_high_t3Depth (by omega : 6 * j + 20 ≤ g + 1) h.1 h.2.1)
  exact left.trans (((oddMembershipShift _ _ hb).subtypeEquiv
    (t3Eligible_shift_iff hBound hb)).trans right.symm)

private theorem mem_of_two_mul_genus_le {S : AddSubmonoid ℕ} {g n : ℕ}
    (hGenus : HasGenus S g) (hn : 2 * g ≤ n) : n ∈ S := by
  obtain ⟨G, hG, hCard⟩ := hGenus
  have hGaps : (gapsUpTo S n).card ≤ g := calc
    (gapsUpTo S n).card ≤ G.card :=
      card_le_card fun x hx => (hG x).mpr (mem_gapsUpTo.mp hx).2
    _ = g := hCard
  exact mem_of_gap_count_le S (a := 0) hGaps (by simpa using hn) (by simp)

private theorem finite_t3Family (g r : ℕ) : Finite (T3Family g r) := by
  classical
  let boundedMembers (S : T3Family g r) : Finset (Fin (2 * g)) := univ.filter fun n => n.val ∈ S.val
  apply Finite.of_injective boundedMembers
  intro S T hST
  apply Subtype.ext
  ext n
  by_cases hn : n < 2 * g
  · have h := Finset.ext_iff.mp hST (⟨n, hn⟩ : Fin (2 * g))
    simpa [boundedMembers] using h
  · exact iff_of_true (mem_of_two_mul_genus_le S.property.1 (Nat.le_of_not_gt hn))
      (mem_of_two_mul_genus_le T.property.1 (Nat.le_of_not_gt hn))

/-- The number of eligible semigroups is the cardinality of their finite family. -/
noncomputable def t3Count (g r : ℕ) : ℕ :=
  letI := finite_t3Family g r
  @Fintype.card (T3Family g r) (Fintype.ofFinite _)

private theorem t3Count_succ_eq {g j : ℕ} (hBound : 6 * j + 20 ≤ g) :
    t3Count g (g / 2 - 2 - j) = t3Count (g + 1) ((g + 1) / 2 - 2 - j) := by
  have leftFinite := finite_t3Family g (g / 2 - 2 - j)
  have rightFinite := finite_t3Family (g + 1) ((g + 1) / 2 - 2 - j)
  exact @Fintype.card_congr _ _ (@Fintype.ofFinite _ leftFinite) (@Fintype.ofFinite _ rightFinite) (t3FamilyShift hBound)

/-- The stabilization part of Question 8.1, with threshold `6 * j + 20`. -/
theorem t3Count_stabilizes (j : ℕ) {g : ℕ} (hBound : 6 * j + 20 ≤ g) :
    t3Count g (g / 2 - 2 - j) =
      t3Count (6 * j + 20) ((6 * j + 20) / 2 - 2 - j) := by
  induction g, hBound using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (t3Count_succ_eq (j := j) hn).symm.trans ih

end D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability
