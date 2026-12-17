/- GID: D5/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/SerradillaMerineroTriOrdinarizationStability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Stabilization of tri-ordinarization depth counts from genus 6j + 20. -/
import D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStabilityParity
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

open Internal (nongapsUpTo mem_nongapsUpTo parity_of_high_ordinarization)

attribute [local simp] mem_nongapsUpTo

private noncomputable def gapsUpTo (S : AddSubmonoid ℕ) (L : ℕ) : Finset ℕ := by
  classical
  exact (range (L + 1)).filter fun a => a ∉ S

@[simp] private theorem mem_gapsUpTo {S : AddSubmonoid ℕ} {a L : ℕ} :
    a ∈ gapsUpTo S L ↔ a ≤ L ∧ a ∉ S := by
  classical
  simp [gapsUpTo]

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
    (hGenusBound : 6 * h + 12 ≤ g)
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
    (hGenusBound : 6 * h + 12 ≤ g)
    (hDepth : (nongapsUpTo S (g - 2)).card = g / 2 - h) :
    g + 5 ≤ 3 * (nongapsUpTo S g).card := by
  have hPrefix : nongapsUpTo S (g - 2) ⊆ nongapsUpTo S g := by
    intro a ha
    rw [mem_nongapsUpTo] at ha ⊢
    exact ⟨by omega, ha.2⟩
  have hCard := card_le_card hPrefix
  omega

private theorem even_tail_of_question_8_1_depth (S : AddSubmonoid ℕ) {g j : ℕ}
    (hGenusBound : 6 * j + 18 ≤ g)
    (hDepth : (nongapsUpTo S (g - 2)).card = (g / 2 - 2 - j) + 1)
    (hParity : ∀ n, n ≤ g → n ∈ S → 2 ∣ n) :
    (gapsUpTo (half S) (g / 2 - 1)).card = j + 1 ∧
      (∀ v, v ∉ half S → v ≤ g / 2 - 1) ∧
      (∀ n, 4 * (j + 1) ≤ n → 2 ∣ n → n ∈ S) := by
  exact even_tail_of_high_depth S (by omega) (by omega) fun n hn =>
    hParity n (by omega)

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
    (hBound : 6 * j + 18 ≤ g) (hGenus : HasGenus S g)
    (hDepth : t3Depth S g = g / 2 - 2 - j) :
    EvenTailAndParity S (4 * (j + 1)) (g + 1) := by
  obtain ⟨G, hG, hCard⟩ := hGenus
  have hPrefix := t3Depth_add_one S g
  rw [hDepth] at hPrefix
  have hOrd := high_ordinarization_of_high_depth S (h := j + 1) (by omega) (by omega)
  have hParity := parity_of_high_ordinarization S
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

private theorem depth_shift_iff {g j : ℕ} (hBound : 6 * j + 18 ≤ g)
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

private theorem t3Eligible_shift_iff {g j : ℕ} (hBound : 6 * j + 18 ≤ g)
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
private noncomputable def t3FamilyShift {g j : ℕ} (hBound : 6 * j + 18 ≤ g) :
    T3Family g (g / 2 - 2 - j) ≃ T3Family (g + 1) ((g + 1) / 2 - 2 - j) := by
  have hb : 4 * (j + 1) ≤ 2 * g := by omega
  let left := withTailEquiv (e := 4 * (j + 1)) (l := g)
    (p := T3Eligible g (g / 2 - 2 - j)) (fun _ h => by
      obtain ⟨hEven, hParity⟩ := tail_parity_of_high_t3Depth hBound h.1 h.2.1
      exact ⟨hEven, fun n hn => hParity n (by omega)⟩)
  let right := withTailEquiv (e := 4 * (j + 1)) (l := g + 2)
    (p := T3Eligible (g + 1) ((g + 1) / 2 - 2 - j)) (fun _ h =>
      tail_parity_of_high_t3Depth (by omega : 6 * j + 18 ≤ g + 1) h.1 h.2.1)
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

private theorem t3Count_succ_eq {g j : ℕ} (hBound : 6 * j + 18 ≤ g) :
    t3Count g (g / 2 - 2 - j) = t3Count (g + 1) ((g + 1) / 2 - 2 - j) := by
  have leftFinite := finite_t3Family g (g / 2 - 2 - j)
  have rightFinite := finite_t3Family (g + 1) ((g + 1) / 2 - 2 - j)
  exact @Fintype.card_congr _ _ (@Fintype.ofFinite _ leftFinite) (@Fintype.ofFinite _ rightFinite) (t3FamilyShift hBound)

private theorem t3Count_stabilizes_from_eighteen (j : ℕ) {g : ℕ} (hBound : 6 * j + 18 ≤ g) :
    t3Count g (g / 2 - 2 - j) =
      t3Count (6 * j + 18) ((6 * j + 18) / 2 - 2 - j) := by
  induction g, hBound using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (t3Count_succ_eq (j := j) hn).symm.trans ih

/-- The stabilization part of Question 8.1, with threshold `6 * j + 20`. -/
theorem t3Count_stabilizes (j : ℕ) {g : ℕ} (hBound : 6 * j + 20 ≤ g) :
    t3Count g (g / 2 - 2 - j) =
      t3Count (6 * j + 20) ((6 * j + 20) / 2 - 2 - j) := by
  have hg := t3Count_stabilizes_from_eighteen j (g := g) (by omega)
  have hbase := t3Count_stabilizes_from_eighteen j (g := 6 * j + 20) (by omega)
  exact hg.trans hbase.symm

end D5.S3.Arith.NumericalSemigroups.SerradillaMerineroTriOrdinarizationStability
