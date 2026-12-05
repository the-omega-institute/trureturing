/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFourNodeOneCycle
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Length restrictions and length-sixteen attainment for a single cycle with four attachments. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle.OddSearch.Certificate13
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.OrnamentBlocks

/-! Lower bounds for one directed cycle with four attachment nodes in Question 1.10
of Aceska, Lort, Ripperger and Wilcher (arXiv:2611.10196v1). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle

open DDMOGThreeNodeOrnaments
open AceskaLortRippergerSparsest14

private theorem triple_offsets {α : Type*} [Fintype α] {m n k : ℕ}
    (e : α ≃ Fin m) (w : α → ℤ) (bal : Balanced n e w)
    (hk : k ∈ magnitudes w) (pos : 0 < k) (size : (group w k).card = 3) :
    ∃ a ∈ group w k, ∃ b ∈ group w k, a ≠ b ∧
      n + (e a).val + 1 + ((e b).val + 1) ≤ m := by
  obtain ⟨a, b, c, ha, hb, _, hab, he, _⟩ := triple e w bal hk pos size
  have hc := (e c).isLt
  exact ⟨a, ha, b, hb, hab, by simp only [label] at he; omega⟩

private theorem thirteen_base_bound {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 13) (w : α → ℤ) (bal : Balanced n e w)
    (four : (magnitudes w).card = 4) (pos : ∀ k ∈ magnitudes w, 0 < k)
    (sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card) : n ≤ 6 := by
  classical
  by_contra! hn
  -- Each three-element group contributes two distinct offsets in 1 through 5.
  let small (v : α) : ℕ := if (e v).val < 5 then 1 else 0
  have total : ∑ v, small v = 5 := by
    calc
      _ = ∑ i : Fin 13, (if i.val < 5 then 1 else 0 : ℕ) :=
        e.sum_comp (fun i : Fin 13 => if i.val < 5 then 1 else 0)
      _ = 5 := by decide
  have perGroup (k : ℕ) (hk : k ∈ magnitudes w) :
      8 ≤ 2 * (group w k).card + ∑ v ∈ group w k, small v := by
    have lower := sizes k hk
    by_cases h3 : (group w k).card = 3
    · obtain ⟨a, ha, b, hb, hab, hpair⟩ := triple_offsets e w bal hk (pos k hk) h3
      have hsub : {a, b} ⊆ group w k := by simp [insert_subset, ha, hb]
      have hsum := sum_le_sum_of_subset (f := small) hsub
      have hsa : small a = 1 := ite_eq_left (by omega)
      have hsb : small b = 1 := ite_eq_left (by omega)
      simp only [sum_insert (show a ∉ ({b} : Finset α) by simpa using hab),
        sum_singleton, hsa, hsb] at hsum
      omega
    · omega
  have hsum := sum_le_sum perGroup
  rw [sum_add_distrib, ← mul_sum, card_groups e w, sum_groups w small, total] at hsum
  simp [four] at hsum

private theorem fifteen_base_bound {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 15) (w : α → ℤ) (bal : Balanced n e w)
    (four : (magnitudes w).card = 4) (pos : ∀ k ∈ magnitudes w, 0 < k)
    (sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card) : n ≤ 12 := by
  have existsTriple : ∃ k ∈ magnitudes w, (group w k).card = 3 := by
    by_contra! h
    have hsum := sum_le_sum (s := magnitudes w)
      (g := fun k => (group w k).card) (f := fun _ => 4)
      (fun k hk => show 4 ≤ (group w k).card by have := sizes k hk; have := h k hk; omega)
    rw [card_groups e w] at hsum
    simp [four] at hsum
  obtain ⟨k, hk, h3⟩ := existsTriple
  obtain ⟨a, _, b, _, hab, hpair⟩ := triple_offsets e w bal hk (pos k hk) h3
  have hd : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
  omega

/-- Four balanced magnitude groups require at least thirteen vertices. Below sixteen,
only length thirteen over order five or length fifteen over even orders four through
twelve can occur. The statement applies independently of the cyclic order. -/
theorem fourGroup_length_cases {α : Type*} [Fintype α] {m n : ℕ}
    (e : α ≃ Fin m) (w : α → ℤ) (bal : Balanced n e w)
    (fits : ∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ n)
    (four : (magnitudes w).card = 4) :
    4 ≤ n ∧ (16 ≤ m ∨ (m = 13 ∧ n = 5) ∨ (m = 15 ∧ n ≤ 12 ∧ Even n)) := by
  have bounds : ∀ k ∈ magnitudes w, 0 < k ∧ k ≤ n := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact fits v
  have subset : magnitudes w ⊆ Icc 1 n := fun k hk => mem_Icc.mpr (bounds k hk)
  have hn : 4 ≤ n := by simpa [four] using card_le_card subset
  have pos : ∀ k ∈ magnitudes w, 0 < k := fun k hk => (bounds k hk).1
  have sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card :=
    fun k hk => group_card_ge_three e w bal hk (pos k hk)
  have hsum := sum_le_sum sizes
  rw [card_groups e w] at hsum
  simp [four] at hsum
  have hm₁₂ : m ≠ 12 := by
    rintro rfl
    exact DDMOGFourNodeOrnaments.twelve_impossible e w hn bal four pos sizes
  have parity := even_label_sum_of_balanced e w (fun v => (fits v).1) bal
  refine ⟨hn, ?_⟩
  by_cases hm : 16 ≤ m
  · exact Or.inl hm
  have choices : m = 13 ∨ m = 14 ∨ m = 15 := by omega
  rcases choices with rfl | rfl | rfl
  · right; left
    have upper := thirteen_base_bound e w bal four pos sizes
    obtain ⟨t, ht⟩ := parity
    exact ⟨rfl, by omega⟩
  · obtain ⟨t, ht⟩ := parity
    omega
  · right; right
    refine ⟨rfl, fifteen_base_bound e w bal four pos sizes, ?_⟩
    obtain ⟨t, ht⟩ := parity
    exact ⟨n / 2, by omega⟩

private theorem fifteen_base_bound_of_weight_sum {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 15) (w : α → ℤ) (bal : Balanced n e w)
    (four : (magnitudes w).card = 4) (pos : ∀ k ∈ magnitudes w, 0 < k)
    (sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card) (zero : ∑ v, w v = 0) :
    n ≤ 9 := by
  classical
  by_contra! hn
  have existsTriple : ∃ k ∈ magnitudes w, (group w k).card = 3 := by
    by_contra! h
    have hsum := sum_le_sum (s := magnitudes w)
      (g := fun k => (group w k).card) (f := fun _ => 4)
      (fun k hk => show 4 ≤ (group w k).card by have := sizes k hk; have := h k hk; omega)
    rw [card_groups e w] at hsum
    simp [four] at hsum
  obtain ⟨k, hk, h3⟩ := existsTriple
  have unique (j : ℕ) (hj : j ∈ magnitudes w) (hj3 : (group w j).card = 3) : j = k := by
    by_contra hne
    obtain ⟨a, b, c, ha, hb, hc, hab, habc, _⟩ := triple e w bal hk (pos k hk) h3
    obtain ⟨d, f, g, hd, hf, hg, hdf, hdfg, _⟩ := triple e w bal hj (pos j hj) hj3
    have cross {x y : α} (hx : x ∈ group w k) (hy : y ∈ group w j) :
        (e x).val ≠ (e y).val := by
      intro he
      have hxy := e.injective (Fin.ext he)
      exact hne ((mem_filter.mp hy).2.symm.trans (hxy ▸ (mem_filter.mp hx).2))
    have dab : (e a).val ≠ (e b).val := fun h => hab (e.injective (Fin.ext h))
    have ddf : (e d).val ≠ (e f).val := fun h => hdf (e.injective (Fin.ext h))
    have hlow : 6 ≤ (e a).val + (e b).val + (e d).val + (e f).val := by
      have := cross ha hd
      have := cross ha hf
      have := cross hb hd
      have := cross hb hf
      omega
    have hhigh : (e c).val + (e g).val ≤ 27 := by
      have := (e c).isLt
      have := (e g).isLt
      have := cross hc hg
      omega
    simp only [label] at habc hdfg
    omega
  have sumOthers : (∑ j ∈ (magnitudes w).erase k, (group w j).card) = 12 := by
    have hs := card_groups e w
    rw [← sum_erase_add _ _ hk, h3] at hs
    omega
  have otherFour (j : ℕ) (hj : j ∈ (magnitudes w).erase k) : (group w j).card = 4 := by
    have larger (i : ℕ) (hi : i ∈ (magnitudes w).erase k) : 4 ≤ (group w i).card := by
      have h := sizes i (mem_of_mem_erase hi)
      have hne := (mem_erase.mp hi).1
      by_contra! less
      exact hne (unique i (mem_of_mem_erase hi) (by omega))
    have hl := sum_le_sum (s := ((magnitudes w).erase k).erase j)
      (f := fun _ => 4) fun i hi => larger i (mem_of_mem_erase hi)
    rw [← sum_erase_add _ _ hj] at sumOthers
    simp [card_erase_of_mem hj, card_erase_of_mem hk, four] at hl
    have := larger j hj
    omega
  have otherZero (j : ℕ) (hj : j ∈ (magnitudes w).erase k) :
      (∑ v ∈ group w j, w v) = 0 := by
    have hj' := mem_of_mem_erase hj
    have hpos := pos j hj'
    have ⟨hp, hq⟩ := sign_cards_pos e w bal hj'
    have split := card_group w hpos
    rw [otherFour j hj] at split
    have hp' : (positive w j).card ≠ 1 := by
      intro one
      have := one_side_lt_three_of_bound e (by omega) one (bal j hj')
      omega
    have hq' : (negative w j).card ≠ 1 := by
      intro one
      have := one_side_lt_three_of_bound e (by omega) one (bal j hj').symm
      omega
    have eq : (positive w j).card = (negative w j).card := by omega
    rw [sum_weight_group w hpos, eq, sub_self, zero_mul]
  have hkzero : (∑ v ∈ group w k, w v) = 0 := by
    rw [← sum_groups w w, ← sum_erase_add _ _ hk, sum_eq_zero otherZero, zero_add] at zero
    exact zero
  have ⟨hp, hq⟩ := sign_cards_pos e w bal hk
  have split := card_group w (pos k hk)
  rw [h3] at split
  rw [sum_weight_group w (pos k hk), mul_eq_zero] at hkzero
  rcases hkzero with hz | hz
  · omega
  · have := pos k hk
    omega

/-- The length and base-order restrictions for an unshifted attachment of a single
directed cycle at exactly four vertices of a finite labeled oriented DDM base. -/
theorem oneCycle_fourNode_length_cases {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
    {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (h : ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 L) h) :
    4 ≤ Fintype.card V ∧
      (16 ≤ L ∨ (L = 13 ∧ Fintype.card V = 5) ∨
        (L = 15 ∧ Fintype.card V ≤ 12 ∧ Even (Fintype.card V))) := by
  obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr h
  obtain ⟨e, rfl⟩ := exists_oneBased ho.1
  obtain ⟨fits, bal, four⟩ := (cycleLabelAt_iff hL _ e).mp ho
  simpa only [Nat.one_mul] using fourGroup_length_cases e (rowWeight e) bal fits four

private theorem cycle_checker {L n : ℕ} (hL : 3 ≤ L)
    (offset : Fin 1 × Fin L ≃ Fin (1 * L))
    (fits : ∀ v, 0 < (rowWeight offset v).natAbs ∧ (rowWeight offset v).natAbs ≤ n)
    (bal : Balanced n offset (rowWeight offset))
    (four : (magnitudes (rowWeight offset)).card = 4) :
    OddSearch.hasWitness n L = true := by
  let t : Fin L ≃ Fin 1 × Fin L := {
    toFun := fun i => (0, i)
    invFun := Prod.snd
    left_inv := fun _ => rfl
    right_inv := fun v => Prod.ext (Subsingleton.elim _ _) rfl }
  let e : Fin L ≃ Fin L := (t.trans offset).trans (finCongr (Nat.one_mul L))
  have hw (i : Fin L) : cycleWeight e i = rowWeight offset (t i) := rfl
  have hm : magnitudes (cycleWeight e) = magnitudes (rowWeight offset) := by
    ext k
    simp only [magnitudes, mem_image, mem_univ, true_and, hw]
    exact ⟨fun ⟨i, hi⟩ => ⟨t i, hi⟩,
      fun ⟨v, hv⟩ => ⟨t.symm v, by simpa only [Equiv.apply_symm_apply] using hv⟩⟩
  apply OddSearch.hasWitness_of_cycle hL e
    (fun i => by simpa only [hw i] using fits (t i)) ?_ (hm.symm ▸ four)
  intro k hk
  have transfer (z : ℤ) :
      (∑ i : Fin L, if cycleWeight e i = z then label n e i else 0) =
        ∑ v : Fin 1 × Fin L, if rowWeight offset v = z then label n offset v else 0 :=
    t.sum_comp (fun v => if rowWeight offset v = z then label n offset v else 0)
  simpa only [positive, negative, sum_filter, transfer] using bal k (hm ▸ hk)

/-- A single directed cycle attaching at four distinct vertices of a finite
labeled oriented DDM base has length at least fifteen. At length fifteen the
base order is one of four, six and eight. -/
theorem oneCycle_fourNode_length_ge_fifteen {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
    {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (h : ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 L) h) :
    4 ≤ Fintype.card V ∧
      (16 ≤ L ∨ (L = 15 ∧ Fintype.card V ≤ 8 ∧ Even (Fintype.card V))) := by
  obtain ⟨hn, large | ⟨rfl, hn₅⟩ | fifteen⟩ :=
    oneCycle_fourNode_length_cases hG hg hL h
  · exact ⟨hn, Or.inl large⟩
  · obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr h
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, four⟩ := (cycleLabelAt_iff hL _ e).mp ho
    have found := cycle_checker hL e fits bal four
    rw [hn₅, OddSearch.check13_5] at found
    exact Bool.noConfusion found
  · obtain ⟨rfl, _, even⟩ := fifteen
    obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr h
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    obtain ⟨fits, bal, four⟩ := (cycleLabelAt_iff hL _ e).mp ho
    let w := rowWeight e
    have pos : ∀ k ∈ magnitudes w, 0 < k := by
      intro k hk
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact (fits v).1
    have upper := fifteen_base_bound_of_weight_sum e w bal four pos
      (fun k hk => group_card_ge_three e w bal hk (pos k hk)) (rowWeight_sum e)
    have ⟨t, ht⟩ := even
    exact ⟨hn, Or.inr ⟨rfl, by omega, even⟩⟩

#print axioms oneCycle_fourNode_length_ge_fifteen

/-- The same directed sixteen-cycle attaches at four vertices of every oriented
DDM base of order four with its specified consecutive labeling. -/
theorem oneCycle_fourNode_attains_sixteen {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g)
    (hn : Fintype.card V = 4) :
    ∃ h, WeightedSum.UnshiftedAttachment 4 G g (WeightedSum.cycles 1 16) h := by
  apply (WeightedSum.exists_cycleLabelAt_iff_attachment (L := 16) (by decide) hG hg).mp
  rw [hn]
  let e := OrnamentBlocks.table (p := 1) (L := 16)
    #v[0, 13, 1, 14, 4, 11, 3, 15, 5, 12, 7, 10, 6, 8, 2, 9] (by decide)
  have support : magnitudes (rowWeight e) = {1, 2, 3, 4} := by decide
  refine ⟨oneBased e, (cycleLabelAt_iff (by decide) 4 e).mpr ⟨by decide, ?_, ?_⟩⟩
  · let sums : Fin 4 → ℕ := ![31, 37, 19, 13]
    have signSums : ∀ i : Fin 4,
        (∑ v ∈ positive (rowWeight e) (i.val + 1), label 4 e v) = sums i ∧
        (∑ v ∈ negative (rowWeight e) (i.val + 1), label 4 e v) = sums i := by decide
    intro k hk
    rw [support] at hk
    simp only [mem_insert, mem_singleton] at hk
    let i : Fin 4 := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    have hs := signSums i
    rw [hi] at hs
    exact hs.1.trans hs.2.symm
  · rw [support]
    decide

#print axioms oneCycle_fourNode_attains_sixteen

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle
