import D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOrnaments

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

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFourNodeOneCycle
