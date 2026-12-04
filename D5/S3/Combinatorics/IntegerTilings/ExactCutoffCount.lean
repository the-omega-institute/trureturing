/- GID: D5/S3/Combinatorics/IntegerTilings/ExactCutoffCount
   generality: I
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/ExactCutoffCount
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Count all power-of-two tiles of the integers at each natural exponent cutoff. -/
import D5.S3.Combinatorics.IntegerTilings.PowerEven

/-! # Exact cutoff count for integer tiles among powers of two -/

namespace BKT

open Finset ExactSignatureCount
open D5.S3.Combinatorics.IntegerTilings.PowerOfTwoTile (Tiles)
open scoped BigOperators Sym2

private theorem cutoffSignature {σ : Type*} [DecidableEq σ] (labels : ℕ → σ) (n : ℕ) :
    signature (bktLabel labels) (range (n + 1)) = ((range (n + 1)).erase 0).image labels := by
  ext x
  rw [signature]
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, hd⟩ := mem_filter.mp he
      obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp hab
      have hne : a ≠ b := fun h ↦ hd (Sym2.mk_isDiag_iff.mpr h)
      have hdpos := Nat.dist_pos_of_ne hne
      have hdle : Nat.dist a b < n + 1 := by
        have ha' := mem_range.mp ha
        have hb' := mem_range.mp hb
        rw [Nat.dist_eq_max_sub_min]
        omega
      exact mem_image.mpr ⟨Nat.dist a b, mem_erase.mpr ⟨by omega, mem_range.mpr hdle⟩, rfl⟩
  · intro h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    obtain ⟨hd0, hdV⟩ := mem_erase.mp hd
    refine mem_image.mpr ⟨s(0, d), mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mk_mem_sym2_iff.mpr ⟨mem_range.mpr (by omega), hdV⟩
    · exact fun h ↦ hd0 (Sym2.mk_isDiag_iff.mp h).symm
    · change labels (Nat.dist 0 d) = labels d
      rw [Nat.dist_zero_left]

def oddSizes (n : ℕ) : Finset ℕ :=
  (range (n + 2)).filter fun k ↦ 3 ≤ k ∧ k % 2 = 1

private theorem cutoffFormula {σ : ℕ → Type*} [∀ k, DecidableEq (σ k)] (n : ℕ) (labels : ∀ k, ℕ → σ k)
    (P : Finset ℕ → Prop) [DecidablePred P]
    (accept : ∀ k, Finset (σ k) → Prop) [∀ k, DecidablePred (accept k)]
    (small : ∀ E ⊆ range (n + 1), E.card = 1 ∨ E.card = 2 → P E)
    (even : ∀ E ⊆ range (n + 1), 3 ≤ E.card → E.card % 2 = 0 → ¬ P E)
    (correct : ∀ k ∈ oddSizes n, ∀ E ∈ (range (n + 1)).powersetCard k,
      P E ↔ accept k (signature (bktLabel (labels k)) E)) :
    ((((range (n + 1)).powerset.filter fun E ↦ E.Nonempty ∧ P E).card) : ℤ) =
      (n + 1 : ℤ) + ((n + 1).choose 2 : ℤ) +
      ∑ k ∈ oddSizes n, ∑ F ∈ (((range (n + 1)).erase 0).image (labels k)).powerset.filter
        (fun F ↦ F.Nonempty ∧ accept k F),
        multiplicity (bktLabel (labels k)) (range (n + 1)) k F := by
  let V := range (n + 1)
  let T := V.powerset.filter fun E ↦ E.card ∈ oddSizes n ∧ P E
  have hparts : V.powerset.filter (fun E ↦ E.Nonempty ∧ P E) =
      (V.powersetCard 1 ∪ V.powersetCard 2) ∪ T := by
    ext E
    simp only [T, oddSizes, mem_filter, mem_powerset, mem_union, mem_powersetCard, mem_range]
    constructor
    · rintro ⟨hEV, hne, hP⟩
      have hpos := card_pos.mpr hne
      have hle := card_le_card hEV
      rw [card_range] at hle
      by_cases h₁ : E.card = 1
      · exact Or.inl (Or.inl ⟨hEV, h₁⟩)
      by_cases h₂ : E.card = 2
      · exact Or.inl (Or.inr ⟨hEV, h₂⟩)
      have hge : 3 ≤ E.card := by omega
      have hodd : E.card % 2 = 1 := by
        by_contra h
        exact (even E hEV hge (by omega)) hP
      exact Or.inr ⟨hEV, ⟨by omega, hge, hodd⟩, hP⟩
    · rintro ((⟨hEV, h₁⟩ | ⟨hEV, h₂⟩) | ⟨hEV, ⟨_, hge, _⟩, hP⟩)
      · exact ⟨hEV, card_pos.mp (by omega), small E hEV (Or.inl h₁)⟩
      · exact ⟨hEV, card_pos.mp (by omega), small E hEV (Or.inr h₂)⟩
      · exact ⟨hEV, card_pos.mp (by omega), hP⟩
  have hsmall : Disjoint (V.powersetCard 1) (V.powersetCard 2) := by
    refine disjoint_left.mpr fun E h₁ h₂ ↦ ?_
    have hcard₁ := (mem_powersetCard.mp h₁).2
    have hcard₂ := (mem_powersetCard.mp h₂).2
    omega
  have hT : Disjoint (V.powersetCard 1 ∪ V.powersetCard 2) T := by
    refine disjoint_left.mpr fun E hE hET ↦ ?_
    simp only [T, oddSizes, mem_filter, mem_powerset, mem_range] at hET
    simp only [mem_union, mem_powersetCard] at hE
    rcases hE with ⟨_, h₁⟩ | ⟨_, h₂⟩ <;> omega
  have hcorrect k (hk : k ∈ oddSizes n) E (hE : E ∈ V.powersetCard k) :
      P E ↔ (signature (bktLabel (labels k)) E).Nonempty ∧
        accept k (signature (bktLabel (labels k)) E) := by
    rw [correct k hk E hE]
    have hk3 := (mem_filter.mp hk).2.1
    have hcard := (mem_powersetCard.mp hE).2
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp (show 1 < E.card by omega)
    have hsig : (signature (bktLabel (labels k)) E).Nonempty :=
      ⟨_, mem_image.mpr ⟨s(a, b), mem_filter.mpr
        ⟨mk_mem_sym2_iff.mpr ⟨ha, hb⟩, fun h ↦ hab (Sym2.mk_isDiag_iff.mp h)⟩, rfl⟩⟩
    exact (and_iff_right hsig).symm
  have hcount := count_at_cutoff (fun k ↦ bktLabel (labels k)) V (oddSizes n) P
    (fun k F ↦ F.Nonempty ∧ accept k F) hcorrect
  change ((V.powerset.filter (fun E ↦ E.Nonempty ∧ P E)).card : ℤ) = _
  rw [hparts, card_union_of_disjoint hT, card_union_of_disjoint hsmall,
    Nat.cast_add, Nat.cast_add, card_powersetCard, card_powersetCard]
  change _ + (T.card : ℤ) = _
  rw [hcount]
  simp [V, cutoffSignature]


private theorem small_tiles (E : Finset ℕ) (h : E.card = 1 ∨ E.card = 2) :
    Tiles (powers E) := by
  classical
  rcases h with h | h
  · obtain ⟨a, ha⟩ := card_eq_one.mp h
    rw [ha, powers, image_singleton]
    exact tiles_singleton _
  · obtain ⟨a, b, _, hab⟩ := card_eq_two.mp h
    rw [hab, powers, image_insert, image_singleton]
    exact tiles_pair _ _

open Classical in
/-- The finite clique sum counts all nonempty tiling subsets of the powers of
two up to exponent `n`. Its acceptance test is the rank-compressed prefix graph. -/
theorem exact_cutoff_count (n : ℕ) :
    ((((powers (range (n + 1))).powerset.filter fun S ↦ S.Nonempty ∧ Tiles S).card) : ℤ) =
      (n + 1 : ℤ) + ((n + 1).choose 2 : ℤ) +
      ∑ k ∈ oddSizes n, ∑ F ∈ (((range (n + 1)).erase 0).image (powerDepth k)).powerset.filter
        (fun F ↦ F.Nonempty ∧ accepted k F),
        multiplicity (bktLabel (powerDepth k)) (range (n + 1)) k F := by
  classical
  let V := range (n + 1)
  have transfer :
      ((V.powerset.filter fun E ↦ E.Nonempty ∧ Tiles (powers E)).image powers) =
        (powers V).powerset.filter fun S ↦ S.Nonempty ∧ Tiles S := by
    ext S
    simp only [mem_image, mem_filter, mem_powerset]
    refine ⟨?_, ?_⟩
    · rintro ⟨E, ⟨hEV, hne, ht⟩, rfl⟩
      exact ⟨image_subset_image hEV, card_pos.mp (by simpa using card_pos.mpr hne), ht⟩
    · rintro ⟨hSV, hne, ht⟩
      let E := V.filter fun i => power i ∈ S
      have he : powers E = S := by
        ext x
        constructor
        · intro hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
          exact (mem_filter.mp hj).2
        · intro hx
          obtain ⟨j, hj, rfl⟩ := mem_image.mp (hSV hx)
          exact mem_image_of_mem power (mem_filter.mpr ⟨hj, hx⟩)
      refine ⟨E, ⟨filter_subset _ _, ?_, he.symm ▸ ht⟩, he⟩
      apply card_pos.mp
      rw [← powers_card, he]
      exact card_pos.mpr hne
  have inj : Function.Injective powers := by
    intro E F he
    ext i
    constructor <;> intro hi
    · obtain ⟨j, hj, h⟩ := mem_image.mp (he ▸ mem_image_of_mem power hi : power i ∈ powers F)
      exact power_strictMono.injective h ▸ hj
    · obtain ⟨j, hj, h⟩ := mem_image.mp (he.symm ▸ mem_image_of_mem power hi : power i ∈ powers E)
      exact power_strictMono.injective h ▸ hj
  change (((powers V).powerset.filter _).card : ℤ) = _
  rw [← transfer, card_image_of_injective _ inj]
  refine cutoffFormula n powerDepth (fun E ↦ Tiles (powers E)) accepted
    (fun E _ => small_tiles E) (fun E _ => power_tiles_not_even (E := E)) ?_
  intro k hk E hE
  obtain ⟨_, hge, ho⟩ := mem_filter.mp hk
  have he := (mem_powersetCard.mp hE).2
  subst k
  exact power_tiles_iff_accepted (by omega) ho

end BKT
