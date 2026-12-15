/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGTwoNodeOrnaments
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Least common cycle length for every positive cycle count with two attachment nodes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.Classification

/-! The two-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

/-- Feasible common lengths for the unshifted weighted sum with exactly two attachment nodes. -/
def twoNodeLengths (p : ℕ) : Set ℕ :=
  { L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
      (h : WeightedSum.Positions p L → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        WeightedSum.UnshiftedAttachment 2 G g (WeightedSum.cycles p L) h }

private def FitsTwo {m : ℕ} {α : Type*} [Fintype α] (n : ℕ)
    (e : α ≃ Fin m) (w : α → ℤ) : Prop :=
  (∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ n) ∧
    Balanced n e w ∧ (magnitudes w).card = 2

private theorem mem_twoNodeLengths_iff {p L : ℕ} :
    L ∈ twoNodeLengths p ↔
      3 ≤ L ∧ ∃ (n : ℕ) (e : Fin p × Fin L ≃ Fin (p * L)), FitsTwo n e (rowWeight e) := by
  constructor
  · rintro ⟨hL, V, _, G, g, h, hG, hg, ha⟩
    have : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, ha⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    exact ⟨hL, Fintype.card V, e, (cycleLabelAt_iff hL _ e).mp ho⟩
  · rintro ⟨hL, n, e, he⟩
    have : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hl : WeightedSum.CycleLabelAt 2 (Fintype.card (Fin n)) (oneBased e) := by
      rw [Fintype.card_fin]
      exact (cycleLabelAt_iff hL n e).mpr he
    obtain ⟨h, hh⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG (edgeless_ddm n)).mp ⟨_, hl⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, edgeless_ddm n, hh⟩

section LowerBounds

variable {α : Type*} [Fintype α] {m n : ℕ} {e : α ≃ Fin m} {w : α → ℤ}

private theorem magnitude_bounds (h : FitsTwo n e w) {k : ℕ} (hk : k ∈ magnitudes w) :
    0 < k ∧ k ≤ n := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp hk
  exact h.1 v

private theorem two_magnitudes (h : FitsTwo n e w) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≤ n ∧ magnitudes w = {a, b} := by
  obtain ⟨a, b, hab, hs⟩ := card_eq_two.mp h.2.2
  have ha := magnitude_bounds h (show a ∈ magnitudes w by simp [hs])
  have hb := magnitude_bounds h (show b ∈ magnitudes w by simp [hs])
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, ha.1, hlt, hb.2, hs⟩
  · exact ⟨b, a, hb.1, hgt, ha.2, hs.trans (pair_comm _ _)⟩

private theorem no_small_two_groups (h : FitsTwo n e w) (hz : ∑ v, w v = 0)
    (hm : m < 8) : False := by
  obtain ⟨a, b, ha, hab, hb, hs⟩ := two_magnitudes h
  have ha' : a ∈ magnitudes w := by simp [hs]
  have hb' : b ∈ magnitudes w := by simp [hs]
  have hₐ := group_card_ge_three e w h.2.1 ha' ha
  have hᵦ := group_card_ge_three e w h.2.1 hb' (by omega)
  have hcard := card_groups e w
  rw [hs, sum_insert (by simpa using hab.ne), sum_singleton] at hcard
  have h6 : m ≠ 6 := by
    rintro rfl
    obtain ⟨k, hk⟩ := even_label_sum_of_balanced e w (fun v => (h.1 v).1) h.2.1
    omega
  have h7 : m = 7 := by omega
  have signed {k : ℕ} (hk : k ∈ magnitudes w) (hc : (group w k).card = 4) :
      (positive w k).card = 2 ∧ (negative w k).card = 2 := by
    have hpos := magnitude_bounds h hk
    have hsides := sign_cards_pos e w h.2.1 hk
    have hsplit := card_group w hpos.1
    have single {s t : Finset α} (hs : s.card = 1)
        (he : ∑ v ∈ s, label n e v = ∑ v ∈ t, label n e v) : t.card < 3 :=
      one_side_lt_three_of_bound e (by omega) hs he
    have hpn := fun hp => single hp (h.2.1 k hk)
    have hnp := fun hn => single hn (h.2.1 k hk).symm
    omega
  have nonzero {k : ℕ} (hk : k ∈ magnitudes w) (hc : (group w k).card = 3) :
      ∑ v ∈ group w k, w v ≠ 0 := by
    have hpos := magnitude_bounds h hk
    have hsplit := card_group w hpos.1
    rw [sum_weight_group w hpos.1, mul_ne_zero_iff]
    constructor <;> omega
  have hsum := sum_groups w w
  rw [hs, sum_insert (by simpa using hab.ne), sum_singleton, hz] at hsum
  by_cases hₐ4 : (group w a).card = 4
  · obtain ⟨hp, hn⟩ := signed ha' hₐ4
    rw [sum_weight_group w ha, hp, hn] at hsum
    exact nonzero hb' (by omega) (by simpa using hsum)
  · obtain ⟨hp, hn⟩ := signed hb' (by omega)
    rw [sum_weight_group w (show 0 < b by omega), hp, hn] at hsum
    exact nonzero ha' (by omega) (by simpa using hsum)

private theorem int_gap {a b t : ℤ} (h : |t| = a ∨ |t| = b) :
    t = a ∨ t = -a ∨ t = b ∨ t = -b := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [abs_of_nonpos ht] at h
    rcases h with h | h
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

/-- In a triangle with just two allowed magnitudes, the large magnitude
occurs exactly at the midpoint of an arithmetic progression. -/
private theorem triangle_midpoint_aux {a b x y z : ℤ} (ha : 0 < a) (hab : a < b)
    (hx : |z - y| = a ∨ |z - y| = b)
    (hy : |x - z| = a ∨ |x - z| = b)
    (hz : |y - x| = a ∨ |y - x| = b) :
    b = 2 * a ∧
      ((|z - y| = b ∧ |x - z| = a ∧ |y - x| = a ∧ x + y + z = 3 * x ∧ x + a = max y z) ∨
       (|z - y| = a ∧ |x - z| = b ∧ |y - x| = a ∧ x + y + z = 3 * y ∧ y + a = max x z) ∨
       (|z - y| = a ∧ |x - z| = a ∧ |y - x| = b ∧ x + y + z = 3 * z ∧ z + a = max x y)) := by
  rcases int_gap hx with hx | hx | hx | hx <;>
    rcases int_gap hy with hy | hy | hy | hy <;>
    rcases int_gap hz with hz | hz | hz | hz <;>
    first
    | exfalso; omega
    | have ax := congrArg abs hx
      have ay := congrArg abs hy
      have az := congrArg abs hz
      simp only [abs_neg, abs_of_pos ha, abs_of_pos (show 0 < b by omega)] at ax ay az
      omega

private theorem triangle_midpoint {p : ℕ} (e : Fin p × Fin 3 ≃ Fin (p * 3))
    {a b : ℕ} (ha : 0 < a) (hab : a < b) (hs : magnitudes (rowWeight e) = {a, b})
    (r : Fin p) :
    b = 2 * a ∧ ∃ j : Fin 3,
      (∀ i : Fin 3, (r, i) ∈ group (rowWeight e) b ↔ i = j) ∧
      (∑ i : Fin 3, (e (r, i)).val) = 3 * (e (r, j)).val ∧
      (e (r, j)).val + a < p * 3 := by
  let x : ℤ := (e (r, 0)).val
  let y : ℤ := (e (r, 1)).val
  let z : ℤ := (e (r, 2)).val
  have w0 : rowWeight e (r, 0) = z - y := rfl
  have w1 : rowWeight e (r, 1) = x - z := rfl
  have w2 : rowWeight e (r, 2) = y - x := rfl
  have hgap (i : Fin 3) : |rowWeight e (r, i)| = (a : ℤ) ∨
      |rowWeight e (r, i)| = (b : ℤ) := by
    have hmem : (rowWeight e (r, i)).natAbs ∈ magnitudes (rowWeight e) :=
      mem_image.mpr ⟨_, mem_univ _, rfl⟩
    rw [hs, mem_insert, mem_singleton] at hmem
    rw [← Int.natCast_natAbs]
    exact hmem.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)
  have h0 := hgap 0
  have h1 := hgap 1
  have h2 := hgap 2
  rw [w0] at h0
  rw [w1] at h1
  rw [w2] at h2
  obtain ⟨heq, hmid⟩ := triangle_midpoint_aux (by omega) (by omega) h0 h1 h2
  refine ⟨by omega, ?_⟩
  have hm (i : Fin 3) :
      (r, i) ∈ group (rowWeight e) b ↔ |rowWeight e (r, i)| = (b : ℤ) := by
    simp only [group, mem_filter, mem_univ, true_and, ← Int.natCast_natAbs, Int.ofNat_inj]
  have hx := (e (r, 0)).isLt
  have hy := (e (r, 1)).isLt
  have hz := (e (r, 2)).isLt
  have hne : (a : ℤ) ≠ b := by omega
  rw [Fin.sum_univ_three]
  rcases hmid with ⟨h₀, h₁, h₂, hsum, hmax⟩ | ⟨h₀, h₁, h₂, hsum, hmax⟩ | ⟨h₀, h₁, h₂, hsum, hmax⟩
  · refine ⟨0, ?_, by dsimp [x, y, z] at hsum; omega, ?_⟩
    · intro i
      fin_cases i <;> simp [hm, w0, w1, w2, h₀, h₁, h₂, hne]
    · dsimp [x, y, z] at hmax
      omega
  · refine ⟨1, ?_, by dsimp [x, y, z] at hsum; omega, ?_⟩
    · intro i
      fin_cases i <;> simp [hm, w0, w1, w2, h₀, h₁, h₂, hne]
    · dsimp [x, y, z] at hmax
      omega
  · refine ⟨2, ?_, by dsimp [x, y, z] at hsum; omega, ?_⟩
    · intro i
      fin_cases i <;> simp [hm, w0, w1, w2, h₀, h₁, h₂, hne]
    · dsimp [x, y, z] at hmax
      omega

private theorem no_three_triangles (e : Fin 3 × Fin 3 ≃ Fin (3 * 3))
    (h : FitsTwo n e (rowWeight e)) : False := by
  classical
  obtain ⟨a, b, ha, hab, hb, hs⟩ := two_magnitudes h
  have hstep := (triangle_midpoint e ha hab hs 0).1
  choose mid hmid hsum hbound using fun r => (triangle_midpoint e ha hab hs r).2
  have sum_mid (f : Fin 3 × Fin 3 → ℕ) :
      ∑ v ∈ group (rowWeight e) b, f v = ∑ r, f (r, mid r) := by
    rw [group, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro r _
    have hr : ∀ i : Fin 3, (rowWeight e (r, i)).natAbs = b ↔ i = mid r := by
      simpa only [group, mem_filter, mem_univ, true_and] using hmid r
    simp only [hr]
    simp
  have hcard : (group (rowWeight e) b).card = 3 := by
    simpa using sum_mid (fun _ => 1)
  have hrows (r : Fin 3) :
      (∑ i : Fin 3, label n e (r, i)) = 3 * label n e (r, mid r) := by
    have hr := hsum r
    simp only [Fin.sum_univ_three] at hr ⊢
    simp only [label]
    omega
  have htotal := sum_label n e
  have h45 : (∑ i : Fin (3 * 3), (i.val + 1)) = 45 := by decide
  rw [h45, Fintype.sum_prod_type] at htotal
  simp only [hrows, ← Finset.mul_sum] at htotal
  obtain ⟨_, _, v, _, _, hv, _, _, hbal⟩ :=
    triple e (rowWeight e) h.2.1 (show b ∈ magnitudes (rowWeight e) by simp [hs])
      (by omega) hcard
  rw [sum_mid] at hbal
  have hmidv := (hmid v.1 v.2).mp (show (v.1, v.2) ∈ group (rowWeight e) b from hv)
  have hupper : (e v).val + a < 9 := by
    have hv' : v = (v.1, mid v.1) := Prod.ext rfl hmidv
    rw [hv']
    exact hbound v.1
  change (∑ r, label n e (r, mid r)) = 2 * (n + (e v).val + 1) at hbal
  omega

end LowerBounds

section Witnesses

private theorem HasMagnitudes.feasible {n p L : ℕ} {s : Finset ℕ}
    (h : HasMagnitudes n p L s) (hL : 3 ≤ L) (hs : s.card = 2)
    (hn : ∀ k ∈ s, 0 < k ∧ k ≤ n) : L ∈ twoNodeLengths p := by
  obtain ⟨e, hb, he⟩ := h
  apply mem_twoNodeLengths_iff.mpr
  refine ⟨hL, n, e, ?_, hb, ?_⟩
  · intro v
    apply hn
    rw [← he]
    exact mem_image.mpr ⟨v, mem_univ _, rfl⟩
  · rw [he, hs]

private theorem triangle_feasible {n p : ℕ} (hn : 2 ≤ n)
    (h : HasMagnitudes n p 3 {1, 2}) : 3 ∈ twoNodeLengths p :=
  HasMagnitudes.feasible h (by decide) (by decide) (by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    omega)

private theorem triangles_upper {p : ℕ} (hp : 0 < p)
    (h : 4 ∣ p ∨ Odd p ∧ 5 ≤ p) : 3 ∈ twoNodeLengths p := by
  have block (n : ℕ) : HasMagnitudes n 4 3 {1, 2} := by
    let e := table (p := 4) (L := 3) #v[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11] (by decide)
    refine ⟨e, balanced_of_sign_counts (by decide) ?_ n, by decide⟩
    unfold Balanced
    decide
  rcases h with ⟨k, rfl⟩ | ⟨⟨k, hk⟩, hp5⟩
  · have he : 4 * k = 4 + 4 * (k - 1) := by omega
    rw [he]
    exact triangle_feasible (by decide) ((block 2).append_repeat block Subset.rfl (k - 1))
  · by_cases hr : p % 4 = 1
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 5 + 4 * j := ⟨(p - 5) / 4, by omega⟩
      have seed : HasMagnitudes 10 5 3 {1, 2} := by
        let e := table (p := 5) (L := 3) #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 10, 11, 12, 13, 14]
          (by decide)
        refine ⟨e, ?_, by decide⟩
        unfold Balanced
        decide
      exact triangle_feasible (by decide) (seed.append_repeat block Subset.rfl j)
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = 7 + 4 * j := ⟨(p - 7) / 4, by omega⟩
      have seed : HasMagnitudes 25 7 3 {1, 2} := by
        let e := table (p := 7) (L := 3)
          #v[0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide)
        refine ⟨e, ?_, by decide⟩
        unfold Balanced
        decide
      exact triangle_feasible (by decide) (seed.append_repeat block Subset.rfl j)

private theorem quadrilaterals_upper {p : ℕ} (hp : 2 ≤ p) : 4 ∈ twoNodeLengths p := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = 2 + 1 * k := ⟨p - 2, by omega⟩
  have block (n : ℕ) : HasMagnitudes n 1 4 {1} := by
    let e := table (p := 1) (L := 4) #v[0, 2, 1, 3] (by decide)
    refine ⟨e, balanced_of_sign_counts (by decide) ?_ n, by decide⟩
    unfold Balanced
    decide
  exact HasMagnitudes.feasible
    ((quadrilateralTwo_valid 2).append_repeat block (by decide) k)
    (by decide) (by decide) (by decide)

end Witnesses

/-- The minimum for two attachment nodes and every positive cycle count. -/
theorem twoNode_minimum_lengths {p : ℕ} (hp : 0 < p) :
    IsLeast (twoNodeLengths p) (if p = 1 then 8 else if 4 ∣ p ∨ Odd p ∧ 5 ≤ p then 3 else 4) := by
  split
  · rename_i h
    subst p
    have octagon : HasMagnitudes 4 1 8 {2, 4} := by
      let e := table (p := 1) (L := 8) #v[0, 1, 2, 5, 6, 7, 4, 3] (by decide)
      refine ⟨e, ?_, by decide⟩
      unfold Balanced
      decide
    refine ⟨HasMagnitudes.feasible octagon (by decide) (by decide) (by decide), ?_⟩
    intro L hL
    obtain ⟨_, _, e, he⟩ := mem_twoNodeLengths_iff.mp hL
    by_contra! hshort
    exact no_small_two_groups he (rowWeight_sum e) (by omega)
  · rename_i hone
    split
    · rename_i htri
      exact ⟨triangles_upper hp htri, fun _ hL => (mem_twoNodeLengths_iff.mp hL).1⟩
    · rename_i htri
      refine ⟨quadrilaterals_upper (by omega), ?_⟩
      intro L hL
      obtain ⟨hL, n, e, he⟩ := mem_twoNodeLengths_iff.mp hL
      by_contra! hshort
      obtain rfl : L = 3 := by omega
      by_cases hmod : p % 4 = 2
      · exact no_triangles_of_mod_four_two e (fun v => (he.1 v).1) he.2.1 hmod
      · have hnot4 : ¬ 4 ∣ p := fun h4 => htri (Or.inl h4)
        have hodd : Odd p := ⟨p / 2, by omega⟩
        have hlt : p < 5 := by exact lt_of_not_ge (fun h5 => htri (Or.inr ⟨hodd, h5⟩))
        obtain rfl : p = 3 := by
          obtain ⟨k, hk⟩ := hodd
          omega
        exact no_three_triangles e he

/-- The least count of directed pentagons for an ornament with exactly two attachment nodes. -/
theorem twoNode_pentagon_minimum_count :
    IsLeast {p : ℕ | 5 ∈ twoNodeLengths p} 3 := by
  refine ⟨?_, ?_⟩
  · let e := table (p := 3) (L := 5)
      #v[0, 4, 1, 2, 3,  5, 9, 6, 7, 8,  13, 12, 11, 14, 10] (by decide)
    have witness : HasMagnitudes 2 3 5 {1, 2} := by
      refine ⟨e, ?_, by decide⟩
      unfold Balanced
      decide
    exact HasMagnitudes.feasible witness (by decide) (by decide) (by decide)
  · intro p hp
    change 5 ∈ twoNodeLengths p at hp
    obtain ⟨_, n, e, hfit⟩ := mem_twoNodeLengths_iff.mp hp
    by_contra! hsmall
    by_cases h₂ : p = 2
    · subst p
      have hEven := even_label_sum_of_balanced e (rowWeight e) (fun v => (hfit.1 v).1) hfit.2.1
      change Even (10 * n + 55) at hEven
      obtain ⟨k, hk⟩ := hEven
      omega
    · obtain ⟨a, b, ha, hab, _, hs⟩ := two_magnitudes hfit
      have ha' : a ∈ magnitudes (rowWeight e) := by simp [hs]
      have hb' : b ∈ magnitudes (rowWeight e) := by simp [hs]
      have hₐ := group_card_ge_three e (rowWeight e) hfit.2.1 ha' ha
      have hᵦ := group_card_ge_three e (rowWeight e) hfit.2.1 hb' (by omega)
      have hcard := card_groups e (rowWeight e)
      rw [hs, sum_insert (by simpa only [mem_singleton] using hab.ne), sum_singleton] at hcard
      omega

end D5.S3.Combinatorics.EdgeLabeling.DDMOGTwoNodeOrnaments
