/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/SmallLeafCases
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling]
   utility: none
   digest: The spanning color-omitting double star exists with one or two leaves per center. -/

module

public import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SixLeafWitness
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-! A degree-counting proof for the first two cases of Khamseh–Safareh, Problem 9.1. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars

open Finset SimpleGraph

namespace ColoringConstraints

theorem mem_neighbors {a : Nat} (χ : Coloring a) (c : Fin 3) (x z : Fin (2 * a + 2)) :
    z ∈ neighbors χ c x ↔ (χ.labelGraph c).Adj x z := by
  simp [neighbors]

abbrev Vertices (a : Nat) := Fin (2 * a + 2)

def Bad {a : Nat} (χ : Coloring a) : Prop :=
  ∀ c x y, ¬ CriterionAt χ c x y

theorem Bad.low_pair {a : Nat} {χ : Coloring a} (h : Bad χ) {c : Fin 3}
    {x y : Vertices a} (hne : x ≠ y)
    (hx : #(neighbors χ c x) ≤ a) (hy : #(neighbors χ c y) ≤ a) :
    y ∈ neighbors χ c x ∨ ∃ z, z ∈ neighbors χ c x ∧ z ∈ neighbors χ c y := by
  classical
  by_contra! hn
  apply h c x y
  exact ⟨hne, fun ha => hn.1 ((mem_neighbors ..).mpr ha), hx, hy,
    Finset.disjoint_left.mpr fun z hzx hzy => hn.2 z hzx hzy⟩

theorem mem_neighbors_comm {a : Nat} {χ : Coloring a} {c : Fin 3}
    {x y : Vertices a} : y ∈ neighbors χ c x ↔ x ∈ neighbors χ c y := by
  simp only [mem_neighbors]
  exact ⟨Adj.symm, Adj.symm⟩

theorem self_not_mem_neighbors {a : Nat} (χ : Coloring a) (c : Fin 3) (x : Vertices a) :
    x ∉ neighbors χ c x := by
  simp [mem_neighbors]

private theorem disjoint_neighbors {a : Nat} (χ : Coloring a) (x : Vertices a)
    {c d : Fin 3} (hne : c ≠ d) :
    Disjoint (neighbors χ c x) (neighbors χ d x) := by
  rw [Finset.disjoint_left]
  intro y hy hz
  have hd := χ.pairwise_disjoint_labelGraph hne
  exact (SimpleGraph.disjoint_left.mp hd) x y ((mem_neighbors ..).mp hy) ((mem_neighbors ..).mp hz)

private theorem neighbors_triple_eq {a : Nat} (χ : Coloring a) (x : Vertices a)
    {c r b : Fin 3} (hcr : c ≠ r) (hcb : c ≠ b) (hrb : r ≠ b) :
    neighbors χ c x ∪ (neighbors χ r x ∪ neighbors χ b x) = univ.erase x := by
  ext y
  simp only [mem_union, mem_erase, mem_univ, and_true]
  constructor
  · rintro (h | h | h) hy <;> subst y <;> exact self_not_mem_neighbors χ _ x h
  · intro hxy
    have hadj : (⨆ k : Fin 3, χ.labelGraph k).Adj x y := by
      rw [χ.iSup_labelGraph, top_adj]
      exact hxy.symm
    obtain ⟨k, hk⟩ := iSup_adj.mp hadj
    have he : k = c ∨ k = r ∨ k = b := by
      by_contra! he
      revert he hcr hcb hrb
      fin_cases k <;> fin_cases c <;> fin_cases r <;> fin_cases b <;> decide
    rcases he with rfl | rfl | rfl
    · exact Or.inl ((mem_neighbors ..).mpr hk)
    · exact Or.inr (Or.inl ((mem_neighbors ..).mpr hk))
    · exact Or.inr (Or.inr ((mem_neighbors ..).mpr hk))

theorem neighbors_sum {a : Nat} (χ : Coloring a) (x : Vertices a)
    {c r b : Fin 3} (hcr : c ≠ r) (hcb : c ≠ b) (hrb : r ≠ b) :
    #(neighbors χ c x) + #(neighbors χ r x) + #(neighbors χ b x) = 2 * a + 1 := by
  have hd := disjoint_neighbors χ x hcr
  have he := disjoint_neighbors χ x hcb
  have hf := disjoint_neighbors χ x hrb
  have h := congrArg Finset.card (neighbors_triple_eq χ x hcr hcb hrb)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hd, he⟩),
    card_union_of_disjoint hf, card_erase_of_mem (mem_univ x)] at h
  simp at h
  omega

private theorem card_within_two_lt {V : Type*} [DecidableEq V] (W : Finset V) (N : V → Finset V)
    (x : V) (hx : x ∈ W) (D : Nat)
    (hbound : ∀ z ∈ W, #(N z ∩ W) ≤ D)
    (hsymm : ∀ {z w}, w ∈ N z → z ∈ N w)
    (hcover : ∀ y ∈ W.erase x, y ∈ N x ∨ ∃ z ∈ W, z ∈ N x ∧ y ∈ N z) :
    #W - 1 ≤ D * D := by
  let A := N x ∩ W
  let B := fun z => (N z ∩ W).erase x
  have hb (z) (hz : z ∈ A) : #(B z) ≤ D - 1 := by
    obtain ⟨hzx, hzW⟩ := mem_inter.mp hz
    have hmem : x ∈ N z ∩ W := mem_inter.mpr ⟨hsymm hzx, hx⟩
    change #((N z ∩ W).erase x) ≤ D - 1
    rw [card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right (hbound z hzW) 1
  have hsub : W.erase x ⊆ A ∪ A.biUnion B := by
    intro y hy
    obtain ⟨hyx, hyW⟩ := mem_erase.mp hy
    rcases hcover y hy with hyN | ⟨z, hzW, hzx, hyz⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hyN, hyW⟩)
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨z, mem_inter.mpr ⟨hzx, hzW⟩, mem_erase.mpr ⟨hyx, mem_inter.mpr ⟨hyz, hyW⟩⟩⟩)
  rw [← card_erase_of_mem hx]
  calc
    #(W.erase x) ≤ #(A ∪ A.biUnion B) := card_le_card hsub
    _ ≤ #A + #(A.biUnion B) := card_union_le _ _
    _ ≤ #A + ∑ z ∈ A, #(B z) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #A + ∑ _ ∈ A, (D - 1) := Nat.add_le_add_left (Finset.sum_le_sum hb) _
    _ = #A + #A * (D - 1) := by simp
    _ ≤ D + D * (D - 1) := Nat.add_le_add (hbound x hx) (Nat.mul_le_mul_right _ (hbound x hx))
    _ = D * D := by cases D <;> simp [Nat.mul_succ, Nat.add_comm]

private theorem Bad.positive_degrees {a : Nat} {χ : Coloring a} (h : Bad χ)
    (hsmall : (a - 2) * (a - 2) < 2 * a) (x : Vertices a) (c : Fin 3) :
    0 < #(neighbors χ c x) := by
  by_contra! hd
  have hzero : neighbors χ c x = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
  have heavy (y : Vertices a) (hyx : y ≠ x) : a < #(neighbors χ c y) := by
    by_contra! hy
    have hh := h.low_pair (c := c) hyx.symm (by omega) hy
    simp [hzero] at hh
  have existsTwo : ∃ r b : Fin 3, c ≠ r ∧ c ≠ b ∧ r ≠ b := by
    fin_cases c <;> decide
  obtain ⟨r₀, b₀, hcr₀, hcb₀, hrb₀⟩ := existsTwo
  have existsBig : ∃ r b : Fin 3, c ≠ r ∧ c ≠ b ∧ r ≠ b ∧
      a < #(neighbors χ r x) ∧ #(neighbors χ b x) ≤ a := by
    have hs := neighbors_sum χ x hcr₀ hcb₀ hrb₀
    rw [hzero, card_empty] at hs
    by_cases hr : a < #(neighbors χ r₀ x)
    · exact ⟨r₀, b₀, hcr₀, hcb₀, hrb₀, hr, by omega⟩
    · exact ⟨b₀, r₀, hcb₀, hcr₀, hrb₀.symm, by omega, by omega⟩
  obtain ⟨r, b, hcr, hcb, hrb, hr, hb⟩ := existsBig
  let W := (univ : Finset (Vertices a)).erase x
  let B := neighbors χ b x
  let R := neighbors χ r x
  change a < #R at hr
  have wiff (y : Vertices a) : y ∈ W ↔ y ≠ x := by simp [W]
  have hsplit : R ∪ B = W := by
    simpa [hzero, R, B, W] using neighbors_triple_eq χ x hcr hcb hrb
  have hBn : B.Nonempty := by
    by_contra! hn
    have hBe := hn
    have hRn : R.Nonempty := card_pos.mp (by omega : 0 < #R)
    obtain ⟨y, hy⟩ := hRn
    have hyW : y ∈ W := hsplit ▸ mem_union_left _ hy
    have hcy := heavy y ((wiff y).mp hyW)
    have hsy := neighbors_sum χ y hcr hcb hrb
    have hby : a < #(neighbors χ b y) := by
      by_contra! hle
      have hh := h.low_pair (c := b) ((wiff y).mp hyW).symm hb hle
      change y ∈ B ∨ (∃ z, z ∈ B ∧ z ∈ neighbors χ b y) at hh
      simp [hBe] at hh
    omega
  have hRn : R.Nonempty := card_pos.mp (by omega : 0 < #R)
  have other_light (y) (hy : y ∈ W) :
      #(neighbors χ r y) ≤ a ∧ #(neighbors χ b y) ≤ a := by
    have hc := heavy y ((wiff y).mp hy)
    have hs := neighbors_sum χ y hcr hcb hrb
    omega
  have bMin (y) (hy : y ∈ W) : 1 ≤ #(neighbors χ b y ∩ W) := by
    have hyx := (wiff _).mp hy
    have hyb := (other_light y hy).2
    rcases mem_union.mp (hsplit.symm ▸ hy) with hyr | hyB
    · have hyNotB : y ∉ B := (Finset.disjoint_left.mp (disjoint_neighbors χ x hrb) hyr)
      rcases h.low_pair hyx.symm hb hyb with hB | ⟨z, hzB, hz⟩
      · exact (hyNotB hB).elim
      · exact card_pos.mpr ⟨z, mem_inter.mpr ⟨hz,
          hsplit ▸ mem_union_right _ hzB⟩⟩
    · obtain ⟨z, hzR⟩ := hRn
      have hzW : z ∈ W := hsplit ▸ mem_union_left _ hzR
      have hne : y ≠ z := fun he =>
        (Finset.disjoint_left.mp (disjoint_neighbors χ x hrb) hzR) (he ▸ hyB)
      rcases h.low_pair hne hyb (other_light z hzW).2 with hadj | ⟨w, hw, hwz⟩
      · exact card_pos.mpr ⟨z, mem_inter.mpr ⟨hadj, hzW⟩⟩
      · have hwx : w ≠ x := by
          intro he
          rw [he] at hwz
          exact (Finset.disjoint_left.mp (disjoint_neighbors χ x hrb) hzR)
            (mem_neighbors_comm.mp hwz)
        exact card_pos.mpr ⟨w, mem_inter.mpr ⟨hw,(wiff _).mpr hwx⟩⟩
  have rMax (y) (hy : y ∈ W) : #(neighbors χ r y ∩ W) ≤ a - 2 := by
    have hcy := heavy y ((wiff y).mp hy)
    have hcx : x ∉ neighbors χ c y := by
      intro hm
      have hn := mem_neighbors_comm.mp hm
      simp [hzero] at hn
    let C := neighbors χ c y
    let RR := neighbors χ r y ∩ W
    let BB := neighbors χ b y ∩ W
    have hC : C ⊆ W.erase y := by
      intro z hz
      refine mem_erase.mpr ⟨?_,
        (wiff z).mpr (fun he => hcx (he ▸ hz))⟩
      intro he
      exact self_not_mem_neighbors χ c y (by simpa only [he, C] using hz)
    have subother (k : Fin 3) : neighbors χ k y ∩ W ⊆ W.erase y := by
      intro z hz
      obtain ⟨hzk, hzW⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨fun he => self_not_mem_neighbors χ k y (by simpa only [he] using hzk), hzW⟩
    have hd (k l : Fin 3) (hne : k ≠ l) (S T : Finset (Vertices a))
        (hS : S ⊆ neighbors χ k y) (hT : T ⊆ neighbors χ l y) : Disjoint S T :=
      (disjoint_neighbors χ y hne).mono hS hT
    have hi := hd r b hrb RR BB inter_subset_left inter_subset_left
    have hj := disjoint_union_right.mpr
      ⟨hd c r hcr C RR Subset.rfl inter_subset_left,
       hd c b hcb C BB Subset.rfl inter_subset_left⟩
    have hcnt : #(C ∪ (RR ∪ BB)) ≤ #(W.erase y) :=
      card_le_card (union_subset hC (union_subset (subother r) (subother b)))
    rw [card_union_of_disjoint hj, card_union_of_disjoint hi,
      card_erase_of_mem hy] at hcnt
    have hwcard : #W = 2 * a + 1 := by
      simp [W]
    have hbm := bMin y hy
    change 1 ≤ #BB at hbm
    change a < #C at hcy
    change #RR ≤ a - 2
    omega
  obtain ⟨y, hyB⟩ := hBn
  have hyW : y ∈ W := hsplit ▸ mem_union_right _ hyB
  exact False.elim (by
    have hbound := card_within_two_lt W (neighbors χ r) y hyW (a - 2) rMax
      (fun hz => mem_neighbors_comm.mp hz) (by
        intro z hz
        obtain ⟨hzy, hzW⟩ := mem_erase.mp hz
        rcases h.low_pair hzy.symm (other_light y hyW).1 (other_light z hzW).1 with
          hadj | ⟨w, hwy, hwz⟩
        · exact Or.inl hadj
        · have hwx : w ≠ x := by
            intro he
            rw [he] at hwy
            exact (Finset.disjoint_left.mp (disjoint_neighbors χ x hrb)
              (mem_neighbors_comm.mp hwy)) hyB
          exact Or.inr ⟨w,(wiff _).mpr hwx, hwy, mem_neighbors_comm.mp hwz⟩)
    have hwcard : #W = 2 * a + 1 := by
      simp [W]
    omega)

theorem Bad.of_no_spanning_copy {a : Nat} {χ : Coloring a}
    (h : ¬ HasSpanningCopy χ) : Bad χ := by
  intro c x y hxy
  apply h
  apply (hasSpanningCopy_iff_criterion χ).mpr
  exact decide_eq_true ⟨c, x, y, hxy⟩

end ColoringConstraints

open ColoringConstraints

/-- With one leaf per center, the four-vertex host always contains a color-omitting path. -/
theorem has_spanning_copy_one (χ : Coloring 1) :
    ∃ (c : Fin 3) (f : DoubleStarVertices 1 ≃ Vertices 1),
      (doubleStar 1).map f.toEmbedding ≤ (χ.labelGraph c)ᶜ := by
  change HasSpanningCopy χ
  by_contra h
  have bad := Bad.of_no_spanning_copy h
  have degree_one (x : Vertices 1) : #(neighbors χ 0 x) = 1 := by
    have sum := neighbors_sum χ x (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    have pos0 := bad.positive_degrees (by decide) x 0
    have pos1 := bad.positive_degrees (by decide) x 1
    have pos2 := bad.positive_degrees (by decide) x 2
    omega
  let x : Vertices 1 := 0
  obtain ⟨w, hw⟩ := card_pos.mp (by rw [degree_one]; decide : 0 < #(neighbors χ 0 x))
  have single : neighbors χ 0 x = {w} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by simp [degree_one])).symm
  have single' : neighbors χ 0 w = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_neighbors_comm.mp hw))
      (by simp [degree_one])).symm
  have rest : ((univ : Finset (Vertices 1)).erase x).erase w |>.Nonempty := by
    apply card_pos.mp
    rw [card_erase_eq_ite]
    split <;> simp
  obtain ⟨y, hy⟩ := rest
  have hyw := (mem_erase.mp hy).1
  have hyx := (mem_erase.mp (mem_erase.mp hy).2).1
  rcases bad.low_pair (c := 0) hyx.symm (degree_one x).le (degree_one y).le with
    adj | ⟨z, hz, hzy⟩
  · exact hyw (by simpa [single] using adj)
  · have zw : z = w := by simpa [single] using hz
    have yw : y ∈ neighbors χ 0 w := mem_neighbors_comm.mp (zw ▸ hzy)
    exact hyx (by simpa [single'] using yw)

private abbrev Vertex := Vertices 2
private def light (χ : Coloring 2) (c : Fin 3) : Finset Vertex :=
  univ.filter fun x => #(neighbors χ c x) ≤ 2
private def high (χ : Coloring 2) (c : Fin 3) : Finset Vertex :=
  univ.filter fun x => 2 < #(neighbors χ c x)

private theorem other_color (c d : Fin 3) (hcd : c ≠ d) :
    ∃ e : Fin 3, c ≠ e ∧ d ≠ e := by
  revert hcd
  fin_cases c <;> fin_cases d <;> decide

private theorem three_high {χ : Coloring 2} (h : Bad χ) (c : Fin 3) (x : Vertex)
    (hx : #(neighbors χ c x) = 1) : 3 ≤ #(high χ c) := by
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #(neighbors χ c x))
  have hsingle : neighbors χ c x = {w} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by simp [hx])).symm
  have hlight : light χ c ⊆ insert w (neighbors χ c w) := by
    intro y hy
    by_cases hwy : w = y
    · exact mem_insert.mpr (Or.inl hwy.symm)
    refine mem_insert.mpr (Or.inr ?_)
    by_cases hxy : x = y
    · exact hxy ▸ mem_neighbors_comm.mp hw
    rcases h.low_pair (c := c) hxy (by omega) (mem_filter.mp hy).2 with ha | ⟨z, hz, hzy⟩
    · exact (hwy (by simpa [hsingle, eq_comm] using ha)).elim
    · have hzw : z = w := by simpa [hsingle] using hz
      exact hzw ▸ mem_neighbors_comm.mp hzy
  have hcap : #(light χ c) ≤ 3 := by
    by_cases hwl : #(neighbors χ c w) ≤ 2
    · exact (card_le_card hlight).trans (by
        have hi := card_insert_le w (neighbors χ c w)
        omega)
    · have hsub : light χ c ⊆ neighbors χ c w := by
        intro y hy
        rcases mem_insert.mp (hlight hy) with rfl | hn
        · exact (hwl (mem_filter.mp hy).2).elim
        · exact hn
      apply (card_le_card hsub).trans
      have hall : ∀ k : Fin 3, k ≠ k + 1 := by decide
      have hn := hall c
      obtain ⟨e, hce, hde⟩ := other_color c (c + 1) hn
      have hs := neighbors_sum χ w hn hce hde
      have hd := h.positive_degrees (by decide) w (c + 1)
      have he := h.positive_degrees (by decide) w e
      omega
  have hsum : #(light χ c) + #(high χ c) = 6 := by
    simpa [light, high, Nat.not_le] using
      card_filter_add_card_filter_not (s := (univ : Finset Vertex))
        (p := fun x => #(neighbors χ c x) ≤ 2)
  omega

private theorem every_color_has_leaf {χ : Coloring 2} (h : Bad χ) :
    ∀ c : Fin 3, ∃ x : Vertex, #(neighbors χ c x) = 1 := by
  have hor : ∃ c : Fin 3, #(neighbors χ c 0) = 1 := by
    by_contra! hn
    have hs := neighbors_sum χ 0 (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    have h0 := h.positive_degrees (by decide) 0 0
    have h1 := h.positive_degrees (by decide) 0 1
    have h2 := h.positive_degrees (by decide) 0 2
    have h0' := hn 0
    have h1' := hn 1
    have h2' := hn 2
    omega
  obtain ⟨c, hc⟩ := hor
  have hcount := three_high h c 0 hc
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #(high χ c))
  have hwc : 2 < #(neighbors χ c w) := (mem_filter.mp hw).2
  intro d
  by_cases hcd : c = d
  · exact ⟨0, hcd ▸ hc⟩
  · obtain ⟨e, hce, hde⟩ := other_color c d hcd
    have hs := neighbors_sum χ w hcd hce hde
    have hd := h.positive_degrees (by decide) w d
    have he := h.positive_degrees (by decide) w e
    exact ⟨w, by omega⟩

/-- With two leaves per center, every three-coloring of the six-vertex host has a copy. -/
theorem has_spanning_copy_two (χ : Coloring 2) :
    ∃ (c : Fin 3) (f : DoubleStarVertices 2 ≃ Vertices 2),
      (doubleStar 2).map f.toEmbedding ≤ (χ.labelGraph c)ᶜ := by
  change HasSpanningCopy χ
  by_contra h
  have hb := Bad.of_no_spanning_copy h
  have hh (c : Fin 3) : 3 ≤ #(high χ c) := by
    obtain ⟨x, hx⟩ := every_color_has_leaf hb c
    exact three_high hb c x hx
  have disj (c d : Fin 3) (hcd : c ≠ d) : Disjoint (high χ c) (high χ d) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨e, hce, hde⟩ := other_color c d hcd
    have hs := neighbors_sum χ x hcd hce hde
    have hc : 2 < #(neighbors χ c x) := (mem_filter.mp hx).2
    have hd : 2 < #(neighbors χ d x) := (mem_filter.mp hy).2
    omega
  have hc := card_le_univ (high χ 0 ∪ (high χ 1 ∪ high χ 2))
  have h01 := disj 0 1 (by decide)
  have h02 := disj 0 2 (by decide)
  have h12 := disj 1 2 (by decide)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨h01, h02⟩),
    card_union_of_disjoint h12] at hc
  have h0 := hh 0
  have h1 := hh 1
  have h2 := hh 2
  simp at hc
  omega

end D5.S3.Combinatorics.Graph.BalancedDoubleStars
