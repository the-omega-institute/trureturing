/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafNormalization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeafNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Order.PiLex]
   utility: none
   digest: Normalize avoiding colorings on twelve vertices by degree and edge order. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
import Mathlib.Order.Interval.Finset.Fin

/-! Root a coloring at a vertex realizing the two smallest degrees in lexicographic order.
Minimizing its edge string among colorings with the same root data orders the root row
and the rows of vertices with a common root color. -/

set_option autoImplicit false
set_option maxRecDepth 2048

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

open Finset ColoringConstraints ColoringCertificates

abbrev V := Vertices 5

def LowerBound (χ : Coloring 5) (r s : Nat) : Prop :=
  (∀ x c, r ≤ degree χ x c) ∧
  (∀ x c d, c ≠ d → r < degree χ x c ∨ s ≤ degree χ x d)

theorem LowerBound.rename {χ : Coloring 5} {r s : Nat} (h : LowerBound χ r s)
    (σ : Equiv.Perm V) (τ : Equiv.Perm C) : LowerBound (rename χ σ τ) r s := by
  exact ⟨fun x c => (rename_degree ..).symm ▸ h.1 (σ x) (τ c),
    fun x c d hcd => by
      simp only [rename_degree]
      exact h.2 _ _ _ (τ.injective.ne hcd)⟩

theorem color_perm_exists {c d e : C} (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∃ τ : Equiv.Perm C, τ 0 = c ∧ τ 1 = d ∧ τ 2 = e := by
  classical
  let f : C → C := fun x => if x = 0 then c else if x = 1 then d else e
  have hf : Function.Injective f := by
    intro x y h
    fin_cases x <;> fin_cases y <;>
      simp_all [f, show (1 : C) ≠ 0 by decide, show (2 : C) ≠ 0 by decide,
        show (2 : C) ≠ 1 by decide]
  exact ⟨Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩,rfl,rfl,rfl⟩

theorem Bad.ordered_degree_partition {χ : Coloring 5} (h : Bad χ) :
    ∃ r s t : Nat, 1 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ r+s+t = 11 ∧
      ∃ χ' : Coloring 5, Bad χ' ∧ (degree χ' 0 0 = r) ∧
      (degree χ' 0 1 = s) ∧ (degree χ' 0 2 = t) ∧ LowerBound χ' r s := by
  classical
  let er : ∃ i : Nat, ∃ x c, degree χ x c = i := ⟨_,0,0,rfl⟩
  let r := Nat.find er
  obtain ⟨x₀,c₀,hr⟩ := Nat.find_spec er
  change degree χ x₀ c₀ = r at hr
  have rmin (x : V) (c : C) : r ≤ degree χ x c := Nat.find_min' er ⟨x,c,rfl⟩
  have hrpos : 1 ≤ r := by
    rw [← hr]
    exact h.positive_degrees (by decide) x₀ c₀
  let es : ∃ i : Nat, ∃ x c d, c ≠ d ∧ degree χ x c = r ∧ degree χ x d = i := by
    let d : C := c₀ + 1
    have hne : c₀ ≠ d := by revert d; fin_cases c₀ <;> decide
    exact ⟨_,x₀,c₀,d,hne,hr,rfl⟩
  let s := Nat.find es
  obtain ⟨x,c,d,hcd,hxc,hxd⟩ := Nat.find_spec es
  change degree χ x d = s at hxd
  have smin (x : V) (c d : C) (hne : c ≠ d) (hr : degree χ x c = r) :
      s ≤ degree χ x d := Nat.find_min' es ⟨x,c,d,hne,hr,rfl⟩
  have ethird : ∃ e : C, c ≠ e ∧ d ≠ e := by
    revert hcd
    fin_cases c <;> fin_cases d <;> decide
  obtain ⟨e,hce,hde⟩ := ethird
  let t := degree χ x e
  have hs : r ≤ s := hxd ▸ rmin x d
  have ht : s ≤ t := smin x c e hce hxc
  have hsum : r+s+t = 11 := by
    have hh := neighbors_sum χ x hcd hce hde
    change degree χ x c + degree χ x d + t = 11 at hh
    simpa [hxc,hxd] using hh
  have hbound : LowerBound χ r s := ⟨rmin,fun y i j hne => by
    by_cases hh : r < degree χ y i
    · exact Or.inl hh
    · exact Or.inr (smin y i j hne (by have hm := rmin y i; omega))⟩
  obtain ⟨τ,hτ0,hτ1,hτ2⟩ := color_perm_exists hcd hce hde
  let σ : Equiv.Perm V := Equiv.swap 0 x
  have hσ : σ 0 = x := Equiv.swap_apply_left 0 x
  refine ⟨r,s,t,hrpos,hs,ht,hsum,rename χ σ τ,bad_rename h σ τ,?_,?_,?_,hbound.rename σ τ⟩ <;>
    simp [rename_degree, hσ, hτ0,hτ1,hτ2,hxc,hxd,t]

def RootData (χ : Coloring 5) (r s t : Nat) : Prop :=
    Bad χ ∧ (degree χ 0 0 = r) ∧ (degree χ 0 1 = s) ∧
      (degree χ 0 2 = t) ∧ LowerBound χ r s

theorem RootData.swap {χ : Coloring 5} {r s t : Nat} (h : RootData χ r s t)
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    RootData (rename χ (Equiv.swap x y) (.refl C)) r s t := by
  obtain ⟨hb,h0,h1,h2,hl⟩ := h
  have hz : Equiv.swap x y (0 : V) = 0 := Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm
  refine ⟨bad_rename hb (Equiv.swap x y) (.refl C), ?_, ?_, ?_, hl.rename (Equiv.swap x y) (.refl C)⟩ <;> simpa only [rename_degree, hz, Equiv.refl_apply]

theorem min_edgeString {r s t : Nat} (hne : ∃ χ, RootData χ r s t) :
    ∃ χ, RootData χ r s t ∧ ∀ χ', RootData χ' r s t → edgeString χ ≤ edgeString χ' := by
  classical
  let S : Finset (Coloring 5) := univ.filter (fun χ => RootData χ r s t)
  obtain ⟨w,hw⟩ := hne
  have hS : S.Nonempty := ⟨w,by exact mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  obtain ⟨χ,hχ,hm⟩ := exists_min_image S edgeString hS
  exact ⟨χ,(mem_filter.mp hχ).2,fun χ' hχ' => hm _ (mem_filter.mpr ⟨mem_univ _,hχ'⟩)⟩

def RootMonotone (χ : Coloring 5) : Prop :=
  ∀ x y : V, x ≠ 0 → x < y → color χ 0 x ≤ color χ 0 y

theorem rootMonotone_of_min {χ : Coloring 5} {r s t : Nat} (h : RootData χ r s t)
    (hm : ∀ z, RootData z r s t → edgeString χ ≤ edgeString z) : RootMonotone χ := by
  intro x y hx hxy
  have hy : y ≠ 0 := fun hy => (Fin.not_lt_zero x) (hy ▸ hxy)
  let σ : Equiv.Perm V := Equiv.swap x y
  let χ' := rename χ σ (.refl C)
  have hz : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm
  have he := hm χ' (h.swap hx hy)
  have hp : ∀ q < slot 0 x, edgeString χ q = edgeString χ' q := by
    intro q hq
    obtain ⟨p,z⟩ := q
    change toLex (p,z) < slot 0 x at hq
    rw [slot, min_eq_left (Fin.zero_le x), max_eq_right (Fin.zero_le x),
      Prod.Lex.toLex_lt_toLex] at hq
    have ⟨hp,hzx⟩ : p = 0 ∧ z < x := hq.resolve_left (Fin.not_lt_zero p)
    change p = 0 at hp
    subst p
    by_cases h0 : (0 : V) = z
    · subst z
      rfl
    · have hn : σ z = z := Equiv.swap_apply_of_ne_of_ne hzx.ne (hzx.trans hxy).ne
      have hh := rename_color χ σ (.refl C) h0
      have hp : 0 < z := Fin.pos_iff_ne_zero.mpr (Ne.symm h0)
      simp only [hz, hn, Equiv.refl_symm, Equiv.refl_apply] at hh
      change (if 0 < z then color χ 0 z else 0) = (if 0 < z then color χ' 0 z else 0)
      simp [hp, hh, χ']
  have hh := Pi.apply_le_of_toLex he hp
  change edgeString χ (slot 0 x) ≤ edgeString χ' (slot 0 x) at hh
  rw [edgeString_slot χ hx.symm, edgeString_slot χ' hx.symm] at hh
  have hsx : σ x = y := Equiv.swap_apply_left x y
  change color χ 0 x ≤ color (rename χ σ (.refl C)) 0 x at hh
  simpa only [rename_color χ σ (.refl C) hx.symm, hz, hsx, Equiv.refl_symm,
    Equiv.refl_apply] using hh

def SwapOrder (χ : Coloring 5) : Prop :=
  ∀ x y w : V, x < y → x ≠ 0 → w ≠ 0 → w ≠ x → w ≠ y →
    color χ 0 x = color χ 0 y →
    (∀ z, z < w → z ≠ 0 → z ≠ x → z ≠ y → color χ x z = color χ y z) →
    color χ x w ≤ color χ y w

private theorem swapOrder_of_min {χ : Coloring 5} {r s t : Nat} (h : RootData χ r s t)
    (hm : ∀ z, RootData z r s t → edgeString χ ≤ edgeString z) : SwapOrder χ := by
  intro x y w hxy hx _ hwx hwy hroot hprefix
  have hy : y ≠ 0 := fun hy => (Fin.not_lt_zero x) (hy ▸ hxy)
  apply swap_color_le hxy hwx hwy _ (hm _ (h.swap hx hy))
  intro z hz hzx hzy
  by_cases hzero : z = 0
  · subst z
    simpa only [color_comm χ x 0, color_comm χ y 0] using hroot
  · exact hprefix z hz hzero hzx hzy

theorem degree_sum_for (χ : Coloring 5) (x : V) {c d : C} (hcd : c ≠ d) :
    ∃ e : C, e ≠ c ∧ e ≠ d ∧ degree χ x c + degree χ x d + degree χ x e = 11 := by
  have ex : ∃ e : C, e ≠ c ∧ e ≠ d := by
    revert hcd
    fin_cases c <;> fin_cases d <;> decide
  obtain ⟨e,hec,hed⟩ := ex
  exact ⟨e,hec,hed,neighbors_sum χ x hcd hec.symm hed.symm⟩

theorem max_of_min_three {χ : Coloring 5} (h : ∀ x c, 3 ≤ degree χ x c) :
    ∀ x c, degree χ x c ≤ 5 := by
  intro x c
  have hne : ∀ c : C, c ≠ c + 1 := by decide
  obtain ⟨e,_,_,hs⟩ := degree_sum_for χ x (hne c)
  have h₁ := h x (c+1)
  have h₂ := h x e
  omega

theorem max_of_positive {χ : Coloring 5} (h : Bad χ) :
    ∀ x c, degree χ x c ≤ 9 := by
  intro x c
  have hne : ∀ c : C, c ≠ c+1 := by decide
  obtain ⟨e,_,_,hs⟩ := degree_sum_for χ x (hne c)
  have h₁ : 0 < degree χ x (c+1) := h.positive_degrees (by decide) x (c+1)
  have h₂ : 0 < degree χ x e := h.positive_degrees (by decide) x e
  omega

theorem Bad.degree_one_close {χ : Coloring 5} (h : Bad χ) {x y w : V} {c : C}
    (hxy : x ≠ y) (hwy : w ≠ y)
    (hx : degree χ x c ≤ 1) (hy : degree χ y c ≤ 5)
    (hwx : w ∈ neighbors χ c x) : y ∈ neighbors χ c w := by
  have hh : neighbors χ c x = {w} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hwx) (by simpa [degree] using hx)
      |>.symm
  rcases h.low_pair hxy (by unfold degree at hx; omega) hy with ha | ⟨z,hz,hzy⟩
  · have hyw : y = w := by simpa [hh] using ha
    exact (hwy hyw.symm).elim
  · have hzw : z = w := by simpa [hh] using hz
    subst z
    exact mem_neighbors_comm.mp hzy

def Light (χ : Coloring 5) (c : C) : Finset V :=
  univ.filter fun x => degree χ x c ≤ 5

def High (χ : Coloring 5) (c : C) : Finset V :=
  univ.filter fun x => 5 < degree χ x c

theorem high_light_sum (χ : Coloring 5) (c : C) : #(Light χ c) + #(High χ c) = 12 := by
  have hs := card_filter_add_card_filter_not (s := (univ : Finset V))
    (p := fun x => degree χ x c ≤ 5)
  simpa [Light, High] using hs

theorem Bad.three_high_of_one {χ : Coloring 5} (h : Bad χ) (x : V) (c : C)
    (hx : degree χ x c ≤ 1) : 3 ≤ #(High χ c) := by
  have hpos := h.positive_degrees (by decide) x c
  obtain ⟨w,hwx⟩ := card_pos.mp hpos
  have hlight : Light χ c ⊆ insert w (neighbors χ c w) := by
    intro y hy
    have hyl : degree χ y c ≤ 5 := (mem_filter.mp hy).2
    by_cases hwy : w = y
    · exact mem_insert.mpr (Or.inl hwy.symm)
    · refine mem_insert.mpr (Or.inr ?_)
      by_cases hxy : x = y
      · exact hxy ▸ mem_neighbors_comm.mp hwx
      · exact Bad.degree_one_close h hxy hwy hx hyl hwx
  have hnine : #(Light χ c) ≤ 9 := by
    by_cases hw : degree χ w c ≤ 5
    · have h₁ := card_le_card hlight
      have h₂ := card_insert_le w (neighbors χ c w)
      change #(neighbors χ c w) ≤ 5 at hw
      omega
    · have hs : Light χ c ⊆ neighbors χ c w := by
        intro y hy
        rcases mem_insert.mp (hlight hy) with rfl | h
        · exact (hw (mem_filter.mp hy).2).elim
        · exact h
      exact (card_le_card hs).trans (max_of_positive h w c)
  have hs := high_light_sum χ c
  omega

theorem Bad.one_high_of_two {χ : Coloring 5} (h : Bad χ) (x : V) (c : C)
    (hx : degree χ x c ≤ 2) : ∃ y, y ≠ x ∧ 5 < degree χ y c := by
  by_contra! hh
  have hmax (z : V) : #(neighbors χ c z) ≤ 5 := by
    by_cases he : z = x
    · subst z
      unfold degree at hx
      omega
    · exact hh z he
  let N := neighbors χ c
  let A := N x
  let B := fun z => (N z).erase x
  have hb (z) (hz : z ∈ A) : #(B z) ≤ 4 := by
    have hmem : x ∈ N z := mem_neighbors_comm.mp hz
    change #((N z).erase x) ≤ 4
    rw [card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right (hmax z) 1
  have hsub : univ.erase x ⊆ A ∪ A.biUnion B := by
    intro y hy
    have hyx := (mem_erase.mp hy).1
    rcases h.low_pair hyx.symm (hmax x) (hmax y) with hd | ⟨z,hzx,hzy⟩
    · exact mem_union_left _ hd
    · exact mem_union_right _ (mem_biUnion.mpr
        ⟨z,hzx,mem_erase.mpr ⟨hyx,mem_neighbors_comm.mp hzy⟩⟩)
  have hs : 11 ≤ #(A ∪ A.biUnion B) := by
    have hs := card_le_card hsub
    simpa using hs
  have hB : #(A.biUnion B) ≤ #A * 4 :=
    card_biUnion_le.trans ((Finset.sum_le_sum hb).trans_eq (by simp))
  have hUC := card_union_le A (A.biUnion B)
  change #A ≤ 2 at hx
  omega

theorem positive_initial_segment {S : Finset V}
    (hpos : ∀ z ∈ S, z ≠ 0) (hdown : ∀ y ∈ S, ∀ z : V, z ≠ 0 → z < y → z ∈ S)
    {y : V} (hy : y ≠ 0) : y ∈ S ↔ y.val ≤ #S := by
  constructor
  · intro hm
    have hs : Ioc 0 y ⊆ S := by
      intro z hz
      obtain ⟨hp,hle⟩ := mem_Ioc.mp hz
      rcases hle.lt_or_eq with hlt | rfl
      · exact hdown y hm z (Fin.pos_iff_ne_zero.mp hp) hlt
      · exact hm
    have hc := card_le_card hs
    rwa [Fin.card_Ioc, Fin.val_zero, Nat.sub_zero] at hc
  · intro hc
    by_contra hn
    have hsub : S ⊆ Ioo 0 y := by
      intro z hz
      refine mem_Ioo.mpr ⟨Fin.pos_iff_ne_zero.mpr (hpos z hz), ?_⟩
      by_contra! hlt
      rcases hlt.lt_or_eq with hlt | rfl
      · exact hn (hdown z hz y hy hlt)
      · exact hn hz
    have hs := card_le_card hsub
    rw [Fin.card_Ioo, Fin.val_zero, Nat.sub_zero] at hs
    have hp : 0 < y.val := Fin.pos_iff_ne_zero.mpr hy
    omega

theorem color_le_iff (χ : Coloring 5) (hm : RootMonotone χ) (k : C) {y : V} (hy : y ≠ 0) :
    color χ 0 y ≤ k ↔ y.val ≤ #((univ.erase 0).filter (fun z => color χ 0 z ≤ k)) := by
  let S : Finset V := (univ.erase 0).filter (fun z => color χ 0 z ≤ k)
  have hp (z : V) (hz : z ∈ S) : z ≠ 0 := (mem_erase.mp (mem_filter.mp hz).1).1
  have hd (z : V) (hz : z ∈ S) (w : V) (hw : w ≠ 0) (hwz : w < z) : w ∈ S :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hw, mem_univ _⟩, (hm w z hw hwz).trans (mem_filter.mp hz).2⟩
  simpa [S,hy] using positive_initial_segment hp hd hy

def RootRow (χ : Coloring 5) (r s : Nat) : Prop :=
  ∀ y : V, y ≠ 0 → color χ 0 y = if y.val ≤ r then 0 else if y.val ≤ r+s then 1 else 2

theorem rootRow_of_monotone {χ : Coloring 5} {r s t : Nat}
    (h : RootData χ r s t) (hm : RootMonotone χ) : RootRow χ r s := by
  obtain ⟨_,hr,hs,_,_⟩ := h
  have h0 : (univ.erase 0).filter (fun z => color χ 0 z ≤ 0) = neighbors χ 0 0 := by
    ext z
    rw [edge_iff]
    simp [ne_comm (a := z)]
  have h1 : (univ.erase 0).filter (fun z => color χ 0 z ≤ 1) =
      neighbors χ 0 0 ∪ neighbors χ 1 0 := by
    have le1 (c : C) : c ≤ 1 ↔ c = 0 ∨ c = 1 := by fin_cases c <;> decide
    ext z
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_union,edge_iff,le1]
    tauto
  have h0c : #((univ.erase 0).filter (fun z => color χ 0 z ≤ 0)) = r := by
    rw [h0]
    exact hr
  have h1c : #((univ.erase 0).filter (fun z => color χ 0 z ≤ 1)) = r+s := by
    rw [h1, card_union_of_disjoint (disjoint_neighbors χ 0 (show (0 : C) ≠ 1 by decide))]
    change degree χ 0 0 + degree χ 0 1 = r+s
    rw [hr,hs]
  intro y hy
  have f0 := color_le_iff χ hm 0 hy
  have f1 := color_le_iff χ hm 1 hy
  rw [h0c] at f0
  rw [h1c] at f1
  split_ifs with h₀ h₁
  · exact Fin.le_zero_iff.mp (f0.mpr h₀)
  · have hd := f1.mpr h₁
    have hn := fun he => h₀ (f0.mp (Fin.le_zero_iff.mpr he))
    revert hd hn
    generalize color χ 0 y = z
    fin_cases z <;> decide
  · have hn := fun he => h₁ (f1.mp he)
    revert hn
    generalize color χ 0 y = z
    fin_cases z <;> decide

theorem Bad.normalized {χ : Coloring 5} (h : Bad χ) :
    ∃ r s t : Nat, 1 ≤ r ∧ r ≤ s ∧ s ≤ t ∧ r+s+t = 11 ∧
      ∃ χ' : Coloring 5, RootData χ' r s t ∧ RootRow χ' r s ∧ SwapOrder χ' := by
  obtain ⟨r,s,t,hpos,hle,hst,hsum,ψ,hψ⟩ := Bad.ordered_degree_partition h
  obtain ⟨φ,hφ,hmin⟩ := min_edgeString ⟨ψ,hψ⟩
  exact ⟨r,s,t,hpos,hle,hst,hsum,φ,hφ,rootRow_of_monotone hφ (rootMonotone_of_min hφ hmin),
    swapOrder_of_min hφ hmin⟩

def Excludes (r s t : Nat) : Prop :=
  ∀ χ : Coloring 5, RootData χ r s t → RootRow χ r s → SwapOrder χ → False

private theorem degree_triples :
    ∀ x y z : Fin 12, 1 ≤ x.val → x.val ≤ y.val → y.val ≤ z.val →
    x.val + y.val + z.val = 11 →
    (x.val = 1 ∧ y.val = 1 ∧ z.val = 9) ∨
      (x.val = 1 ∧ y.val = 2 ∧ z.val = 8) ∨
      (x.val = 1 ∧ y.val = 3 ∧ z.val = 7) ∨
      (x.val = 1 ∧ y.val = 4 ∧ z.val = 6) ∨
      (x.val = 1 ∧ y.val = 5 ∧ z.val = 5) ∨
      (x.val = 2 ∧ y.val = 2 ∧ z.val = 7) ∨
      (x.val = 2 ∧ y.val = 3 ∧ z.val = 6) ∨
      (x.val = 2 ∧ y.val = 4 ∧ z.val = 5) ∨
      (x.val = 3 ∧ y.val = 3 ∧ z.val = 5) ∨
      (x.val = 3 ∧ y.val = 4 ∧ z.val = 4) := by decide +kernel

theorem all_partitions (χ : Coloring 5)
    (no119 : Excludes 1 1 9)
    (no128 : Excludes 1 2 8)
    (no137 : Excludes 1 3 7)
    (no146 : Excludes 1 4 6)
    (no155 : Excludes 1 5 5)
    (no227 : Excludes 2 2 7)
    (no236 : Excludes 2 3 6)
    (no245 : Excludes 2 4 5)
    (no335 : Excludes 3 3 5)
    (no344 : Excludes 3 4 4)
    : HasSpanningCopy χ := by
  by_contra hh
  have hb := Bad.of_no_spanning_copy hh
  obtain ⟨r,s,t,hr,hs,ht,hsum,ψ,hd,hw,hlex⟩ := Bad.normalized hb
  have bnd : r < 12 ∧ s < 12 ∧ t < 12 := by omega
  have hp := degree_triples ⟨r,bnd.1⟩ ⟨s,bnd.2.1⟩ ⟨t,bnd.2.2⟩ hr hs ht hsum
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact no119 ψ hd hw hlex
  · exact no128 ψ hd hw hlex
  · exact no137 ψ hd hw hlex
  · exact no146 ψ hd hw hlex
  · exact no155 ψ hd hw hlex
  · exact no227 ψ hd hw hlex
  · exact no236 ψ hd hw hlex
  · exact no245 ψ hd hw hlex
  · exact no335 ψ hd hw hlex
  · exact no344 ψ hd hw hlex

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
