/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.result; instance=D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.noAvoidingColoring
   digest: Relabeling and exact clause semantics for balanced double-star refutations. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.SmallLeafCases
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9K33ReplayBatches
import Mathlib.Order.PiLex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases

/-!
# Finite certificates for avoiding colorings

A lexicographically minimum avoiding coloring has ordered rows under vertex
transpositions and ordered first occurrences of colors. In this coloring the
edge labels, incident degree counters and common neighbors provide a valuation
for the corresponding clauses. Resolution can therefore rule out an arbitrary
avoiding coloring by refuting this formula.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates

open Finset SimpleGraph ColoringConstraints
open Lean Elab Command Meta
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Mathlib.Tactic.Sat

variable {a : Nat}

abbrev C := Fin 3

def color (χ : Coloring a) (x y : Vertices a) : C :=
  if h : x ≠ y then χ.get x y ((top_adj _ _).mpr h) else 0

theorem color_comm (χ : Coloring a) (x y : Vertices a) : color χ x y = color χ y x := by
  by_cases h : x = y
  · simp [h]
  · simpa [color, h, Ne.symm h] using (EdgeLabeling.get_comm (C := χ) y x ((top_adj _ _).mpr h))

theorem edge_iff (χ : Coloring a) (c : C) (x y : Vertices a) :
    y ∈ neighbors χ c x ↔ x ≠ y ∧ color χ x y = c := by
  rw [mem_neighbors, EdgeLabeling.labelGraph_adj]
  by_cases h : x = y
  · subst y
    simp
  · simp [h, color, EdgeLabeling.get]

def degree (χ : Coloring a) (x : Vertices a) (c : C) : Nat := #(neighbors χ c x)

def rename (χ : Coloring a) (σ : Equiv.Perm (Vertices a)) (τ : Equiv.Perm C) : Coloring a :=
  (χ.pullback σ.toEmbedding).compRight τ.symm

theorem rename_color (χ : Coloring a) (σ : Equiv.Perm (Vertices a)) (τ : Equiv.Perm C)
    {x y : Vertices a} (hxy : x ≠ y) :
    color (rename χ σ τ) x y = τ.symm (color χ (σ x) (σ y)) := by
  simp [color, rename, hxy, σ.injective.ne hxy]
  rfl

private theorem rename_neighbor (χ : Coloring a) (σ : Equiv.Perm (Vertices a)) (τ : Equiv.Perm C)
    (x y : Vertices a) (c : C) :
    y ∈ neighbors (rename χ σ τ) c x ↔ σ y ∈ neighbors χ (τ c) (σ x) := by
  rw [edge_iff, edge_iff]
  by_cases hxy : x = y
  · simp [hxy]
  · have hs : σ x ≠ σ y := σ.injective.ne hxy
    rw [rename_color χ σ τ hxy, Equiv.symm_apply_eq]
    simp [hxy, hs]

theorem rename_degree (χ : Coloring a) (σ : Equiv.Perm (Vertices a)) (τ : Equiv.Perm C)
    (x : Vertices a) (c : C) : degree (rename χ σ τ) x c = degree χ (σ x) (τ c) := by
  have h : (neighbors (rename χ σ τ) c x).map σ.toEmbedding =
      neighbors χ (τ c) (σ x) := by
    ext y
    obtain ⟨y, rfl⟩ := σ.surjective y
    simpa using rename_neighbor χ σ τ x y c
  simpa [degree] using congrArg Finset.card h

theorem bad_rename {χ : Coloring a} (h : Bad χ) (σ : Equiv.Perm (Vertices a)) (τ : Equiv.Perm C) :
    Bad (rename χ σ τ) := by
  intro c x y he
  obtain ⟨hne, hxc, hx, hy, hd⟩ := he
  apply h (τ c) (σ x) (σ y)
  refine ⟨σ.injective.ne hne, ?_, ?_, ?_, ?_⟩
  · rw [← mem_neighbors] at hxc ⊢
    exact fun ha => hxc ((rename_neighbor ..).mpr ha)
  · change degree _ _ _ ≤ a at hx ⊢
    exact (rename_degree χ σ τ x c) ▸ hx
  · change degree _ _ _ ≤ a at hy ⊢
    exact (rename_degree χ σ τ y c) ▸ hy
  · rw [Finset.disjoint_left] at hd ⊢
    intro z
    obtain ⟨z, rfl⟩ := σ.surjective z
    exact fun h1 h2 => hd ((rename_neighbor ..).mpr h1) ((rename_neighbor ..).mpr h2)


abbrev EdgeSlot (a : Nat) := Lex (Vertices a × Vertices a)
abbrev EdgeString (a : Nat) := Lex (EdgeSlot a → C)

def slot (x y : Vertices a) : EdgeSlot a := toLex (min x y, max x y)

private theorem slot_comm (x y : Vertices a) : slot x y = slot y x := by
  simp [slot, min_comm, max_comm]

private theorem slot_lt_right (x : Vertices a) : StrictMono (slot x) := by
  intro y z hyz
  rw [slot, slot, Prod.Lex.toLex_lt_toLex]
  rcases le_or_gt x y with hxy | hyx
  · have hxz := hxy.trans hyz.le
    simp [min_eq_left hxy, min_eq_left hxz, max_eq_right hxy, max_eq_right hxz, hyz]
  · rcases le_or_gt x z with hxz | hzx
    · exact Or.inl (by simp [min_eq_right hyx.le, min_eq_left hxz, hyx])
    · exact Or.inl (by simp [min_eq_right hyx.le, min_eq_right hzx.le, hyz])

def edgeString (χ : Coloring a) : EdgeString a :=
  toLex fun p => let (x, y) := ofLex p; if x < y then color χ x y else 0

theorem edgeString_slot (χ : Coloring a) {x y : Vertices a} (hne : x ≠ y) :
    edgeString χ (slot x y) = color χ x y := by
  rcases hne.lt_or_gt with h | h
  · simp [edgeString, slot, min_eq_left h.le, max_eq_right h.le, h]
  · simpa [edgeString, slot, min_eq_right h.le, max_eq_left h.le, h] using color_comm χ y x

private theorem min_bad_edgeString {a : Nat} (hne : ∃ χ : Coloring a, Bad χ) :
    ∃ χ : Coloring a, Bad χ ∧ ∀ χ', Bad χ' → edgeString χ ≤ edgeString χ' := by
  classical
  let S : Finset (Coloring a) := univ.filter Bad
  obtain ⟨w, hw⟩ := hne
  have hS : S.Nonempty := ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  obtain ⟨χ, hχ, hm⟩ := exists_min_image S edgeString hS
  exact ⟨χ,(mem_filter.mp hχ).2, fun χ' hχ' => hm _ (mem_filter.mpr ⟨mem_univ _, hχ'⟩)⟩

private def SwapOrder (χ : Coloring a) : Prop :=
  ∀ x y w : Vertices a, x < y → w ≠ x → w ≠ y →
    (∀ z, z < w → z ≠ x → z ≠ y → color χ x z = color χ y z) →
    color χ x w ≤ color χ y w

/-- A transposition that does not lower the edge string orders its first differing entries. -/
theorem swap_color_le {χ : Coloring a} {x y w : Vertices a} (hxy : x < y)
    (hwx : w ≠ x) (hwy : w ≠ y)
    (hprefix : ∀ z, z < w → z ≠ x → z ≠ y → color χ x z = color χ y z)
    (hmin : edgeString χ ≤ edgeString (rename χ (Equiv.swap x y) (.refl C))) :
    color χ x w ≤ color χ y w := by
  let σ : Equiv.Perm (Vertices a) := Equiv.swap x y
  let χ' := rename χ σ (.refl C)
  have hsx : σ x = y := Equiv.swap_apply_left x y
  have hsy : σ y = x := Equiv.swap_apply_right x y
  have he : edgeString χ ≤ edgeString χ' := hmin
  have eq_if_early (z : Vertices a) (hzx : z ≠ x) (hzy : z ≠ y) (hz : z < w) :
      color χ x z = color χ y z := by
    exact hprefix z hz hzx hzy
  have same1 (z : Vertices a) (hzx : z ≠ x) (hzy : z ≠ y)
      (hz : slot x z < slot x w) : edgeString χ (slot x z) = edgeString χ' (slot x z) := by
    have hzl := (slot_lt_right x).lt_iff_lt.mp hz
    simp only [edgeString_slot χ hzx.symm, edgeString_slot χ' hzx.symm, χ',
      rename_color χ σ (.refl C) hzx.symm, hsx, Equiv.refl_symm, Equiv.refl_apply,
      show σ z = z from Equiv.swap_apply_of_ne_of_ne hzx hzy]
    exact eq_if_early z hzx hzy hzl
  have same2 (z : Vertices a) (hzx : z ≠ x) (hzy : z ≠ y)
      (hz : slot y z < slot x w) : edgeString χ (slot y z) = edgeString χ' (slot y z) := by
    have hlt : slot x z < slot y z := by
      rw [slot_comm x z, slot_comm y z]
      exact slot_lt_right z hxy
    have hzl := (slot_lt_right x).lt_iff_lt.mp (hlt.trans hz)
    simp only [edgeString_slot χ hzy.symm, edgeString_slot χ' hzy.symm, χ',
      rename_color χ σ (.refl C) hzy.symm, hsy, Equiv.refl_symm, Equiv.refl_apply,
      show σ z = z from Equiv.swap_apply_of_ne_of_ne hzx hzy]
    exact (eq_if_early z hzx hzy hzl).symm
  have hp : ∀ q < slot x w, edgeString χ q = edgeString χ' q := by
    intro q hq
    obtain ⟨p, z⟩ := q
    change toLex (p, z) < slot x w at hq
    change (if p < z then color χ p z else 0) = (if p < z then color χ' p z else 0)
    by_cases hpz : p < z
    · have hslot : slot p z = toLex (p, z) := by simp [slot, min_eq_left hpz.le, max_eq_right hpz.le]
      rw [← hslot] at hq
      simp only [hpz, ite_true]
      suffices ec : edgeString χ (slot p z) = edgeString χ' (slot p z) by
        simpa only [edgeString_slot χ hpz.ne, edgeString_slot χ' hpz.ne] using ec
      by_cases hpx : p = x
      · subst p
        by_cases hzy : z = y
        · subst z
          rw [edgeString_slot χ hxy.ne, edgeString_slot χ' hxy.ne]
          simp only [χ', rename_color χ σ (.refl C) hxy.ne, hsx, hsy, Equiv.refl_symm, Equiv.refl_apply]
          exact color_comm _ _ _
        · exact same1 z hpz.ne.symm hzy hq
      · by_cases hpy : p = y
        · subst p
          exact same2 z (fun he => hxy.not_gt (he ▸ hpz)) hpz.ne.symm hq
        · by_cases hzx : z = x
          · subst z
            rw [slot_comm] at hq ⊢
            exact same1 p hpx hpy hq
          · by_cases hzy : z = y
            · subst z
              rw [slot_comm] at hq ⊢
              exact same2 p hpx hpy hq
            · rw [edgeString_slot χ hpz.ne, edgeString_slot χ' hpz.ne]
              simp only [χ', rename_color χ σ (.refl C) hpz.ne, Equiv.refl_symm, Equiv.refl_apply,
                show σ p = p from Equiv.swap_apply_of_ne_of_ne hpx hpy,
                show σ z = z from Equiv.swap_apply_of_ne_of_ne hzx hzy]
    · simp [hpz]
  have hh := Pi.apply_le_of_toLex he hp
  change edgeString χ (slot x w) ≤ edgeString χ' (slot x w) at hh
  rw [edgeString_slot χ hwx.symm, edgeString_slot χ' hwx.symm] at hh
  change color χ x w ≤ color (rename χ σ (.refl C)) x w at hh
  simpa only [rename_color χ σ (.refl C) hwx.symm, hsx, Equiv.refl_symm, Equiv.refl_apply,
    show σ w = w from Equiv.swap_apply_of_ne_of_ne hwx hwy] using hh

private theorem swapOrder_of_min {χ : Coloring a} (h : Bad χ)
    (hm : ∀ z, Bad z → edgeString χ ≤ edgeString z) : SwapOrder χ := by
  intro x y w hxy hwx hwy hprefix
  exact swap_color_le hxy hwx hwy hprefix (hm _ (bad_rename h _ _))

private def ColorPrecedence (χ : Coloring a) : Prop :=
  ∀ (c d : C) (x y : Vertices a), c < d → x < y → color χ x y = d →
    ∃ p z : Vertices a, p < z ∧ toLex (p, z) < toLex (x, y) ∧ color χ p z = c

private theorem colorPrecedence_of_min {χ : Coloring a} (h : Bad χ)
    (hm : ∀ z, Bad z → edgeString χ ≤ edgeString z) : ColorPrecedence χ := by
  classical
  intro c d x y hcd hxy hcolor
  by_contra! ha
  let q : EdgeSlot a := toLex (x, y)
  let S : Finset (EdgeSlot a) := univ.filter fun u =>
    u ≤ q ∧ (ofLex u).1 < (ofLex u).2 ∧ color χ (ofLex u).1 (ofLex u).2 = d
  have hS : S.Nonempty := ⟨q, mem_filter.mpr ⟨mem_univ _, le_rfl, hxy, hcolor⟩⟩
  obtain ⟨u, hu, hmin⟩ := exists_min_image S id hS
  obtain ⟨huq, hult, hud⟩ := (mem_filter.mp hu).2
  let τ : Equiv.Perm C := Equiv.swap c d
  let χ' := rename χ (.refl _) τ
  have he := hm χ' (bad_rename h (.refl _) τ)
  have hp : ∀ b < u, edgeString χ b = edgeString χ' b := by
    intro b hb
    obtain ⟨p, z⟩ := b
    change toLex (p, z) < u at hb
    change (if p < z then color χ p z else 0) = (if p < z then color χ' p z else 0)
    by_cases hpz : p < z
    · have hbc : color χ p z ≠ c := ha p z hpz (hb.trans_le huq)
      have hbd : color χ p z ≠ d := by
        intro hc
        have hin : toLex (p, z) ∈ S :=
          mem_filter.mpr ⟨mem_univ _, hb.le.trans huq, hpz, hc⟩
        exact hb.not_ge (hmin _ hin)
      simp only [hpz, ite_true, χ', rename_color χ (.refl _) τ hpz.ne, Equiv.refl_apply]
      simpa [τ, Equiv.swap_comm c d] using
        (Equiv.swap_apply_of_ne_of_ne hbc hbd).symm
    · simp [hpz]
  have hh : edgeString χ u ≤ edgeString χ' u := Pi.apply_le_of_toLex he hp
  obtain ⟨p, z⟩ := u
  change p < z at hult
  change color χ p z = d at hud
  change (if p < z then color χ p z else 0) ≤ (if p < z then color χ' p z else 0) at hh
  simp only [hult, ite_true, χ', rename_color χ (.refl _) τ hult.ne, Equiv.refl_apply, hud] at hh
  have hs : τ.symm d = c := by simp [τ]
  rw [hs] at hh
  exact hcd.not_ge hh


def Edge (χ : Coloring a) (x y : Vertices a) (c : C) : Prop :=
  max x y ∈ neighbors χ c (min x y)

private instance (χ : Coloring a) (x y : Vertices a) (c : C) : Decidable (Edge χ x y c) :=
  inferInstanceAs (Decidable (max x y ∈ neighbors χ c (min x y)))

theorem edge_mem (χ : Coloring a) (x y : Vertices a) (c : C) :
    Edge χ x y c ↔ y ∈ neighbors χ c x := by
  rcases le_total x y with h | h
  · simp [Edge, min_eq_left h, max_eq_right h]
  · rw [Edge, min_eq_right h, max_eq_left h]
    exact mem_neighbors_comm

theorem edge_color (χ : Coloring a) (x y : Vertices a) (c : C) :
    Edge χ x y c ↔ x ≠ y ∧ color χ x y = c :=
  (edge_mem χ x y c).trans (edge_iff χ c x y)

def incident {a : Nat} (x : Vertices a) : List (Vertices a) := (List.finRange (2 * a + 2)).filter (· != x)

private def countTo (χ : Coloring a) (x : Vertices a) (c : C) (xs : List (Vertices a)) : Nat :=
  xs.countP (fun y => decide (Edge χ x y c))

/-- The first counter cell is stored as an edge variable. -/
def Threshold (χ : Coloring a) (x : Vertices a) (c : C) (xs : List (Vertices a)) (j : Nat) : Prop :=
  match xs, j with
  | [y], 1 => Edge χ x y c
  | _, _ => j ≤ countTo χ x c xs

private theorem threshold_iff (χ : Coloring a) (x : Vertices a) (c : C) (xs : List (Vertices a)) (j : Nat) :
    Threshold χ x c xs j ↔ j ≤ countTo χ x c xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    cases ys with
    | nil =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero =>
          change Edge χ x y c ↔ 1 ≤ countTo χ x c [y]
          by_cases h : Edge χ x y c <;> simp [countTo, h]
        | succ j => rfl
    | cons a ys => rfl

private theorem count_incident (χ : Coloring a) (x : Vertices a) (c : C) :
    countTo χ x c (incident x) = degree χ x c := by
  unfold countTo
  rw [List.countP_eq_length_filter]
  let S := (incident x).filter fun y => decide (Edge χ x y c)
  have hnodup : S.Nodup := ((List.nodup_finRange (2 * a + 2)).filter _).filter _
  have hs : S.toFinset = neighbors χ c x := by
    ext y
    simp only [S, incident, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      bne_iff_ne, decide_eq_true_eq, edge_mem]
    exact ⟨And.right, fun h => ⟨fun e => self_not_mem_neighbors χ c x (by simpa only [e] using h), h⟩⟩
  change S.length = #(neighbors χ c x)
  rw [← hs, List.toFinset_card_of_nodup hnodup]

theorem threshold_final (χ : Coloring a) (x : Vertices a) (c : C) (j : Nat) :
    Threshold χ x c (incident x) j ↔ j ≤ degree χ x c := by
  rw [threshold_iff, count_incident]

private theorem threshold_step (χ : Coloring a) (x y : Vertices a) (c : C) (xs : List (Vertices a)) (j : Nat)
    (_hj : 0 < j) :
    Threshold χ x c (xs ++ [y]) j ↔
      Threshold χ x c xs j ∨ (Edge χ x y c ∧ Threshold χ x c xs (j-1)) := by
  simp only [threshold_iff, countTo, List.countP_append]
  by_cases h : Edge χ x y c
  · simp [h]
    omega
  · simp [h]

private theorem threshold_tight (χ : Coloring a) (x y : Vertices a) (c : C) (xs : List (Vertices a)) (j : Nat)
    (hj : 0 < j) (hlen : xs.length < j) :
    Threshold χ x c (xs ++ [y]) j ↔ Edge χ x y c ∧ Threshold χ x c xs (j-1) := by
  rw [threshold_step χ x y c xs j hj, threshold_iff χ x c xs j]
  have hle : countTo χ x c xs ≤ xs.length := List.countP_le_length
  have hn : ¬ j ≤ countTo χ x c xs := by omega
  simp [hn]

private theorem threshold_step_one (χ : Coloring a) (x y : Vertices a) (c : C) (xs : List (Vertices a)) :
    Threshold χ x c (xs ++ [y]) 1 ↔ Threshold χ x c xs 1 ∨ Edge χ x y c := by
  rw [threshold_step χ x y c xs 1 (by decide), threshold_iff χ x c xs (1-1)]
  simp

def Middle (χ : Coloring a) (x y : Vertices a) (c : C) (w : Vertices a) : Prop :=
  Edge χ x w c ∧ Edge χ y w c

private def Prior (χ : Coloring a) (x y w : Vertices a) : Prop :=
  ∀ z : Vertices a, z < w → z ≠ x → z ≠ y → color χ x z = color χ y z

def OrList : List Prop → Prop
  | [] => False
  | h::hs => h ∨ OrList hs

private theorem OrList.of_mem {ps : List Prop} {p : Prop} (hm : p ∈ ps) (h : p) :
    OrList ps := by
  induction ps with
  | nil => simp at hm
  | cons q qs ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Or.inl h
    · exact Or.inr (ih hm)

theorem OrList.of_list {U : Type*} {P : U → Prop} {l : List U}
    (h : ∃ x ∈ l, P x) : OrList (l.map P) := by
  obtain ⟨x, hx, hp⟩ := h
  exact OrList.of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩) hp



private def litProp (v : Sat.Valuation) : Sat.Literal → Prop
  | .pos n => v n
  | .neg n => ¬ v n

theorem satisfies_of_orList {v : Sat.Valuation} {cl : Sat.Clause}
    (h : OrList (cl.map (litProp v))) : v.satisfies cl := by
  induction cl with
  | nil => exact h
  | cons l cl ih =>
    intro hl
    rcases h with hp | hs
    · cases l
      · exact (hl hp).elim
      · exact (hp hl).elim
    · exact ih hs

theorem satisfies_one {v : Sat.Valuation} {cl : Sat.Clause} (h : v.satisfies cl) :
    v.satisfies_fmla (Sat.Fmla.one cl) :=
  ⟨fun _ hm => (List.mem_singleton.mp hm) ▸ h⟩

theorem satisfies_and {v : Sat.Valuation} {left right : Sat.Fmla}
    (hl : v.satisfies_fmla left) (hr : v.satisfies_fmla right) :
    v.satisfies_fmla (Sat.Fmla.and left right) := by
  refine ⟨fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h | h
  · exact hl.1 c h
  · exact hr.1 c h

/- Propositional clause templates for a counter gate. -/
private theorem and_left {P Q T : Prop} (h : T ↔ P ∧ Q) : OrList [¬T, P] := by
  simp only [OrList, or_false]
  tauto
private theorem and_right {P Q T : Prop} (h : T ↔ P ∧ Q) : OrList [¬T, Q] := by
  simp only [OrList, or_false]
  tauto
private theorem and_out {P Q T : Prop} (h : T ↔ P ∧ Q) : OrList [T,¬P,¬Q] := by
  simp only [OrList, or_false]
  tauto

private theorem step_left {P Q R T : Prop} (h : T ↔ P ∨ Q ∧ R) : OrList [¬P, T] := by
  simp only [OrList, or_false]
  tauto
private theorem step_in1 {P Q R T : Prop} (h : T ↔ P ∨ Q ∧ R) : OrList [¬T, P, Q] := by
  simp only [OrList, or_false]
  tauto
private theorem step_right {P Q R T : Prop} (h : T ↔ P ∨ Q ∧ R) : OrList [¬Q,¬R, T] := by
  simp only [OrList, or_false]
  tauto
private theorem step_in2 {P Q R T : Prop} (h : T ↔ P ∨ Q ∧ R) : OrList [¬T, P, R] := by
  simp only [OrList, or_false]
  tauto

private theorem step_one_left {P Q T : Prop} (h : T ↔ P ∨ Q) : OrList [¬P, T] := by
  simp only [OrList, or_false]
  tauto
private theorem step_one_in {P Q T : Prop} (h : T ↔ P ∨ Q) : OrList [¬T, P, Q] := by
  simp only [OrList, or_false]
  tauto
private theorem step_one_right {P Q T : Prop} (h : T ↔ P ∨ Q) : OrList [¬Q, T] := by
  simp only [OrList, or_false]
  tauto

theorem allow_edge (χ : Coloring a) (x y : Vertices a) (hne : x ≠ y) :
    OrList [Edge χ x y 0, Edge χ x y 1, Edge χ x y 2] := by
  simp only [OrList, or_false, edge_color]
  have hall : ∀ c : C, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases hall (color χ x y) with hz | h1 | h2
  · exact Or.inl ⟨hne, hz⟩
  · exact Or.inr (Or.inl ⟨hne, h1⟩)
  · exact Or.inr (Or.inr ⟨hne, h2⟩)

theorem unique_edge (χ : Coloring a) (x y : Vertices a) (c d : C) (hne : c ≠ d) :
    OrList [¬ Edge χ x y c, ¬ Edge χ x y d] := by
  simp only [OrList, or_false, edge_color]
  by_contra! hh
  exact hne (hh.1.2.symm.trans hh.2.2)

theorem degree_unique_high (χ : Coloring a) (x : Vertices a) (c d : C) (hne : c ≠ d) :
    OrList [¬Threshold χ x c (incident x) (a + 1), ¬Threshold χ x d (incident x) (a + 1)] := by
  simp only [OrList, or_false, threshold_final]
  have hex : ∃ e : C, c ≠ e ∧ d ≠ e := by
    revert hne
    fin_cases c <;> fin_cases d <;> decide
  obtain ⟨e, hce, hde⟩ := hex
  have hsum := neighbors_sum χ x hne hce hde
  change degree χ x c + degree χ x d + degree χ x e = 2 * a + 1 at hsum
  omega

theorem pair_covered (χ : Coloring a) (h : Bad χ) (x y : Vertices a) (c : C)
    (hne : x ≠ y) (ws : List (Vertices a)) (hws : ∀ w : Vertices a, w ≠ x → w ≠ y → w ∈ ws) :
    OrList (Threshold χ x c (incident x) (a + 1) ::
      Threshold χ y c (incident y) (a + 1) :: Edge χ x y c ::
      ws.map (fun w => Middle χ x y c w)) := by
  simp only [OrList, threshold_final]
  by_cases hx : a + 1 ≤ degree χ x c
  · exact Or.inl hx
  by_cases hy : a + 1 ≤ degree χ y c
  · exact Or.inr (Or.inl hy)
  refine Or.inr (Or.inr ?_)
  have hx' : #(neighbors χ c x) ≤ a := by change degree χ x c ≤ a; omega
  have hy' : #(neighbors χ c y) ≤ a := by change degree χ y c ≤ a; omega
  rcases h.low_pair hne hx' hy' with he | ⟨w, hxw, hyw⟩
  · exact Or.inl ((edge_mem ..).2 he)
  · refine Or.inr (OrList.of_list ⟨w, hws w ?_ ?_,(edge_mem ..).2 hxw,(edge_mem ..).2 hyw⟩)
    · rintro rfl
      exact self_not_mem_neighbors χ c _ hxw
    · rintro rfl
      exact self_not_mem_neighbors χ c _ hyw

private theorem swap_constraint (χ : Coloring a) (hswap : SwapOrder χ)
    (x y w : Vertices a) (c d : C)
    (hxy : x < y) (hwx : w ≠ x) (hwy : w ≠ y) (hcd : c < d) :
    OrList [¬ Prior χ x y w, ¬ Edge χ x w d, ¬ Edge χ y w c] := by
  simp only [OrList, or_false]
  by_contra! hh
  have hle := hswap x y w hxy hwx hwy hh.1
  rw [((edge_color ..).mp hh.2.1).2,((edge_color ..).mp hh.2.2).2] at hle
  exact hcd.not_ge hle

private theorem prior_first (χ : Coloring a) (x y w : Vertices a)
    (h : ∀ z : Vertices a, z < w → z ≠ x → z ≠ y → False) :
    Prior χ x y w := fun z hz hx hy => (h z hz hx hy).elim

private theorem prior_extend (χ : Coloring a) (x y w n : Vertices a) (c : C)
    (h : ∀ z : Vertices a, z < n → z ≠ x → z ≠ y → z < w ∨ z = w) :
    OrList [¬ Prior χ x y w, ¬ Edge χ x w c, ¬ Edge χ y w c, Prior χ x y n] := by
  simp only [OrList, or_false]
  by_contra! hh
  apply hh.2.2.2
  intro z hzn hx hy
  rcases h z hzn hx hy with hz | rfl
  · exact hh.1 z hz hx hy
  · exact ((edge_color ..).mp hh.2.1).2.trans ((edge_color ..).mp hh.2.2.1).2.symm

theorem discard_prior {P Q : Prop} {qs : List Prop} (h : P)
    (hs : OrList ((¬P) :: Q :: qs)) : OrList (Q :: qs) := by
  rcases hs with hn | hs
  · exact (hn h).elim
  · exact hs

private def earlierPairs (x y : Vertices a) : List (Vertices a × Vertices a) :=
  ((List.finRange (2 * a + 2)).flatMap fun p => (List.finRange (2 * a + 2)).map (p, ·)).filter
    fun (p, z) => p < z ∧ toLex (p, z) < toLex (x, y)

private theorem color_precedence_clause (χ : Coloring a) (h : ColorPrecedence χ)
    (x y : Vertices a) (c d : C) (hcd : c < d) (hxy : x < y) :
    OrList ((¬ Edge χ x y d) :: (earlierPairs x y).map fun (p, z) => Edge χ p z c) := by
  by_cases hd : Edge χ x y d
  · rcases h c d x y hcd hxy ((edge_color ..).mp hd).2 with ⟨p, z, hpz, hbefore, hc⟩
    refine Or.inr (OrList.of_list ⟨(p, z), ?_, (edge_color ..).mpr ⟨hpz.ne, hc⟩⟩)
    simp only [earlierPairs, List.mem_filter, List.mem_flatMap, List.mem_finRange,
      true_and, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨p, z, rfl⟩, hpz, hbefore⟩
  · exact Or.inl hd

def v (a n : Nat) : Expr := toExpr (Fin.ofNat (2 * a + 2) n)
def c (n : Nat) : Expr := toExpr (Fin.ofNat 3 n)

def edge (a : Nat) (χ : Expr) (x y k : Nat) : Expr :=
  mkApp5 (mkConst ``Edge) (toExpr a) χ (v a x) (v a y) (c k)

def prefixVertices (a x i : Nat) : Expr :=
  toExpr (((List.finRange (2 * a + 2)).filter (fun y => y.val != x)).take i)

def counter (a : Nat) (χ : Expr) (x k i j : Nat) : Expr :=
  mkApp6 (mkConst ``Threshold) (toExpr a) χ (v a x) (c k) (prefixVertices a x i) (toExpr j)

def middle (a : Nat) (χ : Expr) (x y k w : Nat) : Expr :=
  mkApp6 (mkConst ``Middle) (toExpr a) χ (v a x) (v a y) (c k) (v a w)

private def prior (a : Nat) (χ : Expr) (x y w : Nat) : Expr :=
  mkApp5 (mkConst ``Prior) (toExpr a) χ (v a x) (v a y) (v a w)

def define (name : Name) (type value : Expr) : MetaM Expr := do
  Lean.addDecl (.defnDecl {
    name, type, value, levelParams := [], hints := .regular 0, safety := .safe })
  return mkConst name

def prove (name : Name) (type value : Expr) : MetaM Expr := do
  Lean.addDecl (.thmDecl { name, type, value, levelParams := [] })
  return mkConst name

def decodedAtom (a : Nat) (χ : Expr) : String × List Nat → MetaM Expr
  | ("e",[x, y, k]) => pure (edge a χ x y k)
  | ("t",[x, k, i, j]) => pure (counter a χ x k i j)
  | ("m",[x, y, k, w]) => pure (middle a χ x y k w)
  | ("p",[x, y, w]) => pure (prior a χ x y w)
  | row => throwError "invalid atom {row}"

private def decision (i pivot : Nat) (left right : Prop) : Prop :=
  if i < pivot then left else right

def coloringType (a : Nat) : Expr := mkApp (mkConst ``Coloring) (toExpr a)
private def assignmentType (a : Nat) : Expr := mkForall `chi .default (coloringType a) (mkConst ``Sat.Valuation)

private partial def assignmentCore (a : Nat) (name : Name) (atoms : Array (String × List Nat))
    (decode : Expr → (String × List Nat) → MetaM Expr)
    (l r : Nat) (separate : Bool) : MetaM Expr := do
  let χ := mkBVar 1
  let i := mkBVar 0
  if r-l == 1 then return ← decode χ atoms[l]!
  let mid := l + (r-l)/2
  let branch (child : Name) (start stop : Nat) : MetaM Expr := do
    let term ← assignmentCore a child atoms decode start stop (stop-start > 28)
    if stop-start <= 28 then return term
    let constant ← define child (assignmentType a)
      (mkLambda `χ .default (coloringType a) (mkLambda `i .default (mkConst ``Nat) term))
    return mkApp2 constant χ i
  let lhs ← if separate then branch (name ++ `l) l mid
    else assignmentCore a (name ++ `l) atoms decode l mid false
  let rhs ← if separate then branch (name ++ `r) mid r
    else assignmentCore a (name ++ `r) atoms decode mid r false
  return mkApp4 (mkConst ``decision) i (toExpr mid) lhs rhs

def assignment (a : Nat) (name : Name) (atoms : Array (String × List Nat))
    (decode : Expr → (String × List Nat) → MetaM Expr := decodedAtom a) : MetaM Expr := do
  let term ← assignmentCore a name atoms decode 0 atoms.size true
  define name (assignmentType a)
    (mkLambda `χ .default (coloringType a) (mkLambda `i .default (mkConst ``Nat) term))

def closedArguments (head : Expr) (num : Nat) : MetaM Expr := do
  let mut fn := head
  for _ in [:num] do
    let .forallE _ goal _ _ ← whnf (← inferType fn) | throwError "too many closed side conditions"
    let proof ← mkDecideProof goal
    fn := mkApp fn proof
  return fn

private structure Context where
  a : Nat
  chi : Expr
  bad : Expr
  swapOrder : Expr
  precedence : Expr

private def cs (name : Name) := mkConst name

/-- Certify the clauses shared by the lower cases and the degree-restricted encodings. -/
def deriveColoringClause (a : Nat) (χ bad : Expr) (tag : String × List Nat)
    (extra : (String × List Nat) → MetaM Expr) : MetaM Expr := do
  let vert := v a
  let base (name : Name) (args : Array Expr) :=
    mkAppN (cs name) (#[toExpr a, χ] ++ args)
  let clause (name : Name) (args : Array Expr) (conditions : Nat) :=
    closedArguments (base name args) conditions
  match tag with
  | ("allow",[x, y]) => clause ``allow_edge #[vert x, vert y] 1
  | ("unique",[x, y, k, m]) => clause ``unique_edge #[vert x, vert y, c k, c m] 1
  | ("tight",[i, x, k, n, j, y]) =>
      let xs := prefixVertices a x (n-1)
      let h ← clause ``threshold_tight #[vert x, vert y, c k, xs, toExpr j] 2
      let name := #[``and_left,``and_right,``and_out][i]!
      return mkApp4 (cs name) (edge a χ x y k) (counter a χ x k (n-1) (j-1))
        (counter a χ x k n j) h
  | ("step",[i, x, k, n, j, y]) =>
      let xs := prefixVertices a x (n-1)
      let p := counter a χ x k (n-1) j
      let q := edge a χ x y k
      let t := counter a χ x k n j
      if j == 1 then
        let h := base ``threshold_step_one #[vert x, vert y, c k, xs]
        return mkApp4 (cs (#[``step_one_left,``step_one_in,``step_one_right][i]!)) p q t h
      else
        let h ← clause ``threshold_step #[vert x, vert y, c k, xs, toExpr j] 1
        return mkApp5 (cs (#[``step_left,``step_in1,``step_right,``step_in2][i]!))
          p q (counter a χ x k (n-1) (j-1)) t h
  | ("oneMax",[x, k, m]) => clause ``degree_unique_high #[vert x, c k, c m] 1
  | ("middle",[i, x, y, k, w]) =>
      let p := edge a χ x w k
      let q := edge a χ y w k
      let t := middle a χ x y k w
      let eq := mkApp (cs ``Iff.rfl) t
      return mkApp4 (cs (#[``and_left,``and_right,``and_out][i]!)) p q t eq
  | ("pair",[x, y, k]) =>
      let f ← clause ``pair_covered #[bad, vert x, vert y, c k] 1
      let ws := (List.finRange (2 * a + 2)).filter (fun w => w.val != x && w.val != y)
      closedArguments (mkApp f (toExpr ws)) 1
  | row => extra row

private def derive (g : Context) (tag : String × List Nat) : MetaM Expr := do
  let a := g.a
  let χ := g.chi
  let vert := v a
  let base (name : Name) (args : Array Expr) :=
    mkAppN (cs name) (#[toExpr a, χ] ++ args)
  let clause (name : Name) (args : Array Expr) (conditions : Nat) :=
    closedArguments (base name args) conditions
  let withoutInitialPrior (x y w : Nat) (q : Expr) (qs : List Expr)
      (proof : Expr) (withPrior : Nat) : MetaM Expr := do
    if withPrior != 0 then return proof
    let h ← clause ``prior_first #[vert x, vert y, vert w] 1
    let qs ← mkListLit (mkSort .zero) qs
    return mkApp5 (cs ``discard_prior) (prior a χ x y w) q qs h proof
  let neg (e : Expr) := mkApp (cs ``Not) e
  match tag with
  | ("swap",[x, y, w, k, m, b]) =>
      let proof ← clause ``swap_constraint #[g.swapOrder, vert x, vert y, vert w, c k, c m] 4
      withoutInitialPrior x y w (neg (edge a χ x w m)) [neg (edge a χ y w k)] proof b
  | ("prefix",[x, y, w, n, k, b]) =>
      let proof ← clause ``prior_extend #[vert x, vert y, vert w, vert n, c k] 1
      withoutInitialPrior x y w (neg (edge a χ x w k))
        [neg (edge a χ y w k), prior a χ x y n] proof b
  | ("precedence",[x, y, k, m]) =>
      clause ``color_precedence_clause #[g.precedence, vert x, vert y, c k, c m] 2
  | row => deriveColoringClause a χ g.bad row (fun reason =>
      throwError "unrecognized clause reason {reason}")

def parseTags (contents : String) : IO (Array (String × List Nat) × Array (String × List Nat)) := do
  let lines := contents.splitOn "\n" |>.filter (· != "")
  let some n := lines.head!.toNat? | throw (IO.userError "missing atom count")
  let some m := (lines.drop (n+1)).head!.toNat? | throw (IO.userError "missing clause count")
  unless lines.length == n+m+2 do throw (IO.userError "bad tag count")
  let parseLine (row : String) : IO (String × List Nat) := do
    let kind::params := row.splitOn " " | throw (IO.userError "invalid tag")
    let nums ← params.mapM fun s => match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError "invalid tag parameter")
    return (kind, nums)
  return (← ((lines.drop 1).take n).toArray.mapM parseLine,
    ← (lines.drop (n+2)).toArray.mapM parseLine)

private structure Branch where
  formula : Expr
  sat : Expr

private partial def construct (name : Name) (g : Context) (args : Array Expr) (val : Expr)
    (rows : Array (Array Int)) (reasons : Array (String × List Nat)) (l r : Nat) : MetaM Branch := do
  if r-l == 1 then
    let tag := reasons[l]!
    let clause := Mathlib.Tactic.Sat.buildClause rows[l]!
    let formula := mkApp (cs ``Sat.Fmla.one) clause
    let sat ← try
      let logical ← derive g tag
      pure (mkApp3 (cs ``satisfies_one) val clause (mkApp3 (cs ``satisfies_of_orList) val clause logical))
      catch e => throwError "clause {l+1}, {tag}, {rows[l]!}: {e.toMessageData}"
    return { formula, sat }
  else
    let mid := l+(r-l)/2
    let left ← construct (name ++ `l) g args val rows reasons l mid
    let right ← construct (name ++ `r) g args val rows reasons mid r
    let formula := mkApp2 (cs ``Sat.Fmla.and) left.formula right.formula
    let sat := mkApp5 (cs ``satisfies_and) val left.formula right.formula left.sat right.sat
    if r-l >= 32 then
      let formula ← define (name ++ `formula) (cs ``Sat.Fmla) formula
      let type := mkApp2 (cs ``Sat.Valuation.satisfies_fmla) val formula
      let sat ← try
        prove (name ++ `sat) (← mkForallFVars args type) (← mkLambdaFVars args sat)
        catch e => throwError "part of formula from #{l+1} through #{r}: {e.toMessageData}"
      return { formula, sat := mkAppN sat args }
    return { formula, sat }

private theorem exclude_of_normalized {a : Nat}
    (h : ∀ χ : Coloring a, Bad χ → SwapOrder χ → ColorPrecedence χ → False)
    (χ : Coloring a) (hχ : Bad χ) : False := by
  obtain ⟨χ', hbad, hmin⟩ := min_bad_edgeString ⟨χ, hχ⟩
  exact h χ' hbad (swapOrder_of_min hbad hmin) (colorPrecedence_of_min hbad hmin)

-- Lake tracks the Lean source, so bind each literal Evidence input to a fingerprint here.
def fingerprint (contents : String) : UInt64 :=
  contents.toUTF8.foldl (fun acc byte => (acc ^^^ byte.toUInt64) * 1099511628211)
    14695981039346656037

private def certify (name : Name) (a : Nat) (contents : String) : MetaM Unit := do
  let data ← Lean.ofExcept (Json.parse contents)
  let input ← Lean.ofExcept ((data.getObjVal? "cnf").bind Json.getStr?)
  let tags ← Lean.ofExcept ((data.getObjVal? "tags").bind Json.getStr?)
  let trace ← Lean.ofExcept ((data.getObjVal? "lrat").bind Json.getStr?)
  let Std.Internal.Parsec.ParseResult.success _ (numVars, rows) :=
    Parser.parseDimacs ⟨_, input.startPos⟩
    | throwError "invalid DIMACS input"
  let Std.Internal.Parsec.ParseResult.success _ steps :=
    Parser.parseLRAT ⟨_, trace.startPos⟩
    | throwError "invalid LRAT input"
  let (atoms, reasons) ← parseTags tags
  unless !rows.isEmpty && rows.size == reasons.size && numVars == atoms.size do
    throwError "CNF, variables, and clause reasons disagree"
  let formula := buildConj rows 0 rows.size
  let ctx ← define (name ++ `replayFormula) (cs ``Sat.Fmla) formula
  let contradiction ← Q9K33ReplayBatches.replay name ctx formula rows steps
  let valDecl ← assignment a (name ++ `assignment) atoms
  withLocalDeclD `chi (coloringType a) fun chi => do
    let propAboutColoring (p : Name) := mkApp2 (cs p) (toExpr a) chi
    withLocalDeclD `bad (propAboutColoring ``Bad) fun bad => do
      withLocalDeclD `ordered (propAboutColoring ``SwapOrder) fun swapOrder => do
        withLocalDeclD `precedence (propAboutColoring ``ColorPrecedence) fun precedence => do
          let args := #[chi, bad, swapOrder, precedence]
          let val := mkApp valDecl chi
          let branch ← construct name {a, chi, bad, swapOrder, precedence} args val
            rows reasons 0 rows.size
          let type ← mkForallFVars args (cs ``False)
          let value ← mkLambdaFVars args (mkApp2 contradiction val branch.sat)
          let proof ← prove (name ++ `normalized) type value
          let type ← mkForallFVars #[chi, bad] (cs ``False)
          let _ ← prove name type (mkApp2 (cs ``exclude_of_normalized) (toExpr a) proof)
          logInfo m!"{name} checked {rows.size} coloring clauses and {steps.size} LRAT actions"

/-- Check every coloring clause and replay its resolution refutation in the kernel. -/
elab "replay_double_star " name:ident leaves:num expected:num certificate:term : command => do
  liftTermElabM do
    let .lit (.strVal contents) ← Term.elabTermEnsuringType certificate (cs ``String)
      | throwErrorAt certificate "expected literal certificate data"
    unless fingerprint contents == expected.getNat.toUInt64 do
      throwErrorAt certificate "certificate fingerprint mismatch"
    certify ((← getCurrNamespace) ++ name.getId) leaves.getNat contents

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.ColoringCertificates
