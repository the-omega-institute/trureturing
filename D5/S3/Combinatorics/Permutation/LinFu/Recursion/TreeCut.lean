/- GID: D5/S3/Combinatorics/Permutation/LinFu/Recursion/TreeCut
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Recursion/TreeCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Logic.Equiv.Basic]
   utility: none
   digest: The minimum split and the canonical Callan cut have the same underlying cut data. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.CanonicalCut
import D5.S3.Combinatorics.Permutation.LinFu.Permutations.MinimumSplit
import Mathlib.Logic.Equiv.Basic

/-! The minimum split and the canonical Callan cut have the same underlying cut data. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu
open Callan

@[ext] structure Cut (n : Nat) where
  r : List Nat
  l : List Nat
  sortedR : r.Pairwise (· < ·)
  sortedL : l.Pairwise (· < ·)
  perm : (r ++ l).Perm (List.range' 1 n)

def letters (xs : List Nat) : Finset Nat := (xs.map (· + 1)).toFinset

theorem mem_letters {x : Nat} {xs : List Nat} :
    x ∈ letters xs ↔ ∃ y ∈ xs, y + 1 = x := by
  simp [letters, List.mem_map]

theorem letters_card {xs : List Nat} (hs : xs.Pairwise (· < ·)) :
    (letters xs).card = xs.length := by
  have hn : (xs.map (· + 1)).Nodup :=
    List.Nodup.map (fun _ _ e => by omega) (hs.imp Nat.ne_of_lt)
  simpa [letters] using List.toFinset_card_of_nodup hn

private theorem letters_injective {xs ys : List Nat} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) (e : letters xs = letters ys) : xs = ys := by
  apply List.Perm.eq_of_pairwise (fun a b _ _ => Nat.le_antisymm)
    (hx.imp Nat.le_of_lt) (hy.imp Nat.le_of_lt)
  apply (List.perm_ext_iff_of_nodup (hx.imp Nat.ne_of_lt) (hy.imp Nat.ne_of_lt)).mpr
  intro a
  have h (zs : List Nat) : a + 1 ∈ letters zs ↔ a ∈ zs := by
    rw [mem_letters]
    constructor
    · rintro ⟨b, hb, e⟩
      rwa [show b = a by omega] at hb
    · exact fun ha => ⟨_, ha, rfl⟩
  rw [← h xs, ← h ys, e]

theorem Cut.bounds {n : Nat} (c : Cut n) {x : Nat} (hx : x ∈ c.r ++ c.l) :
    0 < x ∧ x ≤ n := by
  have hh := List.mem_range'_1.mp (c.perm.mem_iff.mp hx)
  omega

theorem Cut.size {n : Nat} (c : Cut n) : c.r.length + c.l.length = n := by
  simpa using c.perm.length_eq

theorem Cut.disjoint {n : Nat} (c : Cut n) : Disjoint (letters c.l) (letters c.r) := by
  have h := (List.nodup_append.mp (c.perm.nodup_iff.mpr List.nodup_range')).2.2
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, ea⟩ := mem_letters.mp hx
  obtain ⟨b, hb, eb⟩ := mem_letters.mp hy
  have e : a = b := by omega
  subst b
  exact h _ hb _ ha rfl

theorem Cut.union {n : Nat} (c : Cut n) : letters c.l ∪ letters c.r = upperLabels n := by
  ext x
  simp only [Finset.mem_union, mem_letters, upperLabels, List.mem_toFinset]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have := c.bounds (List.mem_append_right _ hy)
      exact List.mem_range'_1.mpr (by omega)
    · have := c.bounds (List.mem_append_left _ hy)
      exact List.mem_range'_1.mpr (by omega)
  · intro hx
    have hh := List.mem_range'_1.mp hx
    have hm : x - 1 ∈ c.r ++ c.l :=
      c.perm.mem_iff.mpr (List.mem_range'_1.mpr (by omega))
    rcases List.mem_append.mp hm with hr | hl
    · exact Or.inr ⟨_, hr, by omega⟩
    · exact Or.inl ⟨_, hl, by omega⟩

private theorem exists_cut {n : Nat} (l r : Finset Nat)
    (hd : Disjoint l r) (hu : l ∪ r = upperLabels n) :
    ∃ c : Cut n, letters c.l = l ∧ letters c.r = r := by
  have bnd (s : Finset Nat) (hs : s ⊆ l ∪ r) : ∀ x ∈ s, 2 ≤ x := by
    intro x hx
    have h := hs hx
    rw [hu, upperLabels, List.mem_toFinset] at h
    exact (List.mem_range'_1.mp h).1
  let lower (s : Finset Nat) := (s.sort (· ≤ ·)).map (· - 1)
  have sorted (s : Finset Nat) (hs : ∀ x ∈ s, 2 ≤ x) : (lower s).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    apply ((Finset.sortedLT_sort s).pairwise).imp_of_mem
    intro a b ha hb hab
    have ha' := hs a ((Finset.mem_sort _).mp ha)
    have hb' := hs b ((Finset.mem_sort _).mp hb)
    omega
  have letter (s : Finset Nat) (hs : ∀ x ∈ s, 2 ≤ x) : letters (lower s) = s := by
    ext x
    rw [mem_letters]
    simp only [lower, List.mem_map, Finset.mem_sort]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
      have := hs z hz
      rwa [show x = z by omega]
    · intro hx
      exact ⟨x - 1, ⟨x, hx, rfl⟩, by have := hs x hx; omega⟩
  have hl := bnd l Finset.subset_union_left
  have hr := bnd r Finset.subset_union_right
  have hnd : (lower r ++ lower l).Nodup := by
    apply List.Nodup.append ((sorted _ hr).imp Nat.ne_of_lt) ((sorted _ hl).imp Nat.ne_of_lt)
    apply List.disjoint_left.mpr
    intro a ha hb
    apply (Finset.disjoint_left.mp hd : ∀ ⦃a⦄, a ∈ l → a ∈ r → False) (a := a + 1)
    · rw [← letter l hl]
      exact mem_letters.mpr ⟨_, hb, rfl⟩
    · rw [← letter r hr]
      exact mem_letters.mpr ⟨_, ha, rfl⟩
  refine ⟨⟨lower r, lower l, sorted _ hr, sorted _ hl, ?_⟩, letter _ hl, letter _ hr⟩
  apply (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr
  intro a
  simp only [List.mem_append, lower, List.mem_map, Finset.mem_sort]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hh : x ∈ l ∪ r := Finset.mem_union_right _ hx
      rw [hu, upperLabels, List.mem_toFinset] at hh
      have := List.mem_range'_1.mp hh
      exact List.mem_range'_1.mpr (by omega)
    · have hh : x ∈ l ∪ r := Finset.mem_union_left _ hx
      rw [hu, upperLabels, List.mem_toFinset] at hh
      have := List.mem_range'_1.mp hh
      exact List.mem_range'_1.mpr (by omega)
  · intro ha
    have hh := List.mem_range'_1.mp ha
    have h : a + 1 ∈ l ∪ r := by
      rw [hu, upperLabels, List.mem_toFinset]
      exact List.mem_range'_1.mpr (by omega)
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inr ⟨_, h, by omega⟩
    · exact Or.inl ⟨_, h, by omega⟩

def Cut.leftTree {n : Nat} (c : Cut n) : List Nat := c.l ++ [n + 1]

theorem Cut.sortedLeftTree {n : Nat} (c : Cut n) : c.leftTree.Pairwise (· < ·) := by
  rw [Cut.leftTree, List.pairwise_append]
  exact ⟨c.sortedL, by simp, fun a ha b hb => by
    simp only [List.mem_singleton] at hb
    have := c.bounds (List.mem_append_right _ ha)
    omega⟩

theorem Cut.sortedRightTree {n : Nat} (c : Cut n) : (0 :: c.r).Pairwise (· < ·) :=
  List.pairwise_cons.mpr ⟨fun _ ha => (c.bounds (List.mem_append_left _ ha)).1, c.sortedR⟩

theorem Cut.treePerm {n : Nat} (c : Cut n) :
    ((0 :: c.r) ++ c.leftTree).Perm (List.range (n + 2)) := by
  have h : List.range (n + 2) = (0 :: List.range' 1 n) ++ [n + 1] := by
    rw [show n + 2 = (n + 1) + 1 by omega, List.range_succ, List.range_eq_range',
      List.range'_succ]
  rw [h, Cut.leftTree]
  simpa only [List.cons_append, List.append_assoc] using
    (c.perm.cons 0).append_right [n + 1]

abbrev PT (n h : Nat) := {p : Avoiders n // AscentsAbove h p.val.val}
abbrev TT (n h : Nat) := {t : Trees n // h ≤ t.1.firstLeaf}

abbrev PermFiber {n : Nat} (c : Cut n) (h : Nat) :=
  {p : Avoiders (letters c.l).card × Avoiders (letters c.r).card //
    let L := restore (letters c.l) p.1.val
    let R := restore (letters c.r) p.2.val
    ShuffleBound L.val R.val ∧ AscentsAbove h (Splice L.val R.val)}

def Cut.join {n h : Nat} (c : Cut n) (p : PermFiber c h) : PT (n+1) h :=
  ⟨joinMin ⟨letters c.l, letters c.r, p.1.1, p.1.2, c.disjoint, c.union, p.2.1⟩, p.2.2⟩

noncomputable def permCutEquiv (n h : Nat) : (Σ c : Cut n, PermFiber c h) ≃ PT (n+1) h :=
  Equiv.ofBijective (fun p => p.1.join p.2) (by
    constructor
    · rintro ⟨c, p⟩ ⟨d, q⟩ e
      have hj := congrArg (fun w : PT (n+1) h => splitMin w.1) e
      simp only [Cut.join, splitMin_joinMin] at hj
      have el := congrArg MinSplit.leftLabels hj
      have er := congrArg MinSplit.rightLabels hj
      have ec : c = d := Cut.ext (letters_injective c.sortedR d.sortedR er)
        (letters_injective c.sortedL d.sortedL el)
      subst d
      congr 1
      apply Subtype.ext
      exact Prod.ext (eq_of_heq (MinSplit.mk.inj hj).2.2.1)
        (eq_of_heq (MinSplit.mk.inj hj).2.2.2)
    · intro w
      let p := splitMin w.1
      obtain ⟨c, hl, hr⟩ := exists_cut _ _ p.disjoint p.union
      have hs : AscentsAbove h (Splice (restore _ p.left.val).val (restore _ p.right.val).val) := by
        rw [← joinMin_word p, joinMin_splitMin]
        exact w.2
      change AscentsAbove h (Splice (restore _ (splitMin w.1).left.val).val
        (restore _ (splitMin w.1).right.val).val) at hs
      change letters c.l = (splitMin w.1).leftLabels at hl
      change letters c.r = (splitMin w.1).rightLabels at hr
      generalize he : splitMin w.1 = z at hl hr hs
      obtain ⟨l, r, L, R, hd, hu, hb⟩ := z
      change letters c.l = l at hl
      change letters c.r = r at hr
      subst l
      subst r
      let q : PermFiber c h := ⟨(L, R), hb, hs⟩
      refine ⟨⟨c,q⟩, Subtype.ext ?_⟩
      have he : (⟨letters c.l, letters c.r, L, R, c.disjoint, c.union, hb⟩ : MinSplit n) =
          splitMin w.1 := he.symm
      change joinMin _ = w.1
      rw [he, joinMin_splitMin])

abbrev TreeFiber {n : Nat} (c : Cut n) (h : Nat) :=
  {t : Tree // ProductTree (n+1) c.r c.leftTree t ∧ h ≤ t.firstLeaf}

noncomputable def treeCutEquiv (n h : Nat) : (Σ c : Cut n, TreeFiber c h) ≃ TT (n+1) h :=
  Equiv.ofBijective (fun p => ⟨⟨p.2.1, p.2.2.1.1⟩, p.2.2.2⟩) (by
    constructor
    · rintro ⟨c, t⟩ ⟨d, v⟩ e
      have he := congrArg (fun z : TT (n+1) h => z.1.1) e
      obtain ⟨u₁, v₁, hd₁, hr₁, hl₁⟩ := t.2.1.2
      obtain ⟨u₂, v₂, hd₂, hr₂, hl₂⟩ := v.2.1.2
      have hd := Option.some.inj (hd₁.symm.trans ((congrArg detachRight he).trans hd₂))
      have hu : u₁ = u₂ := congrArg Prod.fst hd
      have hv : v₁ = v₂ := congrArg Prod.snd hd
      rw [← hu] at hr₂
      rw [← hv] at hl₂
      have er := (u₁.sortedLabels_unique hr₁ c.sortedRightTree).symm.trans
        (u₁.sortedLabels_unique hr₂ d.sortedRightTree)
      have el := (v₁.sortedLabels_unique hl₁ c.sortedLeftTree).symm.trans
        (v₁.sortedLabels_unique hl₂ d.sortedLeftTree)
      have ec : c = d := Cut.ext (List.cons.inj er).2 (List.append_cancel_right el)
      subst d
      exact congrArg (Sigma.mk c) (Subtype.ext he)
    · intro t
      obtain ⟨u, v, r, l, hd, hur, hvl, hsr, hsl, hp, hlast, ht⟩ :=
        t.1.2.canonical_cut (by omega)
      obtain ⟨ls, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
      have pp : (r ++ ls).Perm (List.range' 1 n) := by
        have he : List.range (n + 1 + 1) = (0 :: List.range' 1 n) ++ [n + 1] := by
          rw [List.range_succ, List.range_eq_range', List.range'_succ]
        rw [he] at hp
        have hp' : (0 :: (r ++ ls)).Perm (0 :: List.range' 1 n) := by
          apply (List.perm_append_right_iff [n+1]).mp
          simpa only [List.cons_append, List.append_assoc] using hp
        exact List.Perm.cons_inv hp'
      let c : Cut n := ⟨r, ls, (List.pairwise_cons.mp hsr).2,
        (List.pairwise_append.mp hsl).1, pp⟩
      exact ⟨⟨c, ⟨t.1.1, ht, t.2⟩⟩, Subtype.ext (Subtype.ext rfl)⟩)

end D5.S3.Combinatorics.Permutation.LinFu
