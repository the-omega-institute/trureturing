/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/ThresholdCorrection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/ThresholdCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A threshold correction and its inverse transport weighted slot statistics. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.UnaryMask

/-! A threshold correction and its inverse transport weighted slot statistics. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

def swapRoot (x : Word) : Word :=
  match x.ops with
  | [] => x
  | a :: rest =>
    if x.root = 1 ∧ a.slot = 1 ∧ 1 < a.degree then
      ⟨a.degree, B :: rest⟩
    else if 1 < x.root ∧ a = B then
      ⟨1, ⟨1, x.root⟩ :: rest⟩
    else x

private theorem target_replace_first {m p k l : Nat} {a b : Op} {xs : List Op}
    (h : Target m p ⟨k, a :: xs⟩) (hb : Internal b) (hbFit : Fits l b)
    (hw : next k a = next l b) : Target m p ⟨l, b :: xs⟩ := by
  refine ⟨⟨⟨hbFit, hw ▸ h.1.1.2⟩, ?_⟩, h.2.1, h.2.2.1, ?_⟩
  · change width (next l b) xs = 0
    rw [← hw]
    exact h.1.2
  · have hpre := h.2.2.2
    intro c hc
    change c ∈ b :: xs.take p at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hb
    · exact hpre c (List.mem_cons_of_mem _ hc)

@[simp] private theorem leaf_cons_internal {a : Op} (ha : Internal a) (xs : List Op) :
    leaves (a :: xs) = leaves xs := by
  simp [leaves, internal_ne_F ha]

@[simp] private theorem firstB_cons (a : Op) (xs : List Op) :
    firstB (a :: xs) = if a = B then 1 else 0 := by
  by_cases h : a = B <;> simp [firstB, unary, h]

theorem branch_cons (a : Op) (xs : List Op) :
    branches (a :: xs) = (if 2 ≤ a.degree then 1 else 0) + branches xs := by
  by_cases h : 2 ≤ a.degree <;> simp [branches, h, Nat.add_comm]

private theorem swapRoot_single {d : Nat} (hd : 1 < d) (xs : List Op) :
    swapRoot ⟨1, ⟨1, d⟩ :: xs⟩ = ⟨d, B :: xs⟩ := by
  simp [swapRoot, hd]

private theorem swapRoot_branch {d : Nat} (hd : 1 < d) (xs : List Op) :
    swapRoot ⟨d, B :: xs⟩ = ⟨1, ⟨1, d⟩ :: xs⟩ := by
  simp [swapRoot, show d ≠ 1 by omega, hd]

private theorem swapRoot_spec {m p : Nat} {x : Word} (h : Target m p x) :
    Target m p (swapRoot x) ∧ swapRoot (swapRoot x) = x ∧
    leaves (swapRoot x).ops = leaves x.ops ∧
    (swapRoot x).ops.drop (p + 1) = x.ops.drop (p + 1) ∧
    1 + branches (swapRoot x).ops =
      (if 2 ≤ x.root then 1 else 0) + branches x.ops + firstB x.ops := by
  have hp := h.2.2.1
  have hm := h.2.1
  have hne : x.ops ≠ [] := by intro e; simp [e] at hm; omega
  have hroot := legal_root_pos h.1 hne
  obtain ⟨k, xs⟩ := x
  cases xs with
  | nil => exact (hne rfl).elim
  | cons a xs =>
    have hFit : Fits k a := h.1.1.1
    have ha : Internal a := h.2.2.2 a List.mem_cons_self
    change 0 < k at hroot
    by_cases hk : k = 1
    · subst k
      have hslot : a.slot = 1 := by
        obtain ⟨hlo, hhi, _⟩ := hFit
        omega
      by_cases hb : a = B
      · subst a
        have hs : swapRoot ⟨1, B :: xs⟩ = ⟨1, B :: xs⟩ := by simp [swapRoot, B]
        rw [hs, hs]
        exact ⟨h, rfl, rfl, rfl, by
          change 1 + branches (B :: xs) = (if 2 ≤ 1 then 1 else 0) + branches (B :: xs) +
            firstB (B :: xs)
          simp [firstB_cons]; omega⟩
      · have hdeg : 1 < a.degree := by
          by_contra! hle
          have he : a.degree = 1 := by omega
          exact hb (by cases a; simp_all [B])
        have hrepresent : a = ⟨1, a.degree⟩ := by cases a; simp_all
        have hswap : swapRoot ⟨1, a :: xs⟩ = ⟨a.degree, B :: xs⟩ := by
          simp [swapRoot, hslot, hdeg]
        rw [hswap]
        have htwo : 2 ≤ a.degree := by omega
        refine ⟨target_replace_first h (by decide) (by simp [Fits, B]; omega) (by
          rw [next_B]; simp [next]; omega), ?_, ?_, rfl, ?_⟩
        · rw [swapRoot_branch hdeg]
          rw [← hrepresent]
        · rw [leaf_cons_internal (a := B) (by decide), leaf_cons_internal ha]
        · simp [firstB_cons, hb]
          simp [branch_cons, htwo, B]
    · have hk' : 1 < k := by omega
      have htwo : 2 ≤ k := by omega
      by_cases hb : a = B
      · subst a
        rw [swapRoot_branch hk']
        have hd : Internal ⟨1, k⟩ := by omega
        refine ⟨target_replace_first h hd (by simp [Fits]) (by
          rw [next_B]; simp [next]; omega), swapRoot_single hk' xs, ?_, rfl, ?_⟩
        · rw [leaf_cons_internal hd, leaf_cons_internal (a := B) (by decide)]
        · simp [branch_cons, B, firstB_cons, htwo]; omega
      · have hs : swapRoot ⟨k, a :: xs⟩ = ⟨k, a :: xs⟩ := by
          simp [swapRoot, hk, hb]
        rw [hs, hs]
        exact ⟨h, rfl, rfl, rfl, by simp [firstB_cons, htwo, hb]⟩

private theorem move_stats {m p : Nat} {x : Word} (h : A m p x) :
    (move p x).root = x.root ∧ leaves (move p x).ops = leaves x.ops ∧
    branches (move p x).ops = branches x.ops ∧
    unary ((move p x).ops.drop p) = unary (x.ops.drop p) := by
  obtain ⟨pre, r, ys, hp, _, hs, hx, _, _, _, _⟩ := source_move_split h
  have hmove : move p x = ⟨x.root, pre ++ (ys ++ List.replicate r F)⟩ := by
    have hh : x = ⟨x.root, pre ++ (List.replicate r F ++ ys)⟩ := by cases x; simp_all
    conv_lhs => rw [hh, move_on_split hp hs]
  have hperm : (ys ++ List.replicate r F).Perm (List.replicate r F ++ ys) :=
    List.perm_append_comm
  have hp' : (pre ++ (ys ++ List.replicate r F)).Perm x.ops := hx ▸ hperm.append_left pre
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact hmove ▸ hp'.count_eq F
  · exact hmove ▸ (hp'.filter (fun a : Op => decide (2 ≤ a.degree))).length_eq
  · simp only [hmove, hx, List.drop_left' hp, unary]
    exact hperm.count_eq B

private theorem unary_drop_split {p : Nat} {xs : List Op} (h : p < xs.length) :
    unary (xs.drop p) = unary (xs.drop (p + 1)) + (if xs[p] = B then 1 else 0) := by
  calc
    unary (xs.drop p) = unary (xs[p] :: xs.drop (p + 1)) :=
      congrArg unary (List.drop_eq_getElem_cons h)
    _ = _ := by
      unfold unary
      by_cases he : xs[p] = B
      · rw [ite_eq_left he, he, List.count_cons_self]
      · rw [ite_eq_right he, List.count_cons_of_ne he]
        rfl

def correction : Nat → Word → Word
  | 0 => id
  | p + 1 => fun x => swapRoot (turn p p (move p x))

def inverse : Nat → Word → Word
  | 0 => id
  | p + 1 => fun x => restore p (turn p 1 (swapRoot x))

theorem correction_target {m p : Nat} {x : Word} (h : A m p x) :
    Target m p (correction (p + 1) x) :=
  (swapRoot_spec (turn_target p (move_target h))).1

theorem inverse_source {m p : Nat} {x : Word} (h : Target m p x) :
    A m p (inverse (p + 1) x) :=
  restore_source (turn_target 1 (swapRoot_spec h).1)

theorem inverse_correction {m p : Nat} {x : Word} (h : A m p x) :
    inverse (p + 1) (correction (p + 1) x) = x := by
  have hMove := move_target h
  have hlen : p < (move p x).ops.length := hMove.2.2.1.trans_eq hMove.2.1.symm
  change restore p (turn p 1 (swapRoot (swapRoot (turn p p (move p x))))) = x
  rw [(swapRoot_spec (turn_target p hMove)).2.1, turn_comp hlen rfl, restore_move h]

theorem correction_inverse {m p : Nat} {x : Word} (h : Target m p x) :
    correction (p + 1) (inverse (p + 1) x) = x := by
  have hSwap := (swapRoot_spec h).1
  have hlen : p < (swapRoot x).ops.length := hSwap.2.2.1.trans_eq hSwap.2.1.symm
  change swapRoot (turn p p (move p (restore p (turn p 1 (swapRoot x))))) = x
  rw [move_restore (turn_target 1 hSwap), turn_comp hlen (by omega), (swapRoot_spec h).2.1]

theorem correction_leaves {m p : Nat} {x : Word} (h : A m p x) :
    leaves (correction (p + 1) x).ops = leaves x.ops := by
  change leaves (swapRoot (turn p p (move p x))).ops = _
  rw [(swapRoot_spec (turn_target p (move_target h))).2.2.1]
  exact ((turn_perm p p (move p x)).count_eq F).trans (move_stats h).2.1

theorem correction_stat {m p : Nat} {x : Word} (h : A m p x) :
    D (p + 1) (correction (p + 1) x) = C (p + 1) x := by
  let y := move p x
  let z := turn p p y
  have hy : Target m p y := move_target h
  have hyLen : p < y.ops.length := hy.2.2.1.trans_eq hy.2.1.symm
  have hz := swapRoot_spec (turn_target p hy)
  have hturn := turn_split (n := p) hyLen
  have hbranches : branches z.ops = branches y.ops :=
    ((turn_perm p p y).filter (fun a : Op => decide (2 ≤ a.degree))).length_eq
  obtain ⟨hroot, _, hbranch, hunary⟩ := move_stats h
  change D (p + 1) (swapRoot z) = C (p + 1) x
  simp only [D, C, Nat.add_sub_cancel, Nat.succ_ne_zero, and_false, or_false]
  rw [hz.2.2.2.1, hz.2.2.2.2]
  change ((if 2 ≤ y.root then 1 else 0) + branches z.ops + firstB z.ops) +
    unary (z.ops.drop (p + 1)) = _
  rw [hbranches, hbranch, hroot, hturn.2, turn_firstB hyLen, ← hunary, unary_drop_split hyLen]
  omega

theorem correction_zero_stat {x : Word} (h : Legal x) (hne : x.ops ≠ []) :
    D 0 (correction 0 x) = C 0 x := by
  have hpos := legal_root_pos h hne
  have hr : 2 ≤ x.root ∨ x.root = 1 := by omega
  simp [D, C, correction, hr]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
