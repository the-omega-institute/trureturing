/- GID: D5/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/SemiBaxter/AdjacentSwap
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.List.Permutation, mathlib/module/Mathlib.Logic.Relation]
   utility: none
   digest: Adjacent-swap normalization equates the counts of 2-41-3 and 2-14-3 avoiders. -/

import D5.S3.Combinatorics.WeakAscent.WeakAscentDefs
import Mathlib.Data.List.Permutation
import Mathlib.Logic.Relation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.SemiBaxter.AdjacentSwap

open D5.S3.Combinatorics.WeakAscent.WeakAscentDefs
open Relation

def ContainsV2143 (p : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j + 1 < k ∧ k < p.length ∧
    p.getD j 0 < p.getD i 0 ∧ p.getD i 0 < p.getD k 0 ∧
      p.getD k 0 < p.getD (j + 1) 0

def avoiding (contains : List ℕ → Prop) (n : ℕ) : Set (List ℕ) :=
  {p | p.Perm (List.range' 1 n) ∧ ¬ contains p}

private def Witness (before after : List ℕ) (lo hi : ℕ) : Prop :=
  ∃ x ∈ before, ∃ y ∈ after, lo < x ∧ x < y ∧ y < hi

private theorem ascending_overlap (before after : List ℕ) {a b c : ℕ}
    (hab : a < b) (hbc : b < c)
    (first : Witness before (c :: after) a b)
    (second : Witness (before ++ [a]) after b c) :
    Witness before after a b ∧ Witness before after b c ∧ Witness before after a c := by
  obtain ⟨x, hx, y, hy, hax, hxy, hyb⟩ := first
  obtain ⟨u, hu, v, hv, hbu, huv, hvc⟩ := second
  have hy' : y ∈ after := by
    rcases List.mem_cons.mp hy with heq | hmem
    · omega
    · exact hmem
  have hu' : u ∈ before := by
    rcases List.mem_append.mp hu with hmem | hlast
    · exact hmem
    · simp only [List.mem_singleton] at hlast
      omega
  exact ⟨⟨x, hx, y, hy', hax, hxy, hyb⟩, ⟨u, hu', v, hv, hbu, huv, hvc⟩,
    ⟨x, hx, y, hy', hax, hxy, hyb.trans hbc⟩⟩

private theorem descending_overlap (before after : List ℕ) {a b c : ℕ}
    (hab : a < b) (hbc : b < c)
    (first : Witness before (a :: after) b c)
    (second : Witness (before ++ [c]) after a b) :
    Witness before after a b ∧ Witness before after b c ∧ Witness before after a c := by
  obtain ⟨u, hu, v, hv, hbu, huv, hvc⟩ := first
  obtain ⟨x, hx, y, hy, hax, hxy, hyb⟩ := second
  have hv' : v ∈ after := by
    rcases List.mem_cons.mp hv with heq | hmem
    · omega
    · exact hmem
  have hx' : x ∈ before := by
    rcases List.mem_append.mp hx with hmem | hlast
    · exact hmem
    · simp only [List.mem_singleton] at hlast
      omega
  exact ⟨⟨x, hx', y, hy, hax, hxy, hyb⟩, ⟨u, hu, v, hv', hbu, huv, hvc⟩,
    ⟨x, hx', y, hy, hax, hxy, hyb.trans hbc⟩⟩

/-- The direction chooses which adjacent pairs can be swapped. -/
private def inOrder (up : Bool) (a b : ℕ) : Bool :=
  if up then decide (a < b) else decide (b < a)

private inductive Step (up : Bool) : List ℕ → List ℕ → List ℕ → Prop
  | head {before after : List ℕ} {a b : ℕ} :
      inOrder up a b → Witness before after (min a b) (max a b) →
      Step up before (a :: b :: after) (b :: a :: after)
  | tail {before p q : List ℕ} (a : ℕ) :
      Step up (before ++ [a]) p q → Step up before (a :: p) (a :: q)

private theorem Witness.mono {before after before' after' : List ℕ} {lo hi : ℕ}
    (h : Witness before after lo hi) (left : before ⊆ before') (right : after ⊆ after') :
    Witness before' after' lo hi := by
  obtain ⟨x, hx, y, hy, h₁, h₂, h₃⟩ := h
  exact ⟨x, left hx, y, right hy, h₁, h₂, h₃⟩

private theorem Step.perm {up : Bool} {before p q : List ℕ} (h : Step up before p q) :
    p.Perm q := by
  induction h with
  | head => exact List.Perm.swap ..
  | tail a _ ih => exact ih.cons a

private theorem Step.reverse {up : Bool} {before p q : List ℕ} (h : Step up before p q) :
    Step (!up) before q p := by
  induction h with
  | head horder hw =>
      apply Step.head
      · cases up <;> exact horder
      · simpa only [min_comm, max_comm] using hw
  | tail a _ ih => exact Step.tail a ih

private theorem Step.perm_prefix {up : Bool} {before before' p q : List ℕ}
    (h : Step up before p q) (e : before.Perm before') : Step up before' p q := by
  induction h generalizing before' with
  | head horder hw => exact Step.head horder (hw.mono e.subset (fun _ h => h))
  | tail a _ ih => exact Step.tail a (ih (e.append_right [a]))

private theorem swap_with_tail {up : Bool} {before p q : List ℕ} (a : ℕ)
    (h : ReflTransGen (Step up (before ++ [a])) p q) :
    ReflTransGen (Step up before) (a :: p) (a :: q) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Step.tail a hstep)

private theorem overlap_witnesses {up : Bool} {before after : List ℕ} {a b c : ℕ}
    (hab : inOrder up a b) (hbc : inOrder up b c)
    (first : Witness before (c :: after) (min a b) (max a b))
    (second : Witness (before ++ [a]) after (min b c) (max b c)) :
    inOrder up a c ∧ Witness before after (min a b) (max a b) ∧
      Witness before after (min b c) (max b c) ∧
      Witness before after (min a c) (max a c) := by
  cases up
  · have hab' : b < a := of_decide_eq_true hab
    have hbc' : c < b := of_decide_eq_true hbc
    simp only [min_eq_right (le_of_lt hab'), max_eq_left (le_of_lt hab'),
      min_eq_right (le_of_lt hbc'), max_eq_left (le_of_lt hbc')] at first second
    obtain ⟨hcb, hba, hca⟩ := descending_overlap before after hbc' hab' first second
    have hlt := hbc'.trans hab'
    simpa [inOrder, hab', hbc', hlt, min_eq_right (le_of_lt hab'),
      max_eq_left (le_of_lt hab'), min_eq_right (le_of_lt hbc'), max_eq_left (le_of_lt hbc'),
      min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] using And.intro hba ⟨hcb, hca⟩
  · have hab' : a < b := of_decide_eq_true hab
    have hbc' : b < c := of_decide_eq_true hbc
    simp only [min_eq_left (le_of_lt hab'), max_eq_right (le_of_lt hab'),
      min_eq_left (le_of_lt hbc'), max_eq_right (le_of_lt hbc')] at first second
    have hlt := hab'.trans hbc'
    simpa [inOrder, hab', hbc', hlt, min_eq_left (le_of_lt hab'),
      max_eq_right (le_of_lt hab'), min_eq_left (le_of_lt hbc'), max_eq_right (le_of_lt hbc'),
      min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using
        ascending_overlap before after hab' hbc' first second

private theorem head_tail_join {up : Bool} {before after q : List ℕ} {a b : ℕ}
    (hab : inOrder up a b) (hw : Witness before after (min a b) (max a b))
    (h : Step up (before ++ [a]) (b :: after) q) :
    Join (ReflTransGen (Step up before)) (b :: a :: after) (a :: q) := by
  cases h with
  | head hbc hsecond =>
      rename_i rest c
      obtain ⟨hac, wab, wbc, wac⟩ := overlap_witnesses hab hbc hw hsecond
      have extendLeft : ∀ x : ℕ, before ⊆ before ++ [x] :=
        fun _ _ hm => List.mem_append_left _ hm
      have extendRight : ∀ x : ℕ, rest ⊆ x :: rest :=
        fun _ _ hm => List.mem_cons_of_mem _ hm
      refine ⟨c :: b :: a :: rest, ?_, ?_⟩
      · exact (ReflTransGen.single (Step.tail b (Step.head hac
          (wac.mono (extendLeft b) (fun _ h => h))))).tail
            (Step.head hbc (wbc.mono (fun _ h => h) (extendRight a)))
      · exact (ReflTransGen.single (Step.head hac
          (wac.mono (fun _ h => h) (extendRight b)))).tail
            (Step.tail c (Step.head hab (wab.mono (extendLeft c) (fun _ h => h))))
  | tail _ h =>
      have e : (before ++ [a] ++ [b]).Perm (before ++ [b] ++ [a]) := by
        simpa only [List.append_assoc, List.singleton_append] using
          (List.Perm.swap b a []).append_left before
      exact ⟨b :: a :: _, .single (Step.tail b (Step.tail a (h.perm_prefix e))),
        .single (Step.head hab (hw.mono (fun _ h => h) h.perm.subset))⟩

private theorem local_join {up : Bool} {before p q r : List ℕ}
    (hpq : Step up before p q) (hpr : Step up before p r) :
    Join (ReflTransGen (Step up before)) q r := by
  induction hpq generalizing r with
  | head hab hw =>
      cases hpr with
      | head => exact ⟨_, .refl, .refl⟩
      | tail _ h => exact head_tail_join hab hw h
  | tail a h ih =>
      cases hpr with
      | head hab hw =>
          obtain ⟨z, hz₁, hz₂⟩ := head_tail_join hab hw h
          exact ⟨z, hz₂, hz₁⟩
      | tail _ h' =>
          obtain ⟨z, hz₁, hz₂⟩ := ih h'
          exact ⟨a :: z, swap_with_tail a hz₁, swap_with_tail a hz₂⟩

private def pairCount (up : Bool) : List ℕ → ℕ
  | [] => 0
  | a :: rest => rest.countP (inOrder up a) + pairCount up rest

private theorem Step.decreases {up : Bool} {before p q : List ℕ}
    (h : Step up before p q) : pairCount up q < pairCount up p := by
  induction h with
  | @head _ after a b hab _ =>
      have hba : ¬ inOrder up b a := by
        cases up <;> simp [inOrder] at hab ⊢ <;> omega
      simp only [pairCount, List.countP_cons_of_pos hab, List.countP_cons_of_neg hba]
      omega
  | tail a h ih =>
      simp only [pairCount, h.perm.countP_eq (inOrder up a)]
      omega

/-- One-step reductions are well-founded when read from target to source. -/
private theorem swap_wf (up : Bool) : WellFounded (fun q p => Step up [] p q) :=
  Subrelation.wf (fun h => Step.decreases h) (measure (pairCount up)).wf

private def Terminal {α : Type} (r : α → α → Prop) (a : α) : Prop :=
  ∀ b, ¬ r a b

private theorem terminal_target {α : Type} {r : α → α → Prop} {a b : α}
    (ht : Terminal r a) (h : ReflTransGen r a b) : a = b := by
  rcases h.cases_head with e | ⟨c, hac, _⟩
  · exact e
  · exact False.elim (ht c hac)

private theorem terminal_exists {α : Type} {r : α → α → Prop}
    (wf : WellFounded (fun b a => r a b)) (a : α) :
    ∃ b, ReflTransGen r a b ∧ Terminal r b := by
  classical
  induction a using wf.induction with
  | h a ih =>
      by_cases ht : Terminal r a
      · exact ⟨a, .refl, ht⟩
      · obtain ⟨b, hab⟩ := not_forall.mp ht
        obtain ⟨c, hbc, hc⟩ := ih b (not_not.mp hab)
        exact ⟨c, hbc.head (not_not.mp hab), hc⟩

/-- Well-founded induction joins the two first steps and compares their terminal descendants. -/
private theorem terminal_unique {α : Type} {r : α → α → Prop}
    (wf : WellFounded (fun b a => r a b))
    (join : ∀ {a b c}, r a b → r a c → Join (ReflTransGen r) b c) (a : α) :
    ∀ {b c}, ReflTransGen r a b → Terminal r b →
      ReflTransGen r a c → Terminal r c → b = c := by
  induction a using wf.induction with
  | h a ih =>
      intro b c hab hb hac hc
      rcases hab.cases_head with rfl | ⟨b', h₁, hb'b⟩
      · exact terminal_target hb hac
      rcases hac.cases_head with rfl | ⟨c', h₂, hc'c⟩
      · exact (terminal_target hc hab).symm
      obtain ⟨d, hbd, hcd⟩ := join h₁ h₂
      obtain ⟨e, hde, he⟩ := terminal_exists wf d
      exact (ih b' h₁ hb'b hb (hbd.trans hde) he).trans
        (ih c' h₂ hc'c hc (hcd.trans hde) he).symm

private noncomputable def normalize (up : Bool) (p : List ℕ) : List ℕ :=
  (terminal_exists (swap_wf up) p).choose

private theorem normalize_spec (up : Bool) (p : List ℕ) :
    ReflTransGen (Step up []) p (normalize up p) ∧
      Terminal (Step up []) (normalize up p) :=
  (terminal_exists (swap_wf up) p).choose_spec

private theorem normalize_terminal {up : Bool} {p : List ℕ} (h : Terminal (Step up []) p) :
    normalize up p = p :=
  terminal_unique (swap_wf up) local_join p (normalize_spec up p).1
    (normalize_spec up p).2 .refl h

private theorem normalize_edge {up : Bool} {p q : List ℕ} (h : Step up [] p q) :
    normalize up p = normalize up q :=
  terminal_unique (swap_wf up) local_join p (normalize_spec up p).1
    (normalize_spec up p).2 ((normalize_spec up q).1.head h) (normalize_spec up q).2

private theorem opposite_normalize_path {up : Bool} {p q : List ℕ}
    (h : ReflTransGen (Step up []) p q) : normalize (!up) p = normalize (!up) q := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (normalize_edge hstep.reverse).symm

private theorem path_perm {up : Bool} {p q : List ℕ}
    (h : ReflTransGen (Step up []) p q) : p.Perm q := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans hstep.perm

/-- Read the adjacent pair by separating its prefix and suffix. -/
private theorem Step.source_split {up : Bool} {before p q : List ℕ} (h : Step up before p q) :
    ∃ (pre suffix : List ℕ) (a b : ℕ), p = pre ++ a :: b :: suffix ∧
      inOrder up a b ∧ Witness (before ++ pre) suffix (min a b) (max a b) := by
  induction h with
  | @head before after a b hab hw =>
      exact ⟨[], after, a, b, rfl, hab, by simpa only [List.append_nil] using hw⟩
  | tail a _ ih =>
      obtain ⟨pre, suffix, b, c, rfl, hbc, hw⟩ := ih
      exact ⟨a :: pre, suffix, b, c, rfl, hbc,
        by simpa only [List.append_assoc, List.singleton_append] using hw⟩

private theorem swap_at {up : Bool} (pre : List ℕ) {before after : List ℕ} {a b : ℕ}
    (hab : inOrder up a b) (hw : Witness (before ++ pre) after (min a b) (max a b)) :
    Step up before (pre ++ a :: b :: after) (pre ++ b :: a :: after) := by
  induction pre generalizing before with
  | nil => exact Step.head hab (by simpa only [List.append_nil] using hw)
  | cons x pre ih =>
      exact Step.tail x (ih (by simpa only [List.append_assoc, List.singleton_append] using hw))

private def ContainsMiddle (up : Bool) (p : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j + 1 < k ∧ k < p.length ∧
    inOrder up (p.getD j 0) (p.getD (j + 1) 0) ∧
    min (p.getD j 0) (p.getD (j + 1) 0) < p.getD i 0 ∧
    p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < max (p.getD j 0) (p.getD (j + 1) 0)

private theorem has_step_iff_middle (up : Bool) (p : List ℕ) :
    (∃ q, Step up [] p q) ↔ ContainsMiddle up p := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨pre, suffix, a, b, rfl, hab, hw⟩ := hq.source_split
    simp only [List.nil_append] at hw
    obtain ⟨x, hx, y, hy, hlow, hxy, hhigh⟩ := hw
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨k, hk, hyk⟩ := List.mem_iff_getElem.mp hy
    let j := pre.length
    have ha : (pre ++ a :: b :: suffix).getD j 0 = a := by
      rw [List.getD_append_right _ _ _ _ (by rfl)]
      simp [j]
    have hb : (pre ++ a :: b :: suffix).getD (j + 1) 0 = b := by
      rw [List.getD_append_right _ _ _ _ (by dsimp [j]; omega)]
      rw [show j + 1 - pre.length = 1 by dsimp [j]; omega]
      rfl
    have hx' : (pre ++ a :: b :: suffix).getD i 0 = x := by
      rw [List.getD_append _ _ _ _ hi, List.getD_eq_getElem pre 0 hi, hxi]
    have hy' : (pre ++ a :: b :: suffix).getD (j + 2 + k) 0 = y := by
      rw [List.getD_append_right _ _ _ _ (by dsimp [j]; omega)]
      rw [show j + 2 + k - pre.length = k + 2 by dsimp [j]; omega]
      change suffix.getD k 0 = y
      rw [List.getD_eq_getElem suffix 0 hk, hyk]
    refine ⟨i, j, j + 2 + k, hi, by omega, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons]
      dsimp [j]
      omega
    · rw [ha, hb, hx', hy']
      exact ⟨hab, hlow, hxy, hhigh⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hab, hlow, hxy, hhigh⟩
    have hj : j < p.length := by omega
    have hj' : j + 1 < p.length := by omega
    let a := p.getD j 0
    let b := p.getD (j + 1) 0
    have hsplit : p.take j ++ a :: b :: p.drop (j + 2) = p := by
      conv_rhs =>
        rw [← List.take_append_drop j p, List.drop_eq_getElem_cons hj,
          List.drop_eq_getElem_cons hj']
      dsimp only [a, b]
      rw [List.getD_eq_getElem p 0 hj, List.getD_eq_getElem p 0 hj']
    have hx : p.getD i 0 ∈ p.take j := by
      apply List.mem_take_iff_getElem.mpr
      exact ⟨i, by omega, (List.getD_eq_getElem p 0 (by omega)).symm⟩
    have hy : p.getD k 0 ∈ p.drop (j + 2) := by
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨k - (j + 2), by omega, ?_⟩
      simp only [show j + 2 + (k - (j + 2)) = k by omega, List.getD_eq_getElem p 0 hk]
    have hw : Witness ([] ++ p.take j) (p.drop (j + 2)) (min a b) (max a b) :=
      ⟨_, by simpa only [List.nil_append] using hx, _, hy, hlow, hxy, hhigh⟩
    exact ⟨_, hsplit ▸ swap_at (p.take j) hab hw⟩

private theorem middle_ascending (p : List ℕ) : ContainsMiddle true p ↔ ContainsV2143 p := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hk, hab, hlo, hxy, hhi⟩
    have h : p.getD j 0 < p.getD (j + 1) 0 := of_decide_eq_true hab
    rw [min_eq_left (le_of_lt h)] at hlo
    rw [max_eq_right (le_of_lt h)] at hhi
    exact ⟨i, j, k, hij, hjk, hk, hlo, hxy, hhi⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hlo, hxy, hhi⟩
    have h := hlo.trans (hxy.trans hhi)
    exact ⟨i, j, k, hij, hjk, hk, decide_eq_true h,
      by rwa [min_eq_left (le_of_lt h)], hxy, by rwa [max_eq_right (le_of_lt h)]⟩

private theorem middle_descending (p : List ℕ) : ContainsMiddle false p ↔ ContainsV2413 p := by
  constructor
  · rintro ⟨i, j, k, hij, hjk, hk, hab, hlo, hxy, hhi⟩
    have h : p.getD (j + 1) 0 < p.getD j 0 := of_decide_eq_true hab
    rw [min_eq_right (le_of_lt h)] at hlo
    rw [max_eq_left (le_of_lt h)] at hhi
    exact ⟨i, j, k, hij, hjk, hk, hlo, hxy, hhi⟩
  · rintro ⟨i, j, k, hij, hjk, hk, hlo, hxy, hhi⟩
    have h := hlo.trans (hxy.trans hhi)
    exact ⟨i, j, k, hij, hjk, hk, decide_eq_true h,
      by rwa [min_eq_right (le_of_lt h)], hxy, by rwa [max_eq_left (le_of_lt h)]⟩

private theorem terminal_ascending (p : List ℕ) :
    Terminal (Step true []) p ↔ ¬ ContainsV2143 p := by
  rw [Terminal, ← not_exists, has_step_iff_middle, middle_ascending]

private theorem terminal_descending (p : List ℕ) :
    Terminal (Step false []) p ↔ ¬ ContainsV2413 p := by
  rw [Terminal, ← not_exists, has_step_iff_middle, middle_descending]

/-- The two directed normalizations restrict to inverse maps on the avoiders. -/
private noncomputable def avoiderEquiv (n : ℕ) :
    (permAvoiders n : Type) ≃ (avoiding ContainsV2143 n : Type) where
  toFun p := ⟨normalize true p.1, (path_perm (normalize_spec true p.1).1).symm.trans p.2.1,
    (terminal_ascending _).mp (normalize_spec true p.1).2⟩
  invFun p := ⟨normalize false p.1, (path_perm (normalize_spec false p.1).1).symm.trans p.2.1,
    (terminal_descending _).mp (normalize_spec false p.1).2⟩
  left_inv p := Subtype.ext (by
    have he := opposite_normalize_path (normalize_spec true p.1).1
    exact he.symm.trans (normalize_terminal ((terminal_descending _).mpr p.2.2)))
  right_inv p := Subtype.ext (by
    have he := opposite_normalize_path (normalize_spec false p.1).1
    exact he.symm.trans (normalize_terminal ((terminal_ascending _).mpr p.2.2)))

/-- The vincular patterns `2-41-3` and `2-14-3` are Wilf-equivalent in every size. -/
theorem middle_patterns_ncard (n : ℕ) :
    (permAvoiders n).ncard = (avoiding ContainsV2143 n).ncard :=
  Set.ncard_congr' (avoiderEquiv n)

end D5.S3.Combinatorics.Permutation.SemiBaxter.AdjacentSwap
