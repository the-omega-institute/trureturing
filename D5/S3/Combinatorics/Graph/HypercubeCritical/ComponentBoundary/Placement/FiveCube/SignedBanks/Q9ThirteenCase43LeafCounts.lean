/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase43LeafCounts
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case43-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Six symmetric receiver counts exclude a full two-mode five-leaf profile. -/

import Mathlib.Data.List.Sym
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The six leaf receiver counts for the two red modes of Case 43 are symmetric in the five
free axes. The symmetric power records only the multiset of pairs on the leaves. -/

set_option autoImplicit false

namespace Q9ThirteenCase43LeafCounts

abbrev Pair := ZMod 3 × ZMod 3

/-- The four linear forms in the two red leaf values. -/
def coefficient (k : Fin 4) (a : Pair) : ZMod 3 :=
  ![a.1, a.2, a.1 + a.2, a.1 - a.2] k

/-- At a leaf, free neighbours include the centre if the sum is nonzero,
and the double flips whose other leaf has a different coefficient.
The remaining neighbours come from the indicated transverse forms. -/
def receiver (profile : Multiset Pair) (a : Pair) (k : Fin 4)
    (incoming : List (Fin 4)) : Nat :=
  (profile.map (fun b => if coefficient k b ≠ coefficient k a then 1 else 0)).sum +
    (if (profile.map (coefficient k)).sum ≠ 0 then 1 else 0) +
    incoming.countP (fun j => decide (coefficient j a ≠ 0))

/-- The free form and the incoming transverse forms for each selected receiver. -/
def row (r : Fin 6) : Fin 4 × List (Fin 4) :=
  ![(0, [0]), (1, [1]), (2, [2]), (3, [2, 0]), (3, [2, 1]), (3, [0, 1])] r

private def alphabet : List Pair :=
  (List.finRange 9).map fun i => ((i.val / 3 : Nat), (i.val % 3 : Nat))

private theorem mem_alphabet : ∀ a b : ZMod 3, (a, b) ∈ alphabet := by
  decide +kernel

private def profiles {α : Type} : (n : Nat) → List α → List (Sym α n)
  | 0 => fun _ => [.nil]
  | n + 1 => List.rec [] fun a l tail =>
      ((profiles n (a :: l)).map (Sym.cons a)) ++ tail

private theorem complete_sym {α : Type} [DecidableEq α] (n : Nat) (l : List α)
    (m : Sym α n) (h : ∀ a ∈ m, a ∈ l) : m ∈ profiles n l := by
  induction n generalizing l with
  | zero => simp [profiles, Sym.eq_nil_of_card_zero m]
  | succ n ih =>
    induction l with
    | nil =>
      obtain ⟨a, s, rfl⟩ := m.exists_eq_cons_of_succ
      exact (List.not_mem_nil (h a (Sym.mem_cons_self a s))).elim
    | cons a l ihl =>
      change m ∈ ((profiles n (a :: l)).map (Sym.cons a)) ++ profiles (n + 1) l
      rw [List.mem_append]
      by_cases ha : a ∈ m
      · refine Or.inl (List.mem_map.mpr ⟨m.erase a ha, ih (a :: l) _ ?_, Sym.cons_erase ha⟩)
        intro b hb
        exact h b (Sym.cons_erase ha ▸ Sym.mem_cons_of_mem (b := a) hb)
      · refine Or.inr (ihl ?_)
        intro b hb
        exact (List.mem_cons.mp (h b hb)).resolve_left (fun e => ha (e ▸ hb))

private def allUsed (m : Multiset Pair) : Bool :=
  (List.finRange 4).all fun k => decide (m.countP (fun a => coefficient k a ≠ 0) > 0)

private def hasForbidden (m : Multiset Pair) : Bool :=
  alphabet.any fun a => decide (a ∈ m) && (List.finRange 6).any fun r =>
    let count := receiver m a (row r).1 (row r).2
    decide (3 < count ∧ count % 2 = 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem allChecked :
    ((profiles 5 alphabet).all fun m => !allUsed m.val || hasForbidden m.val) = true := by
  decide +kernel

/-- Once all four forms occur on the five leaves, one of the six rows has
odd degree strictly above three. -/
theorem exists_odd_overfull (m : Sym Pair 5)
    (h : ∀ k : Fin 4, ∃ a ∈ m.val, coefficient k a ≠ 0) :
    ∃ a ∈ m.val, ∃ r : Fin 6,
      3 < receiver m.val a (row r).1 (row r).2 ∧
      receiver m.val a (row r).1 (row r).2 % 2 = 1 := by
  have hm := complete_sym 5 alphabet m (fun a _ => mem_alphabet a.1 a.2)
  have hused : allUsed m.val = true := by
    apply List.all_eq_true.mpr
    intro k _
    obtain ⟨a, ha, hne⟩ := h k
    apply decide_eq_true
    rw [Multiset.countP_eq_card_filter]
    exact Multiset.card_pos_iff_exists_mem.mpr
      ⟨a, Multiset.mem_filter.mpr ⟨ha, hne⟩⟩
  have hcheck := List.all_eq_true.mp allChecked m hm
  simp only [hused, Bool.not_true, Bool.false_or] at hcheck
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp hcheck
  have ham : decide (a ∈ m.val) = true := by cases hd : decide (a ∈ m.val) <;> simp_all
  rw [ham, Bool.true_and] at ha
  have hrow := ha
  obtain ⟨r, _, hh⟩ := List.any_eq_true.mp hrow
  exact ⟨a, of_decide_eq_true ham, r, of_decide_eq_true hh⟩

end Q9ThirteenCase43LeafCounts
