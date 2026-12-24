/- GID: D5/S3/Combinatorics/Compositions/ElizaldeDeutsch/Foundations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/ElizaldeDeutsch/Foundations
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Endpoint peeling and bounded list decompositions for unimodal compositions. -/

import Mathlib.Data.List.Sort
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Pairwise

/-!
The stopping-rule step of the decomposition for Elizalde and Deutsch,
*The Degree of Asymmetry of Sequences*, Problem 7.1 (arXiv:2107.06188v1).
-/

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

variable {α : Type*} [LinearOrder α]

/-- A nonempty list rising weakly to a peak and falling weakly afterward. -/
def Unimodal (l : List α) : Prop :=
  ∃ (left : List α) (peak : α) (right : List α),
    l = left ++ (peak :: right) ∧
      (left ++ [peak]).SortedLE ∧ (peak :: right).SortedGE

/-- Add two endpoints to a middle list. -/
def surround (a b : α) (middle : List α) : List α := a :: (middle ++ [b])

/-- The middle must be nonempty, with each endpoint at most its neighbor. -/
def CanPeel (a b : α) (middle : List α) : Prop :=
  ∃ (first last : α) (tail init : List α),
    middle = first :: tail ∧ middle = init ++ [last] ∧ a ≤ first ∧ b ≤ last

/-- The middle parameters for the increasing stopped case, including the empty list. -/
def BoundedMiddle (a b : α) (middle : List α) : Prop :=
  middle.SortedLE ∧ ∀ x ∈ middle, a ≤ x ∧ x < b

private theorem unimodal_reverse {l : List α} (hu : Unimodal l) : Unimodal l.reverse := by
  obtain ⟨left, peak, right, rfl, hup, hdown⟩ := hu
  refine ⟨right.reverse, peak, left.reverse, ?_, ?_, ?_⟩
  · simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
  · simpa only [List.reverse_cons] using hdown.reverse
  · simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append,
      List.nil_append] using hup.reverse

private theorem unimodal_of_sortedLE {l : List α} (hs : l.SortedLE) (hne : l ≠ []) :
    Unimodal l := by
  obtain ⟨left, peak, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left hne
  exact ⟨left, peak, [], rfl, hs, List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩⟩

/-- A strict initial descent puts the peak at the first entry and forces a weak descent. -/
private theorem sortedGE_of_first_descends {x y : α} {tail : List α}
    (hu : Unimodal (x :: y :: tail)) (hyx : y < x) : (x :: y :: tail).SortedGE := by
  obtain ⟨left, peak, right, heq, hup, hdown⟩ := hu
  cases left with
  | nil =>
      rw [heq]
      exact hdown
  | cons z left =>
      apply False.elim
      cases left with
      | nil =>
          change x :: y :: tail = z :: peak :: right at heq
          have hx := (List.cons.inj heq).1
          have hy := (List.cons.inj (List.cons.inj heq).2).1
          have hzp : z ≤ peak := (List.sortedLE_cons.mp hup).1 _ (by simp)
          exact (not_le_of_gt hyx) (hx.symm ▸ hy.symm ▸ hzp)
      | cons w left =>
          change x :: y :: tail = z :: w :: (left ++ (peak :: right)) at heq
          have hx := (List.cons.inj heq).1
          have hy := (List.cons.inj (List.cons.inj heq).2).1
          have hzw : z ≤ w := (List.sortedLE_cons.mp hup).1 _ (by simp)
          exact (not_le_of_gt hyx) (hx.symm ▸ hy.symm ▸ hzw)

/-- Reversing the preceding argument, a strict final rise forces a weak rise. -/
private theorem sortedLE_of_last_ascends {x y : α} {init : List α}
    (hu : Unimodal (init ++ [x, y])) (hxy : x < y) : (init ++ [x, y]).SortedLE := by
  have hrev : (init ++ [x, y]).reverse = y :: x :: init.reverse := by
    simp [List.reverse_append, List.reverse_cons]
  have hurev := unimodal_reverse hu
  rw [hrev] at hurev
  have hdown := sortedGE_of_first_descends hurev hxy
  rw [← hrev] at hdown
  exact List.sortedGE_reverse.mp hdown

/-- When `a < b`, the stopped unimodal lists with endpoints `a, b` are exactly
those whose middle is weakly increasing and takes values in `[a, b)`. -/
theorem stopped_increasing_iff {a b : α} {middle : List α} (hab : a < b) :
    (Unimodal (surround a b middle) ∧ ¬ CanPeel a b middle) ↔
      BoundedMiddle a b middle := by
  constructor
  · rintro ⟨hu, hstop⟩
    cases middle with
    | nil =>
        exact ⟨List.sortedLE_nil, by simp⟩
    | cons first tail =>
        obtain ⟨init, last, hlast⟩ :=
          (List.eq_nil_or_concat' (first :: tail)).resolve_left (by simp)
        have hfirst : a ≤ first := by
          by_contra h
          have hdown : (a :: first :: (tail ++ [b])).SortedGE :=
            sortedGE_of_first_descends hu (lt_of_not_ge h)
          have hba : b ≤ a := (List.sortedGE_cons.mp hdown).1 b (by simp)
          exact (not_le_of_gt hab) hba
        have hlast_lt : last < b := by
          apply lt_of_not_ge
          intro h
          exact hstop ⟨first, last, tail, init, rfl, hlast, hfirst, h⟩
        have hshape : surround a b (first :: tail) = (a :: init) ++ [last, b] := by
          unfold surround
          rw [hlast, List.append_assoc]
          rfl
        have hu' : Unimodal ((a :: init) ++ [last, b]) := hshape ▸ hu
        have hup : (surround a b (first :: tail)).SortedLE :=
          hshape.symm ▸ sortedLE_of_last_ascends hu' hlast_lt
        change (a :: ((first :: tail) ++ [b])).SortedLE at hup
        obtain ⟨hmin, htail⟩ := List.sortedLE_cons.mp hup
        have hmid := (List.sortedLE_append.mp htail).1
        refine ⟨hmid, fun x hx => ⟨hmin x (List.mem_append.mpr (Or.inl hx)), ?_⟩⟩
        rw [hlast] at hx hmid
        apply lt_of_le_of_lt _ hlast_lt
        rcases List.mem_append.mp hx with hx | hx
        · exact (List.sortedLE_append.mp hmid).2.2 x hx last (by simp)
        · have hxlast : x = last := by simpa using hx
          exact le_of_eq hxlast
  · rintro ⟨hmid, hbounds⟩
    have hsingle : ([b] : List α).SortedLE :=
      List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩
    have htail : (middle ++ [b]).SortedLE := by
      apply List.sortedLE_append.mpr
      refine ⟨hmid, hsingle, ?_⟩
      intro x hx y hy
      have hyb : y = b := by simpa using hy
      exact hyb.symm ▸ (le_of_lt (hbounds x hx).2)
    have hup : (surround a b middle).SortedLE := by
      apply List.sortedLE_cons.mpr
      refine ⟨?_, htail⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hbounds x hx).1
      · have hxb : x = b := by simpa using hx
        exact hxb.symm ▸ hab.le
    refine ⟨unimodal_of_sortedLE hup (by simp [surround]), ?_⟩
    rintro ⟨first, last, tail, init, hfirst, hlast, hle_first, hle_last⟩
    have hmem : last ∈ middle := by rw [hlast]; simp
    exact (not_le_of_gt (hbounds last hmem).2) hle_last

/-- Wrapping a residual with a list of removed pairs in outside-to-inside order. -/
def rebuild : List (α × α) → List α → List α
  | [], middle => middle
  | (a, b) :: pairs, middle => surround a b (rebuild pairs middle)

/-- The pair list counted by the outer factor, bounded by the residual endpoints. -/
def BoundedPairs (a b : α) (pairs : List (α × α)) : Prop :=
  pairs.Pairwise (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∧
    ∀ p ∈ pairs, p.1 ≤ a ∧ p.2 ≤ b

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

variable {α : Type*} [LinearOrder α]

/-- Remove every peelable endpoint pair, recording pairs from the outside in. -/
inductive PeelTrace : List α → List (α × α) → List α → Prop
  | singleton (a : α) : PeelTrace [a] [] [a]
  | stopped (a b : α) (middle : List α) (h : ¬ CanPeel a b middle) :
      PeelTrace (surround a b middle) [] (surround a b middle)
  | peel (a b : α) (middle : List α) (h : CanPeel a b middle)
      {pairs : List (α × α)} {residual : List α}
      (inner : PeelTrace middle pairs residual) :
      PeelTrace (surround a b middle) ((a, b) :: pairs) residual

/-- The first entry, last entry, and middle are determined by the surrounded list. -/
theorem surround_inj {a b a' b' : α} {middle middle' : List α}
    (h : surround a b middle = surround a' b' middle') :
    a = a' ∧ b = b' ∧ middle = middle' := by
  unfold surround at h
  obtain ⟨hfirst, htail⟩ := List.cons.inj h
  have hrev := congrArg List.reverse htail
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil] at hrev
  change b :: middle.reverse = b' :: middle'.reverse at hrev
  have hlast := (List.cons.inj hrev).1
  subst b'
  exact ⟨hfirst, rfl, List.append_left_injective [b] htail⟩

private theorem singleton_ne_surround (x a b : α) (middle : List α) :
    [x] ≠ surround a b middle := by
  intro h
  have hlength := congrArg List.length h
  simp only [surround, List.length_cons, List.length_nil, List.length_append] at hlength
  change 0 + 1 = (middle.length + 1) + 1 at hlength
  omega

/-- Every nonempty list has a peeling trace, by strict descent of the middle length. -/
theorem PeelTrace.exists_of_ne_nil (l : List α) (hne : l ≠ []) :
    ∃ pairs residual, PeelTrace l pairs residual := by
  suffices ∀ n (xs : List α), xs.length = n → xs ≠ [] →
      ∃ pairs residual, PeelTrace xs pairs residual from
    this l.length l rfl hne
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih xs hlength hnonempty
  cases xs with
  | nil => exact (hnonempty rfl).elim
  | cons a tail =>
      rcases List.eq_nil_or_concat' tail with rfl | ⟨middle, b, rfl⟩
      · exact ⟨[], [a], .singleton a⟩
      · by_cases hpeel : CanPeel a b middle
        · have hshort : middle.length < k := by
            rw [← hlength]
            simp only [List.length_cons, List.length_append, List.length_nil]
            exact Nat.lt_succ_of_le (Nat.le_succ _)
          have hmiddle_ne : middle ≠ [] := by
            obtain ⟨_, _, _, _, hshape, _, _, _⟩ := hpeel
            simp [hshape]
          obtain ⟨pairs, residual, inner⟩ := ih middle.length hshort middle rfl hmiddle_ne
          exact ⟨(a, b) :: pairs, residual, .peel a b middle hpeel inner⟩
        · exact ⟨[], surround a b middle, .stopped a b middle hpeel⟩

private theorem PeelTrace.result_eq_of_input_eq {l : List α} {pairs : List (α × α)}
    {residual : List α} (trace : PeelTrace l pairs residual) :
    ∀ {l' : List α} {pairs' : List (α × α)} {residual' : List α},
      PeelTrace l' pairs' residual' → l = l' → pairs = pairs' ∧ residual = residual' := by
  induction trace with
  | singleton x =>
      intro l' pairs' residual' other h
      cases other with
      | singleton y => exact ⟨rfl, h⟩
      | stopped a b middle _ => exact (singleton_ne_surround x a b middle h).elim
      | peel a b middle _ _ => exact (singleton_ne_surround x a b middle h).elim
  | stopped a b middle hstop =>
      intro l' pairs' residual' other h
      cases other with
      | singleton x => exact (singleton_ne_surround x a b middle h.symm).elim
      | stopped a' b' middle' _ => exact ⟨rfl, h⟩
      | peel a' b' middle' hpeel _ =>
          obtain ⟨rfl, rfl, rfl⟩ := surround_inj h
          exact (hstop hpeel).elim
  | peel a b middle hpeel inner ih =>
      intro l' pairs' residual' other h
      cases other with
      | singleton x => exact (singleton_ne_surround x a b middle h.symm).elim
      | stopped a' b' middle' hstop =>
          obtain ⟨rfl, rfl, rfl⟩ := surround_inj h
          exact (hstop hpeel).elim
      | peel a' b' middle' _ otherInner =>
          obtain ⟨rfl, rfl, hmiddle⟩ := surround_inj h
          obtain ⟨hpairs, hresidual⟩ := ih otherInner hmiddle
          exact ⟨congrArg (List.cons (a, b)) hpairs, hresidual⟩

/-- The removed pairs and the terminal residual are uniquely determined by the input. -/
theorem PeelTrace.unique {l : List α} {pairs pairs' : List (α × α)}
    {residual residual' : List α} (trace : PeelTrace l pairs residual)
    (other : PeelTrace l pairs' residual') : pairs = pairs' ∧ residual = residual' :=
  trace.result_eq_of_input_eq other rfl

/-- Reattaching the recorded endpoint pairs recovers the input. -/
theorem PeelTrace.rebuild_eq {l : List α} {pairs : List (α × α)} {residual : List α}
    (trace : PeelTrace l pairs residual) : rebuild pairs residual = l := by
  induction trace with
  | singleton => rfl
  | stopped => rfl
  | peel a b middle hpeel inner ih => simp only [rebuild, ih]

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

variable {α : Type*} [LinearOrder α]

private theorem reverse_unimodal {l : List α} (hu : Unimodal l) : Unimodal l.reverse := by
  obtain ⟨left, peak, right, rfl, hup, hdown⟩ := hu
  refine ⟨right.reverse, peak, left.reverse, ?_, ?_, ?_⟩
  · simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append]
  · simpa only [List.reverse_cons] using hdown.reverse
  · simpa only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.cons_append,
      List.nil_append] using hup.reverse

private theorem unimodal_reverse_iff {l : List α} :
    Unimodal l.reverse ↔ Unimodal l := by
  refine ⟨fun hu => ?_, reverse_unimodal⟩
  simpa only [List.reverse_reverse] using reverse_unimodal hu

private theorem unimodal_tail {a : α} {l : List α}
    (hu : Unimodal (a :: l)) (hne : l ≠ []) : Unimodal l := by
  obtain ⟨left, peak, right, hshape, hup, hdown⟩ := hu
  cases left with
  | nil =>
      change a :: l = peak :: right at hshape
      have hright : l = right := (List.cons.inj hshape).2
      have htail : l.SortedGE := hright.symm ▸ (List.sortedGE_cons.mp hdown).2
      cases l with
      | nil => exact (hne rfl).elim
      | cons first tail =>
          exact ⟨[], first, tail, rfl,
            List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩, htail⟩
  | cons first left =>
      change a :: l = first :: (left ++ (peak :: right)) at hshape
      change (first :: (left ++ [peak])).SortedLE at hup
      exact ⟨left, peak, right, (List.cons.inj hshape).2,
        (List.sortedLE_cons.mp hup).2, hdown⟩

private theorem unimodal_prepend {a first : α} {tail : List α}
    (hle : a ≤ first) (hu : Unimodal (first :: tail)) :
    Unimodal (a :: first :: tail) := by
  obtain ⟨left, peak, right, hshape, hup, hdown⟩ := hu
  refine ⟨a :: left, peak, right, congrArg (List.cons a) hshape, ?_, hdown⟩
  change (a :: (left ++ [peak])).SortedLE
  apply List.sortedLE_cons.mpr
  refine ⟨?_, hup⟩
  intro x hx
  cases left with
  | nil =>
      change first :: tail = peak :: right at hshape
      have hfirst : first = peak := (List.cons.inj hshape).1
      have hxpeak : x = peak := by simpa using hx
      rw [hxpeak, ← hfirst]
      exact hle
  | cons y left =>
      change first :: tail = y :: (left ++ (peak :: right)) at hshape
      change x ∈ y :: (left ++ [peak]) at hx
      have hy : a ≤ y := (List.cons.inj hshape).1 ▸ hle
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact hy.trans ((List.sortedLE_cons.mp hup).1 x hx)

private theorem unimodal_append_singleton_iff {b last : α} {init : List α}
    (hle : b ≤ last) : Unimodal ((init ++ [last]) ++ [b]) ↔ Unimodal (init ++ [last]) := by
  have hrev : (init ++ [last]).reverse = last :: init.reverse := by
    simp [List.reverse_append, List.reverse_cons]
  have hrev' : ((init ++ [last]) ++ [b]).reverse = b :: last :: init.reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
  rw [← unimodal_reverse_iff (l := (init ++ [last]) ++ [b]),
    ← unimodal_reverse_iff (l := init ++ [last]), hrev', hrev]
  exact ⟨fun hu => unimodal_tail hu (by simp), unimodal_prepend hle⟩

/-- Removing or reattaching a legal pair preserves unimodality. -/
private theorem unimodal_surround_iff {a b : α} {middle : List α} (h : CanPeel a b middle) :
    Unimodal (surround a b middle) ↔ Unimodal middle := by
  obtain ⟨first, last, tail, init, hfirst, hlast, ha, hb⟩ := h
  have hright : Unimodal (middle ++ [b]) ↔ Unimodal middle := by
    rw [hlast]
    exact unimodal_append_singleton_iff hb
  constructor
  · intro hu
    exact hright.mp (unimodal_tail hu (by simp))
  · intro hu
    have htail := hright.mpr hu
    rw [hfirst] at htail
    unfold surround
    rw [hfirst]
    exact unimodal_prepend ha htail

private theorem reverse_surround (a b : α) (middle : List α) :
    (surround a b middle).reverse = surround b a middle.reverse := by
  simp only [surround, List.reverse_cons, List.reverse_append, List.reverse_nil,
    List.nil_append, List.cons_append]

private theorem canPeel_reverse {a b : α} {middle : List α}
    (h : CanPeel a b middle) : CanPeel b a middle.reverse := by
  obtain ⟨first, last, tail, init, hfirst, hlast, ha, hb⟩ := h
  refine ⟨last, first, init.reverse, tail.reverse, ?_, ?_, hb, ha⟩
  · simpa [List.reverse_append, List.reverse_cons] using congrArg List.reverse hlast
  · simpa only [List.reverse_cons] using congrArg List.reverse hfirst

/-- Equal endpoints can stop a unimodal list only when the middle is empty. -/
theorem stopped_equal_iff {a : α} {middle : List α} :
    (Unimodal (surround a a middle) ∧ ¬ CanPeel a a middle) ↔ middle = [] := by
  constructor
  · rintro ⟨hu, hstop⟩
    by_contra hne
    obtain ⟨init, last, hlast⟩ := (List.eq_nil_or_concat' middle).resolve_left hne
    cases middle with
    | nil => exact hne rfl
    | cons first tail =>
        have ha : a ≤ first := by
          by_contra hnle
          have hdown : (a :: first :: (tail ++ [a])).SortedGE :=
            sortedGE_of_first_descends hu (lt_of_not_ge hnle)
          exact hnle ((List.sortedGE_cons.mp (List.sortedGE_cons.mp hdown).2).1 a (by simp))
        have hb : a ≤ last := by
          by_contra hnle
          have hshape : surround a a (first :: tail) = (a :: init) ++ [last, a] := by
            unfold surround
            rw [hlast, List.append_assoc]
            rfl
          have hu' : Unimodal ((a :: init) ++ [last, a]) := hshape ▸ hu
          have hup := sortedLE_of_last_ascends hu' (lt_of_not_ge hnle)
          change (a :: (init ++ [last, a])).SortedLE at hup
          exact hnle ((List.sortedLE_cons.mp hup).1 last (by simp))
        exact hstop ⟨first, last, tail, init, rfl, hlast, ha, hb⟩
  · rintro rfl
    refine ⟨⟨[], a, [a], rfl, List.sortedLE_cons.mpr ⟨by simp, List.sortedLE_nil⟩, ?_⟩, ?_⟩
    · exact List.sortedGE_cons.mpr ⟨by simp,
        List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩⟩
    · rintro ⟨first, _, tail, _, hfirst, _, _, _⟩
      cases hfirst

/-- If the endpoints strictly decrease, a stopped unimodal middle is weakly
decreasing and takes values in the half-open interval from the last endpoint. -/
theorem stopped_decreasing_iff {a b : α} {middle : List α} (hba : b < a) :
    (Unimodal (surround a b middle) ∧ ¬ CanPeel a b middle) ↔
      middle.SortedGE ∧ ∀ x ∈ middle, b ≤ x ∧ x < a := by
  have hu : Unimodal (surround b a middle.reverse) ↔ Unimodal (surround a b middle) := by
    rw [← reverse_surround]
    exact unimodal_reverse_iff
  have hp : CanPeel b a middle.reverse ↔ CanPeel a b middle := by
    refine ⟨fun h => ?_, canPeel_reverse⟩
    simpa only [List.reverse_reverse] using canPeel_reverse h
  have h := stopped_increasing_iff (middle := middle.reverse) hba
  rw [hu, hp] at h
  simpa only [BoundedMiddle, List.sortedLE_reverse, List.mem_reverse] using h

/-- A peeling trace preserves and reflects unimodality between input and residual. -/
theorem PeelTrace.unimodal_iff {l : List α} {pairs : List (α × α)} {residual : List α}
    (trace : PeelTrace l pairs residual) : Unimodal l ↔ Unimodal residual := by
  induction trace with
  | singleton => exact Iff.rfl
  | stopped => exact Iff.rfl
  | peel a b middle h inner ih => exact (unimodal_surround_iff h).trans ih

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

/-- One contribution for an unequal endpoint pair. -/
def mismatch (a b : Nat) : Nat := if a ≠ b then 1 else 0

/-- Compare an index with its mirror about the center of the list. -/
def mirroredMismatch (l : List Nat) (i : Nat) : Bool :=
  decide (l[i]? ≠ l[l.length - 1 - i]?)

/-- Count unequal mirrored pairs once, using the indices in the first half. -/
def degreeOfAsymmetry (l : List Nat) : Nat :=
  (List.range (l.length / 2)).countP (mirroredMismatch l)

/-- Every index counted by the degree compares two actual entries. -/
theorem mirroredMismatch_iff {l : List Nat} {i : Nat} (hi : i < l.length / 2) :
    mirroredMismatch l i = true ↔
      l[i]'(by omega) ≠ l[l.length - 1 - i]'(by omega) := by
  have hleft : i < l.length := by omega
  have hright : l.length - 1 - i < l.length := by omega
  simp only [mirroredMismatch, getElem?_pos l i hleft,
    getElem?_pos l (l.length - 1 - i) hright, decide_eq_true_eq, ne_eq, Option.some.injEq]

private theorem length_surround (a b : Nat) (middle : List Nat) :
    (surround a b middle).length = middle.length + 2 := by
  simp [surround, Nat.add_assoc]

private theorem mirroredMismatch_surround_zero (a b : Nat) (middle : List Nat) :
    mirroredMismatch (surround a b middle) 0 = decide (a ≠ b) := by
  have hindex : (surround a b middle).length - 1 - 0 = middle.length + 1 := by
    rw [length_surround] <;> omega
  have hlast : (middle ++ [b])[middle.length]? = some b := by
    simp only [List.getElem?_append_right (Nat.le_refl middle.length), Nat.sub_self,
      List.getElem?_cons_zero]
  simp only [mirroredMismatch, hindex]
  simp only [surround, List.getElem?_cons_zero,
    List.getElem?_cons_succ, hlast, ne_eq, Option.some.injEq]

private theorem mirroredMismatch_surround_succ (a b : Nat) (middle : List Nat)
    {i : Nat} (hi : i < middle.length / 2) :
    mirroredMismatch (surround a b middle) (i + 1) = mirroredMismatch middle i := by
  have hleft : i < middle.length := by omega
  have hright : middle.length - 1 - i < middle.length := by omega
  have hindex : (surround a b middle).length - 1 - (i + 1) =
      (middle.length - 1 - i) + 1 := by
    rw [length_surround] <;> omega
  simp only [mirroredMismatch, hindex]
  simp only [surround, List.getElem?_cons_succ,
    List.getElem?_append_left hleft, List.getElem?_append_left hright]

/-- Two surrounding endpoints contribute exactly their sum. -/
theorem sum_surround (a b : Nat) (middle : List Nat) :
    (surround a b middle).sum = a + b + middle.sum := by
  simp only [surround, List.sum_cons, List.sum_append_nat, List.sum_nil, Nat.add_zero]
  omega

/-- The outer pair adds one to the degree precisely when its entries differ. -/
theorem degreeOfAsymmetry_surround (a b : Nat) (middle : List Nat) :
    degreeOfAsymmetry (surround a b middle) = mismatch a b + degreeOfAsymmetry middle := by
  have hhalf : (surround a b middle).length / 2 = middle.length / 2 + 1 := by
    rw [length_surround] <;> omega
  have hcount :
      (List.range (middle.length / 2)).countP
        (mirroredMismatch (surround a b middle) ∘ Nat.succ) = degreeOfAsymmetry middle := by
    unfold degreeOfAsymmetry
    apply List.countP_congr
    intro i hi
    change (mirroredMismatch (surround a b middle) (i + 1) = true) ↔
      (mirroredMismatch middle i = true)
    rw [mirroredMismatch_surround_succ a b middle (List.mem_range.mp hi)]
  calc
    degreeOfAsymmetry (surround a b middle) =
        degreeOfAsymmetry middle + mismatch a b := by
      change (List.range ((surround a b middle).length / 2)).countP
        (mirroredMismatch (surround a b middle)) = _
      rw [hhalf, List.range_succ_eq_map, List.countP_cons,
        List.countP_map, hcount, mirroredMismatch_surround_zero]
      simp only [mismatch, decide_eq_true_eq]
    _ = mismatch a b + degreeOfAsymmetry middle := Nat.add_comm _ _

/-- Total size contributed by the removed endpoint pairs. -/
def pairSum (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map fun p => p.1 + p.2).sum

/-- Total asymmetry contributed by the removed endpoint pairs. -/
def pairAsymmetry (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map fun p => mismatch p.1 p.2).sum

/-- Reattaching a list of pairs adds their two contributions to the residual weight. -/
theorem rebuild_weight (pairs : List (Nat × Nat)) (residual : List Nat) :
    (rebuild pairs residual).sum = pairSum pairs + residual.sum ∧
      degreeOfAsymmetry (rebuild pairs residual) =
        pairAsymmetry pairs + degreeOfAsymmetry residual := by
  induction pairs with
  | nil => simp [rebuild, pairSum, pairAsymmetry]
  | cons pair pairs ih =>
      obtain ⟨a, b⟩ := pair
      obtain ⟨hsum, hdegree⟩ := ih
      constructor
      · simp only [rebuild, sum_surround, hsum, pairSum, List.map_cons, List.sum_cons]
        exact (Nat.add_assoc _ _ _).symm
      · simp only [rebuild, degreeOfAsymmetry_surround, hdegree, pairAsymmetry,
          List.map_cons, List.sum_cons]
        exact (Nat.add_assoc _ _ _).symm

/-- The size and degree factor through the removed pairs and the terminal residual. -/
theorem PeelTrace.weight_factorization {l : List Nat} {pairs : List (Nat × Nat)}
    {residual : List Nat} (trace : PeelTrace l pairs residual) :
    l.sum = pairSum pairs + residual.sum ∧
      degreeOfAsymmetry l = pairAsymmetry pairs + degreeOfAsymmetry residual := by
  simpa only [trace.rebuild_eq] using rebuild_weight pairs residual

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.BoundedMonotone

/-- The weakly increasing lists of positive naturals in the closed interval `[a, b]`. -/
def M (a b : ℕ) : Set (List ℕ) :=
  {l | l.SortedLE ∧ ∀ x ∈ l, 0 < x ∧ a ≤ x ∧ x ≤ b}

@[simp] theorem nil_mem_M (a b : ℕ) : [] ∈ M a b :=
  ⟨List.sortedLE_nil, by simp⟩

private theorem middle_mem {a b : ℕ} {middle : List ℕ}
    (h : a :: (middle ++ [b]) ∈ M a b) : middle ∈ M a b := by
  obtain ⟨hs, hb⟩ := h
  refine ⟨(List.sortedLE_append.mp (List.sortedLE_cons.mp hs).2).1, ?_⟩
  intro x hx
  exact hb x (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hx))))

private theorem surround_mem {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {middle : List ℕ} (h : middle ∈ M a b) :
    a :: (middle ++ [b]) ∈ M a b := by
  obtain ⟨hs, hb⟩ := h
  have htail : (middle ++ [b]).SortedLE := by
    refine List.sortedLE_append.mpr ⟨hs, by simp [List.sortedLE_nil], ?_⟩
    intro x hx y hy
    have hyb : y = b := by simpa only [List.mem_singleton] using hy
    subst y
    exact (hb x hx).2.2
  refine ⟨List.sortedLE_cons.mpr ⟨?_, htail⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hb x hx).2.1
    · have hxb : x = b := by simpa only [List.mem_singleton] using hx
      subst x
      exact hab
  · intro x hx
    rcases List.mem_cons.mp hx with hxa | hx
    · subst x
      exact ⟨ha, le_rfl, hab⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hb x hx
      · have hxb : x = b := by simpa only [List.mem_singleton] using hx
        subst x
        exact ⟨lt_of_lt_of_le ha hab, hab, le_rfl⟩

private theorem endpoints_shape {a b : ℕ} (hab : a < b) {l : List ℕ}
    (h : l ∈ M a b) (hma : a ∈ l) (hmb : b ∈ l) :
    ∃ middle, l = a :: (middle ++ [b]) := by
  cases l with
  | nil => simp at hma
  | cons first tail =>
    obtain ⟨hs, hb⟩ := h
    have hfirst : first = a := by
      apply le_antisymm _ (hb first (by simp)).2.1
      rcases List.mem_cons.mp hma with h | h
      · exact le_of_eq h.symm
      · exact (List.sortedLE_cons.mp hs).1 a h
    subst first
    have hbTail : b ∈ tail := (List.mem_cons.mp hmb).resolve_left (ne_of_gt hab)
    obtain ⟨middle, last, rfl⟩ := (List.eq_nil_or_concat' tail).resolve_left
      (List.ne_nil_of_mem hbTail)
    have hlast : last = b := by
      apply le_antisymm (hb last (by simp)).2.2
      rcases List.mem_append.mp hbTail with hx | hx
      · exact (List.sortedLE_append.mp (List.sortedLE_cons.mp hs).2).2.2
          b hx last (by simp)
      · have heq : b = last := by simpa only [List.mem_singleton] using hx
        exact le_of_eq heq
    subst last
    exact ⟨middle, rfl⟩

/-- A list uses both endpoints exactly when it is obtained by adjoining them to
a list in the same interval. -/
theorem both_endpoints_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) {l : List ℕ} :
    (l ∈ M a b ∧ a ∈ l ∧ b ∈ l) ↔
      ∃ middle ∈ M a b, l = a :: (middle ++ [b]) := by
  constructor
  · rintro ⟨h, hma, hmb⟩
    obtain ⟨middle, rfl⟩ := endpoints_shape hab h hma hmb
    exact ⟨middle, middle_mem h, rfl⟩
  · rintro ⟨middle, hm, rfl⟩
    exact ⟨surround_mem ha hab.le hm, by simp, by simp⟩

/-- Excluding the lower endpoint raises the lower bound by one. -/
private theorem mem_M_succ_iff {a b : ℕ} {l : List ℕ} :
    l ∈ M (a + 1) b ↔ l ∈ M a b ∧ a ∉ l := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hxpos, hxlo, hxhi⟩ := h x hx
      exact ⟨hxpos, le_of_lt (Nat.lt_of_succ_le hxlo), hxhi⟩
    · intro hma
      exact (lt_irrefl a) (Nat.lt_of_succ_le (h a hma).2.1)
  · rintro ⟨⟨hs, h⟩, hma⟩
    refine ⟨hs, ?_⟩
    intro x hx
    obtain ⟨hxpos, hxlo, hxhi⟩ := h x hx
    have hne : a ≠ x := fun heq => hma (heq.symm ▸ hx)
    exact ⟨hxpos, Nat.succ_le_of_lt (lt_of_le_of_ne hxlo hne), hxhi⟩

/-- Excluding a positive upper endpoint lowers the upper bound by one. -/
private theorem mem_M_pred_iff {a b : ℕ} (hb : 0 < b) {l : List ℕ} :
    l ∈ M a (b - 1) ↔ l ∈ M a b ∧ b ∉ l := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨hxpos, hxlo, hxhi⟩ := h x hx
      exact ⟨hxpos, hxlo, le_of_lt (Nat.lt_of_le_sub_one hb hxhi)⟩
    · intro hmb
      exact (lt_irrefl b) (Nat.lt_of_le_sub_one hb (h b hmb).2.2)
  · rintro ⟨⟨hs, h⟩, hmb⟩
    refine ⟨hs, ?_⟩
    intro x hx
    obtain ⟨hxpos, hxlo, hxhi⟩ := h x hx
    have hne : x ≠ b := fun heq => hmb (heq ▸ hx)
    exact ⟨hxpos, hxlo, Nat.le_sub_one_of_lt (lt_of_le_of_ne hxhi hne)⟩

/-- The residual consists of the lists from either narrowed interval. -/
theorem residual_eq_union {a b : ℕ} (hb : 0 < b) :
    {l ∈ M a b | ¬ (a ∈ l ∧ b ∈ l)} = M (a + 1) b ∪ M a (b - 1) := by
  classical
  apply Set.ext
  intro l
  change (l ∈ M a b ∧ ¬ (a ∈ l ∧ b ∈ l)) ↔
    (l ∈ M (a + 1) b ∨ l ∈ M a (b - 1))
  rw [mem_M_succ_iff, mem_M_pred_iff hb]
  constructor
  · rintro ⟨hm, hnot⟩
    by_cases hma : a ∈ l
    · exact Or.inr ⟨hm, fun hmb => hnot ⟨hma, hmb⟩⟩
    · exact Or.inl ⟨hm, hma⟩
  · rintro (⟨hm, hma⟩ | ⟨hm, hmb⟩)
    · exact ⟨hm, fun h => hma h.1⟩
    · exact ⟨hm, fun h => hmb h.2⟩

/-- The overlap of the two narrowed intervals excludes both endpoints. -/
theorem narrowed_inter_eq {a b : ℕ} (hb : 0 < b) :
    M (a + 1) b ∩ M a (b - 1) = M (a + 1) (b - 1) := by
  apply Set.ext
  intro l
  change (l ∈ M (a + 1) b ∧ l ∈ M a (b - 1)) ↔ l ∈ M (a + 1) (b - 1)
  rw [mem_M_pred_iff (a := a + 1) hb, mem_M_pred_iff (a := a) hb]
  constructor
  · rintro ⟨hm, _, hmb⟩
    exact ⟨hm, hmb⟩
  · rintro ⟨hm, hmb⟩
    exact ⟨hm, (mem_M_succ_iff.mp hm).1, hmb⟩

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.BoundedMonotone

/-!
The bounded pair-chain decomposition for Elizalde and Deutsch,
*The Degree of Asymmetry of Sequences*, Problem 7.1.
-/

namespace D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.PairChains

/-- Coordinatewise comparison of pair entries. -/
def CoordLE (p q : Nat × Nat) : Prop := p.1 ≤ q.1 ∧ p.2 ≤ q.2

/-- Both coordinates lie in the positive integer rectangle with corner `(a,b)`. -/
def InRectangle (a b : Nat) (p : Nat × Nat) : Prop :=
  (0 < p.1 ∧ p.1 ≤ a) ∧ (0 < p.2 ∧ p.2 ≤ b)

/-- Coordinatewise nondecreasing lists of positive pairs in the rectangle. -/
def IsBounded (a b : Nat) (l : List (Nat × Nat)) : Prop :=
  l.Pairwise CoordLE ∧ ∀ p ∈ l, InRectangle a b p

private theorem bounded_nil (a b : Nat) : IsBounded a b [] :=
  ⟨List.Pairwise.nil, by simp⟩

/-- A rectangle with one zero bound admits exactly the empty list. -/
theorem bounded_iff_nil_of_zero {a b : Nat} {l : List (Nat × Nat)}
    (hzero : a = 0 ∨ b = 0) : IsBounded a b l ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons p tail =>
        have hp := h.2 p (by simp)
        have hposA := hp.1.1
        have hleA := hp.1.2
        have hposB := hp.2.1
        have hleB := hp.2.2
        rcases hzero with ha | hb <;> omega
  · rintro rfl
    exact bounded_nil a b

/-- Increasing either bound preserves boundedness. -/
private theorem IsBounded.mono {a b a' b' : Nat} {l : List (Nat × Nat)}
    (h : IsBounded a b l) (ha : a ≤ a') (hb : b ≤ b') : IsBounded a' b' l :=
  ⟨h.1, fun p hp =>
    let hmem := h.2 p hp
    ⟨⟨hmem.1.1, Nat.le_trans hmem.1.2 ha⟩, ⟨hmem.2.1, Nat.le_trans hmem.2.2 hb⟩⟩⟩

/-- A corner-free bounded chain lies in at least one lower rectangle. The last
pair determines which upper bound can be decreased. -/
theorem bounded_and_corner_not_mem_iff_lower {a b : Nat} {l : List (Nat × Nat)} :
    (IsBounded a b l ∧ (a, b) ∉ l) ↔
      IsBounded (a - 1) b l ∨ IsBounded a (b - 1) l := by
  constructor
  · rintro ⟨h, hc⟩
    rcases List.eq_nil_or_concat' l with rfl | ⟨init, last, rfl⟩
    · exact Or.inl (bounded_nil _ _)
    have hlast : last ∈ init ++ [last] := by simp
    have hbds := h.2 last hlast
    have hne : last ≠ (a, b) := fun heq => hc (heq ▸ hlast)
    have hle (p : Nat × Nat) (hp : p ∈ init ++ [last]) : CoordLE p last := by
      rcases List.mem_append.mp hp with hp | hp
      · exact (List.pairwise_append.mp h.1).2.2 p hp last (by simp)
      · have heq : p = last := by simpa using hp
        subst p
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    by_cases hfst : last.1 = a
    · have hsnd : last.2 ≠ b := fun heq => hne (Prod.ext hfst heq)
      have hlastLt : last.2 < b := by
        have := hbds.2.2
        omega
      refine Or.inr ⟨h.1, fun p hp => ?_⟩
      have hpLt := Nat.lt_of_le_of_lt (hle p hp).2 hlastLt
      exact ⟨(h.2 p hp).1, (h.2 p hp).2.1, Nat.le_sub_one_of_lt hpLt⟩
    · have hlastLt : last.1 < a := by
        have := hbds.1.2
        omega
      refine Or.inl ⟨h.1, fun p hp => ?_⟩
      have hpLt := Nat.lt_of_le_of_lt (hle p hp).1 hlastLt
      exact ⟨⟨(h.2 p hp).1.1, Nat.le_sub_one_of_lt hpLt⟩, (h.2 p hp).2⟩
  · intro h
    rcases h with h | h
    · refine ⟨h.mono (Nat.sub_le _ _) (Nat.le_refl _), fun hc => ?_⟩
      have hpos : 0 < a := (h.2 (a, b) hc).1.1
      have hle : a ≤ a - 1 := (h.2 (a, b) hc).1.2
      omega
    · refine ⟨h.mono (Nat.le_refl _) (Nat.sub_le _ _), fun hc => ?_⟩
      have hpos : 0 < b := (h.2 (a, b) hc).2.1
      have hle : b ≤ b - 1 := (h.2 (a, b) hc).2.2
      omega

/-- The intersection of the two lower rectangles is the double-lower rectangle. -/
theorem lower_intersection_iff {a b : Nat} {l : List (Nat × Nat)} :
    (IsBounded (a - 1) b l ∧ IsBounded a (b - 1) l) ↔
      IsBounded (a - 1) (b - 1) l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.1, fun p hp => ⟨(h₁.2 p hp).1, (h₂.2 p hp).2⟩⟩
  · intro h
    exact ⟨h.mono (Nat.le_refl _) (Nat.sub_le _ _), h.mono (Nat.sub_le _ _) (Nat.le_refl _)⟩

end D5.S3.Combinatorics.Compositions.ElizaldeDeutsch.PairChains
