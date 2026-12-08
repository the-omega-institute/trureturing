/- GID: D5/S3/Combinatorics/FairDivision/Necklace/CutCompletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/Necklace/CutCompletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extending a partial sign word has an exact maximum number of cuts after parity transformation. -/

import Mathlib.Data.List.Destutter

namespace D5.S3.Combinatorics.FairDivision.Necklace.CutCompletion

/-- Signs in necklace order, with none for each unassigned position. -/
abbrev PartialWord := List (Option Bool)

/-- Equal-length extension that preserves each already assigned sign. -/
inductive Extends : PartialWord → PartialWord → Prop
  | nil : Extends [] []
  | skip {x y : PartialWord} (entry : Option Bool) : Extends x y →
      Extends (none :: x) (entry :: y)
  | keep {x y : PartialWord} (sign : Bool) : Extends x y →
      Extends (some sign :: x) (some sign :: y)

theorem Extends.length_eq {x y : PartialWord} (h : Extends x y) : x.length = y.length := by
  induction h with
  | nil => rfl
  | skip _ _ ih => exact congrArg Nat.succ ih
  | keep _ _ ih => exact congrArg Nat.succ ih

theorem Extends.get_elem_opt_some {x y : PartialWord} (h : Extends x y) (i : Nat) (sign : Bool) :
    x[i]? = some (some sign) → y[i]? = some (some sign) := by
  induction h generalizing i with
  | nil => exact fun hi => hi
  | skip _ _ ih =>
    cases i with
    | zero =>
      intro hi
      have impossible : (none : Option Bool) = some sign := Option.some.inj hi
      cases impossible
    | succ i => exact ih i
  | keep _ _ ih =>
    cases i with
    | zero => exact fun hi => hi
    | succ i => exact ih i

private theorem extends_of_length_and_lookup (x y : PartialWord)
    (hlen : x.length = y.length)
    (h : ∀ (i : Nat) (sign : Bool), x[i]? = some (some sign) → y[i]? = some (some sign)) :
    Extends x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .nil
    | cons _ ys => exact False.elim (Nat.add_one_ne_zero ys.length hlen.symm)
  | cons entry xs ih =>
    cases y with
    | nil => exact False.elim (Nat.add_one_ne_zero xs.length hlen)
    | cons entry' ys =>
      have ht : Extends xs ys := ih ys (Nat.succ.inj hlen) (fun i s hi => h (i + 1) s hi)
      cases entry with
      | none => exact .skip entry' ht
      | some sign =>
        have he : entry' = some sign := Option.some.inj (h 0 sign rfl)
        cases he
        exact .keep sign ht

theorem extends_iff_length_and_lookup (x y : PartialWord) :
    Extends x y ↔ x.length = y.length ∧
      ∀ (i : Nat) (sign : Bool), x[i]? = some (some sign) → y[i]? = some (some sign) :=
  ⟨fun h => ⟨h.length_eq, h.get_elem_opt_some⟩,
    fun h => extends_of_length_and_lookup x y h.1 h.2⟩

/-- Full words are represented by lists of signs without unassigned positions. -/
abbrev Completes (x : PartialWord) (w : List Bool) : Prop :=
  Extends x (w.map some)

theorem Completes.length_eq_of_completes {x : PartialWord} {w : List Bool} (h : Completes x w) :
    x.length = w.length :=
  (Extends.length_eq h).trans (by simp)

/-- Complement the sign at odd positions, with position zero even. -/
def paritySign : Bool → Bool → Bool
  | false, sign => sign
  | true, sign => !sign

private theorem parity_sign_involutive (odd sign : Bool) :
    paritySign odd (paritySign odd sign) = sign := by
  cases odd <;> cases sign <;> rfl

/-- The parity at an index, given the parity of position zero. -/
def positionParity (odd : Bool) : Nat → Bool
  | 0 => odd
  | i + 1 => positionParity (!odd) i

private def parityFrom (odd : Bool) : PartialWord → PartialWord
  | [] => []
  | entry :: xs => entry.map (paritySign odd) :: parityFrom (!odd) xs

/-- Apply the parity sign transformation at the original positions. -/
def parityTransform (x : PartialWord) : PartialWord :=
  parityFrom false x

private theorem get_elem_opt_parity_from (odd : Bool) (x : PartialWord) (i : Nat) :
    (parityFrom odd x)[i]? =
      x[i]?.map (fun entry => entry.map (paritySign (positionParity odd i))) := by
  induction x generalizing odd i with
  | nil => rfl
  | cons entry xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (!odd) i

theorem get_elem_opt_parity_transform (x : PartialWord) (i : Nat) :
    (parityTransform x)[i]? =
      x[i]?.map (fun entry => entry.map (paritySign (positionParity false i))) :=
  get_elem_opt_parity_from false x i

private theorem parity_from_involutive (odd : Bool) (x : PartialWord) :
    parityFrom odd (parityFrom odd x) = x := by
  induction x generalizing odd with
  | nil => rfl
  | cons entry xs ih =>
    cases entry with
    | none => exact congrArg (List.cons none) (ih (!odd))
    | some sign =>
      change some (paritySign odd (paritySign odd sign)) ::
        parityFrom (!odd) (parityFrom (!odd) xs) = some sign :: xs
      rw [parity_sign_involutive, ih (!odd)]

theorem parity_transform_involutive (x : PartialWord) :
    parityTransform (parityTransform x) = x :=
  parity_from_involutive false x

private theorem parity_from_extends {x y : PartialWord} (h : Extends x y) (odd : Bool) :
    Extends (parityFrom odd x) (parityFrom odd y) := by
  induction h generalizing odd with
  | nil => exact .nil
  | skip entry _ ih => exact .skip (entry.map (paritySign odd)) (ih (!odd))
  | keep sign _ ih => exact .keep (paritySign odd sign) (ih (!odd))

theorem Extends.parity_transform_extends {x y : PartialWord} (h : Extends x y) :
    Extends (parityTransform x) (parityTransform y) :=
  parity_from_extends h false

private def parityFullFrom (odd : Bool) : List Bool → List Bool
  | [] => []
  | sign :: xs => paritySign odd sign :: parityFullFrom (!odd) xs

def parityFull (w : List Bool) : List Bool :=
  parityFullFrom false w

private theorem parity_full_from_involutive (odd : Bool) (w : List Bool) :
    parityFullFrom odd (parityFullFrom odd w) = w := by
  induction w generalizing odd with
  | nil => rfl
  | cons sign xs ih =>
    change paritySign odd (paritySign odd sign) ::
      parityFullFrom (!odd) (parityFullFrom (!odd) xs) = sign :: xs
    rw [parity_sign_involutive, ih (!odd)]

theorem parity_full_involutive (w : List Bool) : parityFull (parityFull w) = w :=
  parity_full_from_involutive false w

private theorem parity_from_map_some (odd : Bool) (w : List Bool) :
    parityFrom odd (w.map some) = (parityFullFrom odd w).map some := by
  induction w generalizing odd with
  | nil => rfl
  | cons sign xs ih => exact congrArg (List.cons (some (paritySign odd sign))) (ih (!odd))

theorem parity_transform_map_some (w : List Bool) :
    parityTransform (w.map some) = (parityFull w).map some :=
  parity_from_map_some false w

private theorem Completes.parity {x : PartialWord} {w : List Bool} (h : Completes x w) :
    Completes (parityTransform x) (parityFull w) := by
  have ht := Extends.parity_transform_extends h
  rw [parity_transform_map_some] at ht
  exact ht

/-- Read the assigned signs in order, dropping the unassigned positions. -/
abbrev assigned (x : PartialWord) : List Bool :=
  x.reduceOption

private theorem assigned_map_some (w : List Bool) : assigned (w.map some) = w := by
  induction w with
  | nil => rfl
  | cons sign xs ih => exact congrArg (List.cons sign) ih

private theorem Extends.assigned_sublist {x y : PartialWord} (h : Extends x y) :
    List.Sublist (assigned x) (assigned y) := by
  induction h with
  | nil => exact .slnil
  | skip entry _ ih =>
    cases entry with
    | none => exact ih
    | some sign => exact .cons sign ih
  | keep sign _ ih => exact .cons_cons sign ih

/-- Assigned signs after applying parity at all original positions. -/
def transformedAssigned (x : PartialWord) : List Bool :=
  assigned (parityTransform x)

private theorem assigned_parity_from_eq_nil_iff (odd : Bool) (x : PartialWord) :
    assigned (parityFrom odd x) = [] ↔ assigned x = [] := by
  induction x generalizing odd with
  | nil => exact Iff.rfl
  | cons entry xs ih =>
    cases entry with
    | none => exact ih (!odd)
    | some sign =>
      exact ⟨fun h => False.elim (List.cons_ne_nil _ _ h),
        fun h => False.elim (List.cons_ne_nil _ _ h)⟩

theorem transformed_assigned_eq_nil_iff (x : PartialWord) :
    transformedAssigned x = [] ↔ assigned x = [] :=
  assigned_parity_from_eq_nil_iff false x

theorem Extends.transformed_assigned_sublist {x y : PartialWord} (h : Extends x y) :
    List.Sublist (transformedAssigned x) (transformedAssigned y) :=
  Extends.assigned_sublist (Extends.parity_transform_extends h)

private def signChange : Bool → Bool → Nat
  | false, false => 0
  | false, true => 1
  | true, false => 1
  | true, true => 0

private theorem sign_change_self (a : Bool) : signChange a a = 0 := by
  cases a <;> rfl

private theorem eq_of_add_sign_change_le {n : Nat} {a b : Bool}
    (h : n + signChange a b ≤ n) : a = b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Nat.not_succ_le_self n h)
  · exact False.elim (Nat.not_succ_le_self n h)
  · rfl

private def endsRun (sign : Bool) : Option Bool → Nat
  | none => 1
  | some next => signChange sign next

/-- Count the runs by counting the last position of each constant run. -/
def runCount : List Bool → Nat
  | [] => 0
  | sign :: xs => runCount xs + endsRun sign xs.head?

private theorem run_count_two (a b : Bool) (xs : List Bool) :
    runCount (a :: b :: xs) = runCount (b :: xs) + signChange a b :=
  rfl

private theorem run_count_repeat_head (a : Bool) (xs : List Bool) :
    runCount (a :: a :: xs) = runCount (a :: xs) := by
  rw [run_count_two, sign_change_self, Nat.add_zero]

private theorem run_count_eq_length_destutter (w : List Bool) :
    runCount w = (w.destutter (· ≠ ·)).length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b ws =>
      by_cases hab : a = b
      · subst b
        have haa : ¬(a ≠ a) := fun h => h rfl
        rw [run_count_repeat_head, List.destutter_cons_cons, ite_eq_right haa]
        exact ih
      · have hchange : signChange a b = 1 := by
          cases a <;> cases b <;> simp_all [signChange]
        rw [run_count_two, hchange, List.destutter_cons_cons, ite_eq_left hab, List.length_cons]
        exact congrArg (fun n : Nat => n + 1) ih

theorem run_count_mono_sublist {xs ys : List Bool} (h : List.Sublist xs ys) :
    runCount xs ≤ runCount ys := by
  rw [run_count_eq_length_destutter xs, run_count_eq_length_destutter ys]
  exact List.IsChain.length_le_length_destutter_ne
    ((List.destutter_sublist (· ≠ ·) xs).trans h) (List.isChain_destutter (· ≠ ·) xs)

private theorem one_le_run_count_cons (a : Bool) (xs : List Bool) :
    1 ≤ runCount (a :: xs) :=
  run_count_mono_sublist ((List.nil_sublist xs).cons_cons a)

theorem head_opt_eq_of_sublist_of_run_count_eq {xs ys : List Bool} (h : List.Sublist xs ys)
    (hr : runCount xs = runCount ys) : xs.head? = ys.head? := by
  cases ys with
  | nil =>
    cases h
    rfl
  | cons b ys =>
    cases xs with
    | nil =>
      have hpos := one_le_run_count_cons b ys
      rw [← hr] at hpos
      exact False.elim (Nat.not_succ_le_zero 0 hpos)
    | cons a xs =>
      have hb := run_count_mono_sublist (h.cons_cons b)
      rw [run_count_two b a xs, run_count_repeat_head, hr] at hb
      exact congrArg some (eq_of_add_sign_change_le hb).symm

def transformedRuns (x : PartialWord) : Nat :=
  runCount (transformedAssigned x)

def firstTransformedSign (x : PartialWord) : Option Bool :=
  (transformedAssigned x).head?

theorem Extends.transformed_runs_mono {x y : PartialWord} (h : Extends x y) :
    transformedRuns x ≤ transformedRuns y :=
  run_count_mono_sublist h.transformed_assigned_sublist

theorem Extends.first_transformed_sign_eq_of_runs_eq {x y : PartialWord} (h : Extends x y)
    (hr : transformedRuns x = transformedRuns y) :
    firstTransformedSign x = firstTransformedSign y :=
  head_opt_eq_of_sublist_of_run_count_eq h.transformed_assigned_sublist hr

/-- Count changes of sign between consecutive positions of the original word. -/
def cutCount : List Bool → Nat
  | [] => 0
  | sign :: xs => cutCount xs + (match xs.head? with
    | none => 0
    | some next => signChange sign next)

private theorem sign_change_add_parity (odd a b : Bool) :
    signChange a b + signChange (paritySign odd a) (paritySign (!odd) b) = 1 := by
  cases odd <;> cases a <;> cases b <;> rfl

private theorem cut_count_add_run_count_parity_from (odd : Bool) (w : List Bool) :
    cutCount w + runCount (parityFullFrom odd w) = w.length := by
  induction w generalizing odd with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b ws =>
      change (cutCount (b :: ws) + signChange a b) +
        (runCount (parityFullFrom (!odd) (b :: ws)) +
          signChange (paritySign odd a) (paritySign (!odd) b)) = (b :: ws).length + 1
      rw [Nat.add_add_add_comm, ih (!odd), sign_change_add_parity]

theorem cut_count_add_run_count_parity (w : List Bool) :
    cutCount w + runCount (parityFull w) = w.length :=
  cut_count_add_run_count_parity_from false w

private theorem cut_count_eq_length_sub_run_count (w : List Bool) :
    cutCount w = w.length - runCount (parityFull w) := by
  rw [← cut_count_add_run_count_parity w, Nat.add_sub_cancel]

/-- At an unassigned position, reuse the previous sign. -/
private def fillFrom (previous : Bool) : PartialWord → List Bool
  | [] => []
  | entry :: xs =>
    let sign := entry.getD previous
    sign :: fillFrom sign xs

private theorem fill_from_completes (previous : Bool) (x : PartialWord) :
    Completes x (fillFrom previous x) := by
  induction x generalizing previous with
  | nil => exact .nil
  | cons entry xs ih =>
    cases entry with
    | none => exact .skip (some previous) (ih previous)
    | some sign => exact .keep sign (ih sign)

private theorem run_count_fill_from_cons (previous : Bool) (x : PartialWord) :
    runCount (previous :: fillFrom previous x) = runCount (previous :: assigned x) := by
  induction x generalizing previous with
  | nil => rfl
  | cons entry xs ih =>
    cases entry with
    | none => exact (run_count_repeat_head previous (fillFrom previous xs)).trans (ih previous)
    | some sign => exact congrArg (fun n => n + signChange previous sign) (ih sign)

/-- Before the first assigned position, use its sign. Use false for empty support. -/
private def fill (x : PartialWord) : List Bool :=
  fillFrom ((assigned x).head?.getD false) x

private theorem run_count_cons_get_d_head (w : List Bool) :
    runCount (w.head?.getD false :: w) = max 1 (runCount w) := by
  cases w with
  | nil => rfl
  | cons sign xs =>
    exact (run_count_repeat_head sign xs).trans (Nat.max_eq_right (one_le_run_count_cons sign xs)).symm

private theorem run_count_fill (x : PartialWord) (hx : x ≠ []) :
    runCount (fill x) = max 1 (runCount (assigned x)) := by
  have hh : (fill x).head? = some ((assigned x).head?.getD false) := by
    cases x with
    | nil => exact False.elim (hx rfl)
    | cons entry xs => cases entry <;> rfl
  let first := (assigned x).head?.getD false
  have hdup : runCount (first :: fill x) = runCount (fill x) := by
    change runCount (fill x) + endsRun first (fill x).head? = runCount (fill x)
    rw [hh]
    change runCount (fill x) + signChange first first = runCount (fill x)
    rw [sign_change_self, Nat.add_zero]
  calc
    runCount (fill x) = runCount (first :: fill x) := hdup.symm
    _ = runCount (first :: assigned x) := run_count_fill_from_cons first x
    _ = max 1 (runCount (assigned x)) := run_count_cons_get_d_head (assigned x)

/-- Complete in transformed coordinates, then undo the parity transformation. -/
def bestCompletion (x : PartialWord) : List Bool :=
  parityFull (fill (parityTransform x))

theorem best_completion_completes (x : PartialWord) : Completes x (bestCompletion x) := by
  have hf : Completes (parityTransform x) (fill (parityTransform x)) :=
    fill_from_completes ((assigned (parityTransform x)).head?.getD false) (parityTransform x)
  have ht := Completes.parity hf
  rw [parity_transform_involutive] at ht
  exact ht

/-- Upper bound valid also for empty support and the empty word. -/
theorem cut_count_le_maximum {x : PartialWord} {w : List Bool} (h : Completes x w) :
    cutCount w ≤ x.length - max 1 (transformedRuns x) := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons a ws =>
    have hs : List.Sublist (transformedAssigned x) (parityFull (a :: ws)) := by
      have ht := Extends.assigned_sublist (Completes.parity h)
      rw [assigned_map_some] at ht
      exact ht
    have hr : transformedRuns x ≤ runCount (parityFull (a :: ws)) := run_count_mono_sublist hs
    have hp : 1 ≤ runCount (parityFull (a :: ws)) :=
      one_le_run_count_cons (paritySign false a) (parityFullFrom true ws)
    calc
      cutCount (a :: ws) = (a :: ws).length - runCount (parityFull (a :: ws)) :=
        cut_count_eq_length_sub_run_count _
      _ ≤ (a :: ws).length - max 1 (transformedRuns x) :=
        Nat.sub_le_sub_left (Nat.max_le_of_le_of_le hp hr) _
      _ = x.length - max 1 (transformedRuns x) :=
        congrArg (fun n => n - max 1 (transformedRuns x)) (Completes.length_eq_of_completes h).symm

theorem best_completion_cut_count (x : PartialWord) :
    cutCount (bestCompletion x) = x.length - max 1 (transformedRuns x) := by
  cases x with
  | nil => rfl
  | cons entry xs =>
    have hx : parityTransform (entry :: xs) ≠ [] := List.cons_ne_nil _ _
    have hr : runCount (parityFull (bestCompletion (entry :: xs))) =
        max 1 (transformedRuns (entry :: xs)) := by
      change runCount (parityFull (parityFull (fill (parityTransform (entry :: xs))))) = _
      rw [parity_full_involutive]
      exact run_count_fill _ hx
    calc
      cutCount (bestCompletion (entry :: xs)) =
          (bestCompletion (entry :: xs)).length -
            runCount (parityFull (bestCompletion (entry :: xs))) :=
        cut_count_eq_length_sub_run_count _
      _ = (entry :: xs).length - max 1 (transformedRuns (entry :: xs)) := by
        rw [hr, ← Completes.length_eq_of_completes (best_completion_completes (entry :: xs))]

/-- For nonempty support, the exact maximum is the length minus the transformed run count. -/
theorem maximum_cut_nonempty_support (x : PartialWord) (hx : transformedAssigned x ≠ []) :
    (∀ w : List Bool, Completes x w → cutCount w ≤ x.length - transformedRuns x) ∧
      ∃ w : List Bool, Completes x w ∧ cutCount w = x.length - transformedRuns x := by
  have hpos : 1 ≤ transformedRuns x := by
    obtain ⟨sign, xs, hs⟩ := List.exists_cons_of_ne_nil hx
    unfold transformedRuns
    rw [hs]
    exact one_le_run_count_cons sign xs
  constructor
  · intro w hw
    have hb := cut_count_le_maximum hw
    rw [Nat.max_eq_right hpos] at hb
    exact hb
  · refine ⟨bestCompletion x, best_completion_completes x, ?_⟩
    have he := best_completion_cut_count x
    rw [Nat.max_eq_right hpos] at he
    exact he

end CutCompletion
