/- GID: D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.SetTheory.Cardinal.Finite]
   utility: none
   digest: The vincular patterns 13-24 and 24-13 have equal avoidance counts in every size. -/

import Mathlib.SetTheory.Cardinal.Finite

/-! Reversing maximal increasing runs and normalizing by swaps of disjoint runs
exchanges avoidance of the two vincular patterns in Beaton and Britt, Conjecture 6.1(2). -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence

private structure Run where
  values : List Nat
  nonempty : values ≠ []
  increasing : values.Pairwise (· < ·)

private def Run.lo (r : Run) : Nat := r.values.headD 0
private def Run.hi (r : Run) : Nat := r.values.getLast r.nonempty

private theorem Run.lo_le_hi (r : Run) : r.lo ≤ r.hi := by
  rcases r with ⟨xs, hn, hs⟩
  cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => exact Nat.le_refl x
    | cons y ys =>
      have h := (List.pairwise_cons.mp hs).1 _ (List.getLast_mem (by simp))
      exact Nat.le_of_lt h

private def Up (a b : Run) : Prop := a.hi < b.lo
private instance (a b : Run) : Decidable (Up a b) := inferInstanceAs (Decidable (_ < _))

private theorem up_trans {a b c : Run} (h : Up a b) (k : Up b c) : Up a c :=
  Nat.lt_trans h (Nat.lt_of_le_of_lt b.lo_le_hi k)

private theorem up_asymm {a b : Run} (h : Up a b) : ¬ Up b a := by
  intro k
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (up_trans h k) a.lo_le_hi)

private inductive Step : List Run → List Run → Prop
  | swap {a b xs} : Up a b → Step (a :: b :: xs) (b :: a :: xs)
  | cons {a xs ys} : Step xs ys → Step (a :: xs) (a :: ys)

private inductive Steps : List Run → List Run → Prop
  | refl (xs) : Steps xs xs
  | tail {xs ys zs : List Run} : Steps xs ys → Step ys zs → Steps xs zs

variable {xs ys zs rs ss : List Run}

private theorem Steps.one (h : Step xs ys) : Steps xs ys := .tail (.refl xs) h

private theorem Steps.trans (h : Steps xs ys) (k : Steps ys zs) : Steps xs zs := by
  induction k with
  | refl => exact h
  | tail _ j ih => exact .tail ih j

private theorem Steps.cons (a : Run) (h : Steps xs ys) : Steps (a :: xs) (a :: ys) := by
  induction h with
  | refl => exact .refl _
  | tail _ k ih => exact .tail ih (.cons k)

private def weight : List Run → Nat
  | [] => 0
  | a :: xs => (xs.filter (fun b => decide (Up a b))).length + weight xs

private theorem Step.perm (h : Step xs ys) : xs.Perm ys := by
  induction h with
  | swap h => exact .swap _ _ _
  | cons h ih => exact .cons _ ih

private theorem step_weight (h : Step xs ys) : weight ys < weight xs := by
  induction h with
  | swap h =>
    simp [weight, h, up_asymm h]
    omega
  | @cons a xs ys h ih =>
    have same := (h.perm.filter (fun b => decide (Up a b))).length_eq
    simp only [weight]
    omega

private def Normal (xs : List Run) : Prop := ∀ ys, ¬ Step xs ys

private theorem normal_nil : Normal [] := by intro ys h; cases h

private theorem normal_cons {a : Run} {xs : List Run} :
    Normal (a :: xs) ↔ Normal xs ∧ ∀ b ∈ xs.head?, ¬ Up a b := by
  constructor
  · intro hn
    refine ⟨fun ys h => hn _ (.cons h), ?_⟩
    cases xs with
    | nil => simp
    | cons b xs =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq]
      rintro _ rfl h
      exact hn _ (.swap h)
  · intro ⟨ht, hh⟩ ys h
    cases h with
    | swap h => exact hh _ rfl h
    | cons h => exact ht _ h

private theorem local_join (h : Step xs ys) (k : Step xs zs) :
    ∃ t, Steps ys t ∧ Steps zs t := by
  induction h generalizing zs with
  | @swap a b xs h =>
    cases k with
    | swap k => exact ⟨_, .refl _, .refl _⟩
    | cons k =>
      cases k with
      | swap k =>
        have habc := up_trans h k
        exact ⟨_, .tail (.one (.cons (.swap habc))) (.swap k),
          .tail (.one (.swap habc)) (.cons (.swap h))⟩
      | cons k =>
        exact ⟨_, .one (.cons (.cons k)), .one (.swap h)⟩
  | @cons a xs ys h ih =>
    cases k with
    | swap k =>
      cases h with
      | swap h =>
        have habc := up_trans k h
        exact ⟨_, .tail (.one (.swap habc)) (.cons (.swap k)),
          .tail (.one (.cons (.swap habc))) (.swap h)⟩
      | cons h => exact ⟨_, .one (.swap k), .one (.cons (.cons h))⟩
    | cons k =>
      obtain ⟨t, hl, hr⟩ := ih k
      exact ⟨_, hl.cons _, hr.cons _⟩


private def next : List Run → Option (List Run)
  | a :: b :: xs =>
    if Up a b then some (b :: a :: xs) else (next (b :: xs)).map (a :: ·)
  | _ => none

private theorem next_sound {xs ys} (h : next xs = some ys) : Step xs ys := by
  induction xs generalizing ys with
  | nil => simp [next] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [next] at h
    | cons b xs =>
      by_cases hab : Up a b
      · simp only [next, ite_eq_left hab, Option.some.injEq] at h
        subst ys
        exact .swap hab
      · cases he : next (b :: xs) with
        | none => simp [next, hab, he] at h
        | some zs =>
          simp only [next, ite_eq_right hab, he, Option.map_some, Option.some.injEq] at h
          subst ys
          exact .cons (ih he)

private theorem next_none {xs} (h : next xs = none) : Normal xs := by
  induction xs with
  | nil => exact normal_nil
  | cons a xs ih =>
    cases xs with
    | nil => exact normal_cons.mpr ⟨normal_nil, by simp⟩
    | cons b xs =>
      by_cases hab : Up a b
      · simp [next, hab] at h
      · have h' : next (b :: xs) = none := by simpa [next, hab] using h
        exact normal_cons.mpr ⟨ih h', by simpa using hab⟩

private def normalize (xs : List Run) : List Run :=
  match _h : next xs with
  | none => xs
  | some ys => normalize ys
termination_by weight xs
decreasing_by exact step_weight (next_sound _h)

private theorem normalize_normal (xs : List Run) : Normal (normalize xs) := by
  rw [normalize]
  split
  · exact next_none ‹_›
  · exact normalize_normal _
termination_by weight xs
decreasing_by exact step_weight (next_sound ‹_›)

private theorem normalize_steps (xs : List Run) : Steps xs (normalize xs) := by
  rw [normalize]
  split
  · exact .refl _
  · exact (Steps.one (next_sound ‹_›)).trans (normalize_steps _)
termination_by weight xs
decreasing_by exact step_weight (next_sound ‹_›)

private theorem normalize_of_normal {xs : List Run} (hn : Normal xs) : normalize xs = xs := by
  rw [normalize]
  split
  · rfl
  · exact (hn _ (next_sound ‹_›)).elim

private theorem steps_weight (h : Steps xs ys) : weight ys ≤ weight xs := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact Nat.le_trans (Nat.le_of_lt (step_weight h)) ih

private theorem normalize_step {xs ys : List Run} (h : Step xs ys) :
    normalize xs = normalize ys := by
  rw [normalize]
  split
  · exact ((next_none ‹_›) _ h).elim
  next zs hn =>
    have k := next_sound hn
    obtain ⟨t, hz, hy⟩ := local_join k h
    have through (u : List Run) (hu : weight u < weight xs) (ht : Steps u t) :
        normalize u = normalize t := by
      clear hz hy
      induction ht with
      | refl => rfl
      | tail hs st ih =>
        exact ih.trans (normalize_step st)
    exact (through _ (step_weight k) hz).trans (through _ (step_weight h) hy).symm
termination_by weight xs
decreasing_by
  exact Nat.lt_of_le_of_lt (steps_weight ‹Steps _ _›) hu

private theorem Step.append (h : Step xs ys) (zs : List Run) : Step (xs ++ zs) (ys ++ zs) := by
  induction h with
  | swap h => exact .swap h
  | cons _ ih => exact .cons ih

private theorem Step.prepend (h : Step xs ys) (zs : List Run) : Step (zs ++ xs) (zs ++ ys) := by
  induction zs with
  | nil => exact h
  | cons _ _ ih => exact .cons ih

private theorem Step.reverse (h : Step xs ys) : Step ys.reverse xs.reverse := by
  induction h with
  | swap h =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (Step.swap h).prepend _
  | cons _ ih =>
    simp only [List.reverse_cons]
    exact ih.append _

private theorem normalize_reverse_steps (h : Steps xs ys) :
    normalize ys.reverse = normalize xs.reverse := by
  induction h with
  | refl => rfl
  | tail _ st ih => exact (normalize_step st.reverse).trans ih

private def flip (xs : List Run) : List Run := normalize xs.reverse

private theorem flip_involution {xs : List Run} (h : Normal xs) : flip (flip xs) = xs := by
  unfold flip
  simpa [normalize_of_normal h] using normalize_reverse_steps (normalize_steps xs.reverse)


private def flatten (xs : List Run) : List Nat := xs.flatMap Run.values

private def prependRun (x : Nat) (r : Run) (h : x < r.lo) : Run where
  values := x :: r.values
  nonempty := by simp
  increasing := by
    refine List.pairwise_cons.mpr ⟨?_, r.increasing⟩
    intro y hy
    obtain ⟨values, hne, hincr⟩ := r
    cases values with
    | nil => contradiction
    | cons z zs =>
      change x < z at h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact Nat.lt_trans h ((List.pairwise_cons.mp hincr).1 _ hy)

@[simp] private theorem prependRun_hi (x : Nat) (r : Run) (h : x < r.lo) :
    (prependRun x r h).hi = r.hi := by
  obtain ⟨values, hne, hincr⟩ := r
  cases values with
  | nil => contradiction
  | cons y ys => rfl

private def singletonRun (x : Nat) : Run := ⟨[x], by simp, by simp⟩

private def addValue (x : Nat) (runs : List Run) : List Run :=
  match runs with
  | [] => [singletonRun x]
  | r :: rs =>
    if h : x < r.lo then prependRun x r h :: rs else singletonRun x :: r :: rs

private def splitRuns : List Nat → List Run
  | [] => []
  | x :: xs => addValue x (splitRuns xs)

private theorem flatten_addValue (x : Nat) (rs : List Run) :
    flatten (addValue x rs) = x :: flatten rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [addValue]
    split <;> rfl

private theorem flatten_splitRuns (p : List Nat) : flatten (splitRuns p) = p := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [splitRuns, flatten_addValue, ih]

private theorem normal_addValue {rs : List Run} (x : Nat) (hn : Normal rs) :
    Normal (addValue x rs) := by
  cases rs with
  | nil => exact normal_cons.mpr ⟨normal_nil, by simp⟩
  | cons r rs =>
    simp only [addValue]
    split
    · obtain ⟨ht, hh⟩ := normal_cons.mp hn
      exact normal_cons.mpr ⟨ht, by simpa [Up] using hh⟩
    · rename_i h
      refine normal_cons.mpr ⟨hn, ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
      exact h

private theorem splitRuns_normal (p : List Nat) : Normal (splitRuns p) := by
  induction p with
  | nil => exact normal_nil
  | cons _ _ ih => exact normal_addValue _ ih

private theorem splitRuns_one_then (r : Run) (rs : List Run) (hn : Normal (r :: rs))
    (hs : splitRuns (flatten rs) = rs) : splitRuns (r.values ++ flatten rs) = r :: rs := by
  obtain ⟨values, hne, hincr⟩ := r
  induction values with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases rs with
      | nil => rfl
      | cons s ss =>
        have hb : ¬ x < s.lo := (normal_cons.mp hn).2 s rfl
        change addValue x (splitRuns (flatten (s :: ss))) = _
        rw [hs]
        simp only [addValue, hb, dite_false]
        rfl
    | cons y ys =>
      let tailRun : Run := ⟨y :: ys, by simp, (List.pairwise_cons.mp hincr).2⟩
      have ht : Normal (tailRun :: rs) := by
        have hh := normal_cons.mp hn
        exact normal_cons.mpr ⟨hh.1, hh.2⟩
      have eq := ih tailRun.nonempty tailRun.increasing ht
      change addValue x (splitRuns ((y :: ys) ++ flatten rs)) = _
      rw [eq]
      have hxy : x < tailRun.lo := (List.pairwise_cons.mp hincr).1 y (by simp)
      simp only [addValue]
      split
      · rfl
      · rename_i hbad
        exact (hbad hxy).elim

private theorem splitRuns_flatten {rs : List Run} (hn : Normal rs) :
    splitRuns (flatten rs) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact splitRuns_one_then r rs hn (ih (normal_cons.mp hn).1)

private theorem Steps.perm (h : Steps xs ys) : List.Perm xs ys := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact ih.trans st.perm

private def transform (p : List Nat) : List Nat := flatten (flip (splitRuns p))

private theorem perm_flatten (h : List.Perm rs ss) : (flatten rs).Perm (flatten ss) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact ih.append_left r.values
  | swap a b rs =>
    change (b.values ++ (a.values ++ flatten rs)).Perm (a.values ++ (b.values ++ flatten rs))
    rw [← List.append_assoc, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih kh => exact ih.trans kh

private theorem transform_perm (p : List Nat) : (transform p).Perm p := by
  have h := (normalize_steps (splitRuns p).reverse).perm.symm.trans (List.reverse_perm _)
  simpa only [transform, flip, flatten_splitRuns] using perm_flatten h

private theorem transform_involution (p : List Nat) : transform (transform p) = p := by
  unfold transform
  rw [splitRuns_flatten (show Normal (flip (splitRuns p)) from normalize_normal _),
    flip_involution (splitRuns_normal _),
    flatten_splitRuns]


private abbrev Edge := Nat × Nat

private def edges (p : List Nat) : List Edge := p.zip p.tail

private def ascents (p : List Nat) : List Edge :=
  (edges p).filter (fun e => decide (e.1 < e.2))

private def Cross (e f : Edge) : Prop := e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2

private def AvoidEdges (backward : Bool) (e f : Edge) : Prop :=
  if backward then ¬ Cross f e else ¬ Cross e f

private theorem avoids_nonascent {e f : Edge} (backward : Bool) (h : ¬ e.1 < e.2 ∨ ¬ f.1 < f.2) :
    AvoidEdges backward e f := by
  cases backward <;> simp only [AvoidEdges, Bool.false_eq_true, ↓reduceIte]
  all_goals intro ⟨h1, h2, h3⟩; rcases h with h | h <;> exact h (by omega)

private theorem pairwise_ascents {p : List Nat} {backward : Bool} :
    (ascents p).Pairwise (AvoidEdges backward) ↔ (edges p).Pairwise (AvoidEdges backward) := by
  refine ⟨?_, List.Pairwise.filter _⟩
  intro h
  rw [ascents, List.pairwise_filter] at h
  refine h.imp (fun {e f} hef => ?_)
  by_cases he : e.1 < e.2
  · by_cases hf : f.1 < f.2
    · exact hef (by simp [he]) (by simp [hf])
    · exact avoids_nonascent _ (.inr hf)
  · exact avoids_nonascent _ (.inl he)

private theorem edge_length (p : List Nat) : (edges p).length = p.length - 1 := by
  simp [edges]

private theorem edge_at {p : List Nat} {i : Nat} (h : i < (edges p).length) :
    (edges p)[i] = (p[i]'(by rw [edge_length] at h; omega),
      p[i+1]'(by rw [edge_length] at h; omega)) := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem h]
  apply List.getElem?_zip_eq_some.mpr
  refine ⟨List.getElem?_eq_getElem _, ?_⟩
  have ht : i < p.tail.length := by rw [edge_length] at h; simpa using h
  rw [List.getElem?_eq_getElem ht, List.getElem_tail]

private theorem avoids_within_run (r : Run) (backward : Bool) :
    (ascents r.values).Pairwise (AvoidEdges backward) := by
  apply pairwise_ascents.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rw [edge_at hi, edge_at hj]
  have hi' : i + 1 < r.values.length := by rw [edge_length] at hi; omega
  have hj' : j < r.values.length := by rw [edge_length] at hj; omega
  have hb : r.values[i+1] ≤ r.values[j] := by
    rcases Nat.eq_or_lt_of_le (show i + 1 ≤ j by omega) with he | hl
    · simp only [he, Nat.le_refl]
    · exact Nat.le_of_lt (r.increasing.rel_getElem_of_lt hi' hj' hl)
  have hc := r.increasing.rel_getElem_of_lt (show i < r.values.length by omega) hj' hij
  cases backward <;> simp [AvoidEdges, Cross] <;> omega

private theorem Run.bounds (r : Run) {x : Nat} (hx : x ∈ r.values) : r.lo ≤ x ∧ x ≤ r.hi := by
  obtain ⟨i, hi, hx⟩ := List.mem_iff_getElem.mp hx
  subst x
  have hp : 0 < r.values.length := List.length_pos_iff.mpr r.nonempty
  have he : r.values.length - 1 < r.values.length := by omega
  have hhead : r.lo = r.values[0] := by cases r with | mk xs hn hs => cases xs <;> simp_all [Run.lo]
  have hlast : r.hi = r.values[r.values.length - 1] := List.getLast_eq_getElem r.nonempty
  rw [hhead, hlast]
  constructor
  · cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.le_of_lt (r.increasing.rel_getElem_of_lt hp hi (by omega))
  · rcases Nat.eq_or_lt_of_le (show i ≤ r.values.length - 1 by omega) with h | h
    · simp only [h, Nat.le_refl]
    · exact Nat.le_of_lt (r.increasing.rel_getElem_of_lt hi he h)

private theorem edge_bounds {r : Run} {e : Edge} (h : e ∈ ascents r.values) :
    r.lo ≤ e.1 ∧ e.1 ≤ r.hi ∧ r.lo ≤ e.2 ∧ e.2 ≤ r.hi := by
  have he : e ∈ edges r.values := (List.mem_filter.mp h).1
  obtain ⟨hx, hy⟩ := List.of_mem_zip (show e ∈ r.values.zip r.values.tail from he)
  exact ⟨(r.bounds hx).1, (r.bounds hx).2,
    (r.bounds (List.mem_of_mem_tail hy)).1, (r.bounds (List.mem_of_mem_tail hy)).2⟩

private def AvoidRuns (backward : Bool) (r s : Run) : Prop :=
  ∀ e ∈ ascents r.values, ∀ f ∈ ascents s.values, AvoidEdges backward e f

private theorem avoids_disjoint {r s : Run} (backward : Bool) (h : Up r s ∨ Up s r) :
    AvoidRuns backward r s := by
  intro e he f hf
  obtain ⟨el, eh, e'l, e'h⟩ := edge_bounds he
  obtain ⟨fl, fh, f'l, f'h⟩ := edge_bounds hf
  rcases h with h | h <;> unfold Up at h <;>
    cases backward <;> simp [AvoidEdges, Cross] <;> omega

private theorem Step.avoids {xs ys : List Run} (st : Step xs ys) (backward : Bool) :
    xs.Pairwise (AvoidRuns backward) ↔ ys.Pairwise (AvoidRuns backward) := by
  induction st with
  | @swap a b xs h =>
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    have ab := avoids_disjoint backward (.inl h)
    have ba := avoids_disjoint backward (.inr h)
    simp only [ab, ba, true_and]
    exact and_left_comm
  | @cons a xs ys h ih =>
    simp only [List.pairwise_cons, h.perm.mem_iff, ih]

private theorem Steps.avoids {xs ys : List Run} (st : Steps xs ys) (backward : Bool) :
    xs.Pairwise (AvoidRuns backward) ↔ ys.Pairwise (AvoidRuns backward) := by
  induction st with
  | refl => rfl
  | tail _ t ih => exact ih.trans (t.avoids backward)

private theorem flip_avoids (xs : List Run) (backward : Bool) :
    (flip xs).Pairwise (AvoidRuns (!backward)) ↔ xs.Pairwise (AvoidRuns backward) := by
  rw [flip, ← (normalize_steps _).avoids _, List.pairwise_reverse]
  have rel (a b : Run) : AvoidRuns (!backward) b a ↔ AvoidRuns backward a b := by
    constructor <;> intro h e he f hf <;>
      cases backward <;> exact h f hf e he
  exact ⟨fun h => h.imp (fun h' => (rel _ _).mp h'),
    fun h => h.imp (fun h' => (rel _ _).mpr h')⟩


private theorem ascents_cons_cons (a b : Nat) (xs : List Nat) :
    ascents (a :: b :: xs) =
      if a < b then (a, b) :: ascents (b :: xs) else ascents (b :: xs) := by
  by_cases h : a < b <;> simp [ascents, edges, List.zip, h]

private theorem ascents_append_of_boundary {u v : List Nat} (hu : u ≠ []) (hv : v ≠ [])
    (h : ¬ u.getLast hu < v.headD 0) :
    ascents (u ++ v) = ascents u ++ ascents v := by
  induction u with
  | nil => contradiction
  | cons a us ih =>
    cases us with
    | nil =>
      cases v with
      | nil => contradiction
      | cons b bs =>
        change ¬ a < b at h
        change ascents (a :: b :: bs) = [] ++ ascents (b :: bs)
        rw [ascents_cons_cons, ite_eq_right h]
        rfl
    | cons b bs =>
      change ascents (a :: b :: (bs ++ v)) = ascents (a :: b :: bs) ++ ascents v
      have ht := ih (by simp) h
      change ascents (b :: (bs ++ v)) = ascents (b :: bs) ++ ascents v at ht
      rw [ascents_cons_cons, ascents_cons_cons, ht]
      split <;> rfl

private theorem flatten_head (r : Run) (rs : List Run) :
    (flatten (r :: rs)).headD 0 = r.lo := by
  obtain ⟨xs, hne, hs⟩ := r
  cases xs with
  | nil => contradiction
  | cons x xs => rfl

private theorem flatten_nonempty (r : Run) (rs : List Run) : flatten (r :: rs) ≠ [] := by
  intro h
  exact r.nonempty (List.append_eq_nil_iff.mp h).1

private theorem ascents_flatten {rs : List Run} (hn : Normal rs) :
    ascents (flatten rs) = rs.flatMap (fun r => ascents r.values) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => simp [flatten]
    | cons s ss =>
      obtain ⟨ht, hb⟩ := normal_cons.mp hn
      have hs : ¬ r.values.getLast r.nonempty < (flatten (s :: ss)).headD 0 := by
        rw [flatten_head]
        exact hb _ rfl
      change ascents (r.values ++ flatten (s :: ss)) =
        ascents r.values ++ (s :: ss).flatMap (fun r => ascents r.values)
      rw [ascents_append_of_boundary r.nonempty (flatten_nonempty s ss) hs, ih ht]

private theorem avoids_flatten {rs : List Run} (hn : Normal rs) (backward : Bool) :
    (edges (flatten rs)).Pairwise (AvoidEdges backward) ↔ rs.Pairwise (AvoidRuns backward) := by
  rw [← pairwise_ascents, ascents_flatten hn, List.pairwise_flatMap]
  exact ⟨And.right, fun h => ⟨fun r _ => avoids_within_run r backward, h⟩⟩

/-- The two selected pairs occupy positions i,i+1 and j,j+1, using zero-based indices.
    false represents 13-24 and true represents 24-13. -/
private def Avoid (backward : Bool) (p : List Nat) : Prop :=
  ∀ (i j : Nat) (hij : i + 1 < j) (hj : j + 1 < p.length),
    AvoidEdges backward (p[i]'(by omega), p[i+1]'(by omega))
      (p[j]'(by omega), p[j+1])

private theorem avoids_iff_edges (p : List Nat) (backward : Bool) :
    Avoid backward p ↔ (edges p).Pairwise (AvoidEdges backward) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    rw [edge_at hi, edge_at hj]
    by_cases hsep : i + 1 < j
    · exact h i j hsep (by rw [edge_length] at hj; omega)
    · have he : i + 1 = j := by omega
      simp only [he]
      cases backward
      · simp [AvoidEdges, Cross]
      · simp [AvoidEdges, Cross]
        omega
  · intro h i j hij hj
    have hi' : i < (edges p).length := by rw [edge_length]; omega
    have hj' : j < (edges p).length := by rw [edge_length]; omega
    have hh := h i j hi' hj' (by omega)
    rwa [edge_at hi', edge_at hj'] at hh

private theorem transform_avoids (p : List Nat) (backward : Bool) :
    Avoid (!backward) (transform p) ↔ Avoid backward p := by
  have hn : Normal (flip (splitRuns p)) := normalize_normal _
  rw [avoids_iff_edges, transform, avoids_flatten hn, flip_avoids,
    ← avoids_flatten (splitRuns_normal p), flatten_splitRuns, avoids_iff_edges]

/-- Permutations of [n], with the order of a list supplying its positions. -/
private def Permutes (n : Nat) (p : List Nat) : Prop := p.Perm (List.range' 1 n)

/-- Lists permuting `[n]` that avoid `13-24` when `backward` is false,
and `24-13` when `backward` is true. -/
def Avoiders (n : Nat) (backward : Bool) : Type :=
  { p : List Nat // Permutes n p ∧ Avoid backward p }

private def avoiderMap (n : Nat) (backward : Bool) (p : Avoiders n backward) :
    Avoiders n (!backward) :=
  ⟨transform p.val, (transform_perm _).trans p.property.1,
    (transform_avoids _ _).mpr p.property.2⟩

private def forward (n : Nat) : Avoiders n false → Avoiders n true := avoiderMap n false
private def backward (n : Nat) : Avoiders n true → Avoiders n false := avoiderMap n true

private theorem all_size_bijection (n : Nat) :
    (∀ p, backward n (forward n p) = p) ∧
    (∀ p, forward n (backward n p) = p) := by
  constructor <;> intro p <;> exact Subtype.ext (transform_involution p.val)

private def avoiderEquiv (n : Nat) : Avoiders n false ≃ Avoiders n true where
  toFun := forward n
  invFun := backward n
  left_inv := (all_size_bijection n).1
  right_inv := (all_size_bijection n).2

/-- Beaton and Britt, Conjecture 6.1(2), including the empty permutation. -/
theorem result (n : Nat) : Nat.card (Avoiders n false) = Nat.card (Avoiders n true) :=
  Nat.card_congr (avoiderEquiv n)

end D5.S3.Combinatorics.Permutation.BeatonBrittWilfEquivalence
