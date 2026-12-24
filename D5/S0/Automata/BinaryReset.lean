/- GID: D5/S0/Automata/BinaryReset
   generality: I
   mirror-B: D5/B/S0/Automata/BinaryReset
   mirror-E: none(waiver:binary-reset-length-bound)
   anchors: []
   utility: none
   digest: A Landau upper bound for binary reset words minimal under scattered deletion. -/

import D5.S0.Automata.FernauRystsovIntermediateReset
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-! Unary powers, greedy subsequence avoidance and the longest minimal reset.
The finite upper bound is from trureturing-research #262. -/

set_option autoImplicit false
noncomputable section

namespace D5.S0.Automata.BinaryReset

open Function Set
open FernauRystsovIntermediateReset (Threshold)

/-- Maximum order of a permutation on n points. -/
def landau (n : ℕ) : ℕ :=
  Finset.univ.sup (fun e : Equiv.Perm (Fin n) => orderOf e)

variable {n : ℕ}

private theorem on_cycle (f : Fin n → Fin n) (x : Fin n) {t : ℕ} (ht : n - 1 ≤ t) :
    f^[t] x ∈ periodicPts f := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => f^[i.val] x) (by simp)
  have loop (a b : Fin (n + 1)) (hab : a < b) (h : f^[a.val] x = f^[b.val] x) :
      f^[t] x ∈ periodicPts f := by
    have hp : IsPeriodicPt f (b.val - a.val) (f^[a.val] x) := by
      change f^[b.val - a.val] (f^[a.val] x) = f^[a.val] x
      rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), h]
    have hq := hp.apply_iterate (t - a.val)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega)] at hq
    exact mk_mem_periodicPts (by omega) hq
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact loop i j hlt he
  · exact loop j i hlt he.symm

private theorem extension (f : Fin n → Fin n) :
    ∃ e : Equiv.Perm (Fin n), ∀ (t : ℕ) (x : Fin n), x ∈ periodicPts f →
      (e ^ t) x = f^[t] x := by
  classical
  let g := fun x => if x ∈ periodicPts f then f x else x
  have hs : Surjective g := by
    intro y
    by_cases hy : y ∈ periodicPts f
    · obtain ⟨x, hx, hxy⟩ := (bijOn_periodicPts f).surjOn hy
      exact ⟨x, by simp [g, hx, hxy]⟩
    · exact ⟨y, by simp [g, hy]⟩
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective g
    ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨e, fun t x hx => ?_⟩
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have he : e x = f x := ite_eq_left hx
    rw [pow_succ, Equiv.Perm.mul_apply, he, ih _ ((bijOn_periodicPts f).mapsTo hx),
      iterate_succ_apply]

private theorem repeat_power (f : Fin n → Fin n) :
    ∃ p : ℕ, 0 < p ∧ p ≤ landau n ∧ ∀ t : ℕ, n - 1 ≤ t → ∀ x, f^[t+p] x = f^[t] x := by
  obtain ⟨e, he⟩ := extension f
  refine ⟨orderOf e, orderOf_pos e, Finset.le_sup (f := fun z => orderOf z)
    (Finset.mem_univ e), fun t ht x => ?_⟩
  rw [Nat.add_comm, iterate_add_apply, ← he _ _ (on_cycle f x ht), pow_orderOf_eq_one]
  rfl

/-- A reset acts constantly on the entire state space. -/
def Resets (A : DFA Bool (Fin n)) (w : List Bool) : Prop :=
  ∃ q, (fun p => A.evalFrom p w) '' univ = {q}

/-- Minimality compares all scattered subsequences, including simultaneous deletions. -/
def Minimal (A : DFA Bool (Fin n)) (w : List Bool) : Prop :=
  Resets A w ∧ ∀ v, v.Sublist w → Resets A v → w.length ≤ v.length

/-- The lengths attained across all binary automata of the specified threshold. -/
def lengths (n h : ℕ) : Set ℕ :=
  {l | ∃ (A : DFA Bool (Fin n)) (w : List Bool),
    Threshold List.length A h ∧ Minimal A w ∧ w.length = l}

/-- The largest attained length, with value zero when there are no witnesses. -/
def longest (n h : ℕ) : ℕ := sSup (lengths n h)

private theorem eval_repeat (A : DFA Bool (Fin n)) (x : Fin n) (a : Bool) (t : ℕ) :
    A.evalFrom x (List.replicate t a) = (fun y => A.step y a)^[t] x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, DFA.evalFrom_cons, ih, iterate_succ_apply]

private theorem resets_iff (A : DFA Bool (Fin n)) (w : List Bool) :
    Resets A w ↔ ∀ x y, A.evalFrom x w = A.evalFrom y w := by
  constructor
  · rintro ⟨q, h⟩
    have he (x : Fin n) : A.evalFrom x w = q :=
      mem_singleton_iff.mp (h ▸ mem_image_of_mem (fun p => A.evalFrom p w) (mem_univ x) :
        A.evalFrom x w ∈ ({q} : Set (Fin n)))
    exact fun x y => (he x).trans (he y).symm
  · intro h
    refine ⟨A.evalFrom A.start w, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact mem_singleton_iff.mpr (h x A.start)
    · exact singleton_subset_iff.mpr (mem_image_of_mem _ (mem_univ _))

private theorem small_repeat {A : DFA Bool (Fin n)} (l r : List Bool) (a : Bool)
    {k : ℕ} (hw : Minimal A (l ++ List.replicate k a ++ r))
    (j : ℕ) (hj : j ≤ k)
    (hr : Resets A (l ++ List.replicate j a ++ r)) : k ≤ j := by
  have sub : (List.replicate j a).Sublist (List.replicate k a) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [List.replicate_add]
    exact List.sublist_append_left _ _
  have h := hw.2 _ (List.Sublist.append (List.Sublist.append (List.Sublist.refl _) sub)
    (List.Sublist.refl _)) hr
  simp only [List.length_append, List.length_replicate] at h
  omega

private theorem interior {A : DFA Bool (Fin n)} (l r : List Bool) (a : Bool)
    {k : ℕ} (hw : Minimal A (l ++ List.replicate k a ++ r)) :
    k ≤ n + landau n - 2 := by
  obtain ⟨p, hp, hpg, h⟩ := repeat_power (fun s => A.step s a)
  by_contra! hlt
  have hn := A.start.isLt
  have ht : n - 1 ≤ k - p := by omega
  have he (x : Fin n) : A.evalFrom x (List.replicate k a) =
      A.evalFrom x (List.replicate (k-p) a) := by
    rw [eval_repeat, eval_repeat]
    simpa only [Nat.sub_add_cancel (show p ≤ k by omega)] using h (k-p) ht x
  have hsub : k ≤ k-p := by
    refine small_repeat l r a hw (k-p) (Nat.sub_le _ _) ?_
    have hw' := (resets_iff _ _).mp hw.1
    apply (resets_iff _ _).mpr
    intro x y
    simpa only [DFA.evalFrom_of_append, he] using hw' x y
  omega

private theorem initial {A : DFA Bool (Fin n)} (r : List Bool) (a : Bool)
    {k : ℕ} (hw : Minimal A (List.replicate k a ++ r)) : k ≤ n-1 := by
  by_cases hk : k ≤ n-1
  · exact hk
  let f := fun s => A.step s a
  have onto (x : Fin n) : ∃ y, f^[k] y = f^[n-1] x := by
    have hx := on_cycle f x (t := n-1) le_rfl
    obtain ⟨j, hj, hper⟩ := mem_periodicPts.mp hx
    let t := j * k - k
    have hk' : k ≤ j * k := Nat.le_mul_of_pos_left _ hj
    refine ⟨f^[t] (f^[n-1] x), ?_⟩
    rw [← iterate_add_apply, show k + t = j * k by unfold t; omega]
    exact hper.mul_const k
  have hr := (resets_iff _ _).mp hw.1
  refine small_repeat [] r a hw (n-1) (by omega) ?_
  simp only [List.nil_append]
  apply (resets_iff _ _).mpr
  intro x y
  obtain ⟨u, hu⟩ := onto x
  obtain ⟨v, hv⟩ := onto y
  simp only [DFA.evalFrom_of_append, eval_repeat]
  change A.evalFrom (f^[n-1] x) r = A.evalFrom (f^[n-1] y) r
  rw [← hu, ← hv]
  simpa only [DFA.evalFrom_of_append, eval_repeat] using hr u v

private theorem terminal {A : DFA Bool (Fin n)} (l : List Bool) (a : Bool)
    {k : ℕ} (hw : Minimal A (l ++ List.replicate k a)) : k ≤ n-1 := by
  by_cases hk : k ≤ n-1
  · exact hk
  let f := fun s => A.step s a
  obtain ⟨e, he⟩ := extension f
  apply small_repeat l [] a (k := k) (by simpa using hw) (n-1) (by omega)
  rw [List.append_nil]
  apply (resets_iff _ _).mpr
  intro x y
  simp only [DFA.evalFrom_of_append, eval_repeat]
  apply (e ^ (k-(n-1))).injective
  rw [he _ _ (on_cycle f _ le_rfl), he _ _ (on_cycle f _ le_rfl),
    ← iterate_add_apply, Nat.sub_add_cancel (by omega), ← iterate_add_apply,
    Nat.sub_add_cancel (by omega)]
  simpa only [DFA.evalFrom_of_append, eval_repeat] using (resets_iff _ _).mp hw.1 x y

private theorem split_first (a : Bool) (x : List Bool) :
    (∃ k, x = List.replicate k (!a)) ∨
    ∃ k y, x = List.replicate k (!a) ++ a :: y := by
  induction x with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b x ih =>
    by_cases h : b = a
    · subst b
      exact Or.inr ⟨0, x, rfl⟩
    have h' : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    rcases ih with ⟨k, rfl⟩ | ⟨k, y, rfl⟩
    · exact Or.inl ⟨k+1, by rw [List.replicate_succ]⟩
    · exact Or.inr ⟨k+1, y, by rw [List.replicate_succ]; rfl⟩

private theorem skip_first (s : List Bool) (a : Bool) (k : ℕ) (y : List Bool)
    (h : ¬ (a :: s).Sublist (List.replicate k (!a) ++ a :: y)) :
    ¬ s.Sublist y := by
  intro hs
  exact h ((hs.cons_cons a).trans (List.sublist_append_right _ _))

private theorem tail_bound {A : DFA Bool (Fin n)} (s : List Bool) (a : Bool)
    (l x : List Bool) (hw : Minimal A (l ++ x)) (ha : ¬ (a :: s).Sublist x) :
    x.length ≤ s.length * (n + landau n - 2 + 1) + (n-1) := by
  induction s generalizing a l x with
  | nil =>
    rcases split_first a x with ⟨k, rfl⟩ | ⟨k, y, rfl⟩
    · simpa using terminal l _ hw
    · exact (skip_first [] a k y ha (List.nil_sublist _)).elim
  | cons b s ih =>
    rcases split_first a x with ⟨k, rfl⟩ | ⟨k, y, rfl⟩
    · simp only [List.length_replicate]
      exact le_trans (terminal l _ hw) (Nat.le_add_left _ _)
    · have h1 := interior l (a :: y) (!a) (k := k) (A := A) (by simpa using hw)
      have h2 := ih b (l ++ List.replicate k (!a) ++ [a]) y
        (by simpa using hw) (skip_first _ a k y ha)
      simp only [List.length_append, List.length_replicate, List.length_cons, Nat.succ_mul]
      omega

private theorem bound_word {h : ℕ} {A : DFA Bool (Fin n)} {w : List Bool}
    (hh : 3 ≤ h) (ht : Threshold List.length A h) (hw : Minimal A w) :
    w.length ≤ (h-2) * landau n + h*n - h + 1 := by
  obtain ⟨u, hu, hr, _⟩ := ht
  have hn : 1 ≤ n := by have := A.start.isLt; omega
  obtain ⟨p, hp, hpg, _⟩ := repeat_power (n := n) id
  have hg : 1 ≤ landau n := hp.trans_le hpg
  by_cases ha : u.Sublist w
  · have hshort := hw.2 u ha hr
    by_cases hn' : 2 ≤ n
    · have hv := Nat.mul_le_mul_left h hn'
      omega
    · have hn1 : n = 1 := by omega
      subst n
      have he : Resets A [] := (resets_iff _ _).mpr fun x y => Subsingleton.elim _ _
      have := hw.2 [] (List.nil_sublist _) he
      simp only [List.length_nil] at this
      omega
  match u with
  | [] | [_] => simp at hu; omega
  | a :: b :: s =>
    simp only [List.length_cons] at hu
    rcases split_first a w with ⟨k, rfl⟩ | ⟨k, y, rfl⟩
    · have hi := terminal (A := A) [] (!a) (k := k) hw
      have hnm := Nat.mul_le_mul_right n hh
      have hmul := Nat.mul_le_mul_left (h-2) hg
      rw [Nat.mul_one] at hmul
      rw [List.length_replicate]
      omega
    · have hi := initial (a :: y) (!a) hw
      have ht' := tail_bound (A := A) s b (List.replicate k (!a) ++ [a]) y
        (by simpa using hw) (skip_first _ a k y ha)
      rw [show n + landau n - 2 + 1 = n + landau n - 1 by omega,
        Nat.mul_sub, Nat.mul_add, Nat.mul_one] at ht'
      have hl := Nat.mul_le_mul_left s.length hn
      rw [Nat.mul_one] at hl
      rw [← hu, show s.length + 1 + 1 - 2 = s.length by omega,
        Nat.succ_mul, Nat.succ_mul, List.length_append, List.length_replicate, List.length_cons]
      omega

/-- The finite Landau bound, with attainment whenever the threshold is realized. -/
theorem result (h n : ℕ) (hh : 3 ≤ h) :
    longest n h ≤ (h-2) * landau n + h*n - h + 1 ∧
      ((lengths n h).Nonempty → IsGreatest (lengths n h) (longest n h)) := by
  have hb : ∀ l ∈ lengths n h, l ≤ (h-2) * landau n + h*n - h + 1 := by
    rintro _ ⟨A, w, ht, hw, rfl⟩
    exact bound_word hh ht hw
  have hbd : BddAbove (lengths n h) := ⟨_, fun _ hl => hb _ hl⟩
  refine ⟨?_, fun hs => ⟨Nat.sSup_mem hs hbd, fun _ hl => le_csSup hbd hl⟩⟩
  exact csSup_le' (fun l hl => hb l hl)

end D5.S0.Automata.BinaryReset
