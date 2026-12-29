/- GID: D5/S3/ObserverMemory/Dynamics/SerialBooleanCorrection
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/SerialBooleanCorrection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A local two-table Boolean correction rule has a sharp finite edit budget. -/

import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-! Local correction of two serial Boolean tables.

A query visits a row in the first table and then a row in the second. An error bit determines
the target from the old output. The correction sets the first row to the target if they differ,
and corrects the second row otherwise. Each edit decreases the sum of the two Hamming distances
to the target and the identity, respectively. The only states with maximal potential already
realize the target. Thus arbitrary schedules have a finite edit bound, recurrent errors imply
eventual agreement, and a single pass followed by one repeat attains the bound.
-/

namespace D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection

variable {I : Type*}

/-- A Boolean table followed by a unary Boolean table. -/
structure Tables (I : Type*) where
  hidden : I → Bool
  output : Bool → Bool

/-- The readout through the two successive tables. -/
def Tables.predict (s : Tables I) (i : I) : Bool := s.output (s.hidden i)

variable [DecidableEq I]

/-- Flip a fixed subset of the two entries visited before the update, on error only. -/
def Tables.flipVisited (s : Tables I) (i : I) (error first second : Bool) : Tables I :=
  if error then
    ⟨if first then Function.update s.hidden i (!(s.hidden i)) else s.hidden,
      if second then Function.update s.output (s.hidden i) (!(s.predict i)) else s.output⟩
  else s

/-- Process a finite list using the same fixed subset at every error. -/
def fixedRun (target : I → Bool) (first second : Bool) (init : Tables I) (queries : List I) :
    Tables I :=
  queries.foldl (fun s i => s.flipVisited i (s.predict i != target i) first second) init

private theorem bothFlip_fails (target : I → Bool) (a b : I) (hab : target a ≠ target b)
    (s : Tables I) (i : I) (he : s.predict i ≠ target i) :
    ¬ ∀ j, (s.flipVisited i (s.predict i != target i) true true).predict j = target j := by
  have heb : (s.predict i != target i) = true := bne_iff_ne.mpr he
  rw [heb]
  let bit := s.hidden i
  let g := Function.update s.output bit (!(s.output bit))
  change ¬ ∀ j, g (Function.update s.hidden i (!bit) j) = target j
  by_cases hg : s.output (!bit) = s.output bit
  · intro h
    apply he
    simpa only [Function.update_self, g, Function.update_of_ne (Bool.not_ne_self bit), hg,
      bit, Tables.predict] using h i
  · have hgconst (x : Bool) : g x = !(s.output bit) := by
      by_cases h : x = bit
      · subst x
        exact Function.update_self _ _ _
      · have hx := Bool.eq_not_of_ne h
        dsimp only [g]
        rw [Function.update_of_ne h, hx]
        exact Bool.eq_not_of_ne hg
    intro h
    exact hab ((h a).symm.trans ((hgconst _).trans ((hgconst _).symm.trans (h b))))

private theorem fixed_subset_not_solving (target : I → Bool) (first second h₀ g₀ : Bool) (queries : List I)
    (h : ∃ a b, target a ≠ target b) :
    ¬ ∀ i, (fixedRun target first second ⟨fun _ => h₀, fun _ => g₀⟩ queries).predict i = target i := by
  obtain ⟨a, b, hab⟩ := h
  have snoc (sel₁ sel₂ : Bool) (q : List I) (i : I) :
      let s := fixedRun target sel₁ sel₂ ⟨fun _ => h₀, fun _ => g₀⟩ q
      fixedRun target sel₁ sel₂ ⟨fun _ => h₀, fun _ => g₀⟩ (q ++ [i]) =
        s.flipVisited i (s.predict i != target i) sel₁ sel₂ := by
    simp [fixedRun, List.foldl_append]
  by_cases hf : first = false
  · subst first
    have hv (s : Tables I) (i : I) (err : Bool) :
        (s.flipVisited i err false second).hidden = s.hidden := by cases err <;> rfl
    have hh : (fixedRun target false second ⟨fun _ => h₀, fun _ => g₀⟩ queries).hidden = fun _ => h₀ := by
      induction queries using List.reverseRecOn with
      | nil => rfl
      | append_singleton q i ih => rw [snoc, hv, ih]
    intro hs
    simp only [Tables.predict, hh] at hs
    exact hab ((hs a).symm.trans (hs b))
  · have hf' : first = true := Bool.eq_not_of_ne hf
    subst first
    by_cases hg : second = false
    · subst second
      have hv (s : Tables I) (i : I) (err : Bool) :
          (s.flipVisited i err true false).output = s.output := by cases err <;> rfl
      have ho : (fixedRun target true false ⟨fun _ => h₀, fun _ => g₀⟩ queries).output = fun _ => g₀ := by
        induction queries using List.reverseRecOn with
        | nil => rfl
        | append_singleton q i ih => rw [snoc, hv, ih]
      intro hs
      simp only [Tables.predict, ho] at hs
      exact hab ((hs a).symm.trans (hs b))
    · have hg' : second = true := Bool.eq_not_of_ne hg
      subst second
      induction queries using List.reverseRecOn with
      | nil =>
        intro hs
        exact hab ((hs a).symm.trans (hs b))
      | append_singleton q i ih =>
        rw [snoc]
        let s := fixedRun target true true ⟨fun _ => h₀, fun _ => g₀⟩ q
        change ¬ ∀ j, (s.flipVisited i (s.predict i != target i) true true).predict j = target j
        by_cases he : s.predict i = target i
        · simpa [Tables.flipVisited, he] using ih
        · exact bothFlip_fails target a b hab s i he

/-- With constant initial tables, every fixed subset leaves an error for any nonconstant target. -/
theorem fixed_subset_fails (target : I → Bool) (first second h₀ g₀ : Bool) (queries : List I)
    (h : ∃ a b, target a ≠ target b) :
    ∃ i, (fixedRun target first second ⟨fun _ => h₀, fun _ => g₀⟩ queries).predict i = !(target i) := by
  classical
  by_contra! hn
  apply fixed_subset_not_solving target first second h₀ g₀ queries h
  intro i
  by_contra he
  exact hn i (Bool.eq_not_of_ne he)

/-- Apply a correction using the two old visited entries and the error bit. -/
def Tables.correct (s : Tables I) (i : I) (error : Bool) : Tables I :=
  if error then
    let bit := !(s.predict i)
    if s.hidden i = bit then
      { s with output := Function.update s.output (s.hidden i) bit }
    else
      { s with hidden := Function.update s.hidden i bit }
  else s

/-- The state after a given number of queries. -/
def run (target : I → Bool) (query : ℕ → I) (init : Tables I) : ℕ → Tables I
  | 0 => init
  | t + 1 =>
    let s := run target query init t
    let i := query t
    s.correct i (s.predict i != target i)

/-- The number of row edits so far. Each error causes one edit. -/
def edits (target : I → Bool) (query : ℕ → I) (init : Tables I) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    edits target query init t + if (run target query init t).predict (query t) = target (query t)
      then 0 else 1

private theorem correct_eq (target : I → Bool) (s : Tables I) (i : I) :
    s.correct i (s.predict i != target i) =
      if s.predict i = target i then s
      else if s.hidden i = target i then
        { s with output := Function.update s.output (s.hidden i) (target i) }
      else
        { s with hidden := Function.update s.hidden i (target i) } := by
  unfold Tables.correct
  cases hp : s.predict i <;> cases ht : target i <;> simp_all

variable [Fintype I]

/-- Distance to the representation with the target as the first table and identity as the second. -/
def potential (target : I → Bool) (s : Tables I) : ℕ :=
  hammingDist s.hidden target + hammingDist s.output id

private theorem hamming_update {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → Bool) (j : J) (hj : a j ≠ b j) :
    hammingDist (Function.update a j (b j)) b + 1 = hammingDist a b := by
  have he : (Finset.univ.filter fun k => Function.update a j (b j) k ≠ b k) =
      (Finset.univ.filter fun k => a k ≠ b k).erase j := by
    ext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [hk]
  unfold hammingDist
  rw [he, Finset.card_erase_add_one]
  simp [hj]

private theorem step_balance (target : I → Bool) (s : Tables I) (i : I) :
    potential target (s.correct i (s.predict i != target i)) +
      (if s.predict i = target i then 0 else 1) = potential target s := by
  rw [correct_eq]
  split_ifs with he hh
  · simp
  · have hp : s.output (s.hidden i) ≠ id (s.hidden i) := by
      change s.predict i ≠ s.hidden i
      rwa [hh]
    have h := hamming_update s.output id (s.hidden i) hp
    dsimp only [id] at h
    simp only [potential]
    rw [← hh, Nat.add_assoc, h]
  · have h := hamming_update s.hidden target i hh
    simp only [potential]
    omega

private theorem edit_balance (target : I → Bool) (query : ℕ → I) (init : Tables I) (t : ℕ) :
    edits target query init t + potential target (run target query init t) =
      potential target init := by
  induction t with
  | zero => simp [edits, run]
  | succ t ih =>
    have hs := step_balance target (run target query init t) (query t)
    simp only [run, edits]
    omega

omit [Fintype I] in
private theorem correct_run (target : I → Bool) (query : ℕ → I) (init : Tables I)
    (h : ∀ i, init.predict i = target i) (t : ℕ) :
    run target query init t = init ∧ edits target query init t = 0 := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    simp [run, edits, ih.1, ih.2, Tables.correct, h]

private theorem max_dist_iff {J : Type*} [Fintype J] (a b : J → Bool) :
    hammingDist a b = Fintype.card J ↔ ∀ j, a j ≠ b j := by
  classical
  rw [hammingDist, Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]
  simp

omit [DecidableEq I] in
private theorem potential_bound_of_error (target : I → Bool) (s : Tables I)
    (i : I) (he : s.predict i ≠ target i) :
    potential target s ≤ Fintype.card I + 1 := by
  have hh : hammingDist s.hidden target ≤ Fintype.card I := hammingDist_le_card_fintype
  have ho : hammingDist s.output id ≤ 2 := by
    simpa using (hammingDist_le_card_fintype (x := s.output) (y := id))
  by_contra! h
  have hH : hammingDist s.hidden target = Fintype.card I := by unfold potential at h; omega
  have hO : hammingDist s.output id = Fintype.card Bool := by
    simp only [Fintype.card_bool]
    unfold potential at h
    omega
  have hx := (max_dist_iff _ _).mp hH i
  have hy := (max_dist_iff _ _).mp hO (s.hidden i)
  change s.output (s.hidden i) ≠ s.hidden i at hy
  change s.output (s.hidden i) ≠ target i at he
  revert hx hy he
  generalize s.hidden i = b
  generalize s.output b = out, target i = y
  cases b <;> cases out <;> cases y <;> simp

/-- Each edit lowers the potential by one. The number of edits in every finite prefix is bounded
by one more than the number of hidden rows. -/
theorem edit_bound (target : I → Bool) (query : ℕ → I) (init : Tables I) (t : ℕ) :
    edits target query init t + potential target (run target query init t) =
      potential target init ∧ edits target query init t ≤ Nat.succ (Fintype.card I) := by
  refine ⟨edit_balance target query init t, ?_⟩
  by_cases h : ∀ i, init.predict i = target i
  · simp [(correct_run target query init h t).2]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hb := edit_balance target query init t
    have hp := potential_bound_of_error target init i hi
    omega

/-- A schedule learns exactly when every row that is persistently wrong is visited again.
The reached correct state is then stable. -/
theorem learns_iff (target : I → Bool) (query : ℕ → I) (init : Tables I) :
    (∃ N, (∀ n ≥ N, run target query init n = run target query init N) ∧
      ∀ i, (run target query init N).predict i = target i) ↔
    ∀ i N, (∀ n ≥ N, (run target query init n).predict i = !(target i)) →
      ∃ n ≥ N, query n = i := by
  constructor
  · rintro ⟨N, hs, h⟩ i N' he
    have hc := he (max N N') (le_max_right _ _)
    rw [hs _ (le_max_left _ _), h] at hc
    exact (Bool.ne_not.mpr rfl hc).elim
  · intro h
    classical
    let d n := potential target (run target query init n)
    have hmin : ∃ m, ∃ n, d n = m := ⟨d 0, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.find_spec hmin
    have hne (n : ℕ) : (run target query init n).predict (query n) ≠ target (query n) → d (n + 1) < d n := by
      intro hn
      have hh := step_balance target (run target query init n) (query n)
      simp only [ite_eq_right hn] at hh
      change d (n + 1) + 1 = d n at hh
      omega
    have hs (n : ℕ) (hn : N ≤ n) : run target query init n = run target query init N := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n _ ih =>
        have hp : (run target query init n).predict (query n) = target (query n) := by
          by_contra he
          have hd := hne n he
          have hm := Nat.find_min' hmin ⟨n + 1, rfl⟩
          have hd' : d n = d N := congrArg (potential target) ih
          omega
        simpa only [run, correct_eq, ite_eq_left hp] using ih
    refine ⟨N, hs, fun i => ?_⟩
    by_contra he
    obtain ⟨n, hn, hni⟩ := h i N fun t ht =>
      (congrArg (fun s : Tables I => s.predict i) (hs t ht)).trans (Bool.eq_not_of_ne he)
    have hd := hne n (by rwa [hs n hn, hni])
    have he' : d (n + 1) = d n :=
      congrArg (potential target) ((hs (n + 1) (by omega)).trans (hs n hn).symm)
    omega

/-- For every nonempty first table the bound is attained at the first correct state. -/
theorem edit_bound_attained [Nonempty I] :
    ∃ (target : I → Bool) (query : ℕ → I) (init : Tables I),
      let N := Nat.succ (Fintype.card I)
      edits target query init N = N ∧
      (∀ i, (run target query init N).predict i = target i) ∧
      ∀ t < N, ∃ i, (run target query init t).predict i ≠ target i := by
  classical
  let R := Fintype.card I
  let e : I ≃ Fin R := Fintype.equivFin I
  have hR : 0 < R := Fintype.card_pos
  let query (n : ℕ) : I := e.symm (if h : n < R then ⟨n, h⟩ else ⟨0, hR⟩)
  let target (_ : I) := true
  let init : Tables I := ⟨fun _ => false, fun _ => false⟩
  have hprefix (t : ℕ) (ht : t ≤ R) :
      (run target query init t).output = (fun _ => false) ∧
      (run target query init t).hidden = fun i => decide ((e i).val < t) := by
    induction t with
    | zero => simp [run, init]
    | succ t ih =>
      obtain ⟨hout, hhidden⟩ := ih (by omega)
      have hquery : (e (query t)).val = t := by
        simp [query, dite_eq_left (show t < R by omega)]
      have hh : (run target query init t).hidden (query t) = false := by simp [hhidden, hquery]
      have hp : (run target query init t).predict (query t) = false := by simp [Tables.predict, hout]
      rw [run, correct_eq, hp, hh]
      simp only [target, Bool.false_eq_true, ite_false, hout, true_and]
      funext i
      by_cases hi : i = query t
      · subst i
        simp [hquery]
      · have hne : (e i).val ≠ t := by
          intro h
          exact hi (e.injective (Fin.ext (h.trans hquery.symm)))
        rw [Function.update_of_ne hi, hhidden]
        change decide ((e i).val < t) = decide ((e i).val < t + 1)
        have heq : ((e i).val < t) ↔ ((e i).val < t + 1) := by omega
        simp only [heq]
  obtain ⟨ho, hh⟩ := hprefix R le_rfl
  have hh' : (run target query init R).hidden = target := by
    rw [hh]
    funext i
    simp [target, (e i).isLt]
  have hfinal : run target query init (R + 1) = ⟨target, id⟩ := by
    rw [run, correct_eq]
    simp only [Tables.predict, ho, hh', target, Bool.false_eq_true, ite_false, ite_true]
    congr
    funext b
    cases b <;> simp
  refine ⟨target, query, init, ?_, ?_, ?_⟩
  · have hb := edit_balance target query init (R + 1)
    have hi : potential target init = R + 1 := by
      have hh0 : hammingDist init.hidden target = R :=
        (max_dist_iff _ _).mpr (fun _ => Bool.false_ne_true)
      have ho0 : hammingDist init.output id = 1 := by
        change hammingDist (fun _ : Bool => false) id = 1
        decide
      change hammingDist init.hidden target + hammingDist init.output id = _
      rw [hh0, ho0]
    rw [hi, hfinal] at hb
    simpa [potential] using hb
  · change ∀ i, (run target query init (R + 1)).predict i = target i
    rw [hfinal]
    simp [Tables.predict]
  · intro t ht
    exact ⟨query 0, by simp [Tables.predict, (hprefix t (by omega)).1, target]⟩

end D5.S3.ObserverMemory.Dynamics.SerialBooleanCorrection
