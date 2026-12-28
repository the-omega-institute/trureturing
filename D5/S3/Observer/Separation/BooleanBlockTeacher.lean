/- GID: D5/S3/Observer/Separation/BooleanBlockTeacher
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanBlockTeacher
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact first-error hint alphabets and shortest row correction for Boolean blocks. -/

import D5.S3.Observer.Separation.BooleanBlockRowRadius
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Find

/-! Teacher hints for a prescribed erroneous query in a full product of Boolean blocks. -/

namespace D5.S3.Observer.Separation.BooleanBlockTeacher

open Finset Function
open D5.S3.Observer.Separation.BooleanBlockRowRadius (Tables rowDistance)
open D5.S3.Observer.Separation.FixedBlockBoolean (Realized)
open scoped BigOperators

variable {I J : Type*} {X : I → Type*}

/-- Select a hidden or output table at the current query. -/
abbrev Move (I J : Type*) := I ⊕ J

private abbrev Address (X : I → Type*) (J : Type*) :=
  (Σ i, X i) ⊕ (J × (I → Bool))

private def bits (s : Tables I X J) (x : ∀ i, X i) : I → Bool := fun i => s.hidden i (x i)

private def rows (s : Tables I X J) : Address X J → Bool
  | .inl ⟨i, x⟩ => s.hidden i x
  | .inr ⟨j, a⟩ => s.output a j

private def pack (r : Address X J → Bool) : Tables I X J :=
  ⟨fun i x => r (.inl ⟨i, x⟩), fun a j => r (.inr (j, a))⟩

private theorem rows_pack (r : Address X J → Bool) : rows (pack r) = r := by
  funext a
  rcases a with ⟨i, x⟩ | ⟨j, v⟩ <;> rfl

private theorem rows_injective : Injective (rows (I := I) (X := X) (J := J)) := by
  intro s t h
  exact congrArg pack h

private def address (s : Tables I X J) (x : ∀ i, X i) : Move I J → Address X J
  | .inl i => .inl ⟨i, x i⟩
  | .inr j => .inr (j, bits s x)

/-- Flip the selected row at the address visited before the update. -/
noncomputable def flip (s : Tables I X J) (x : ∀ i, X i) (m : Move I J) : Tables I X J := by
  classical
  exact pack (Function.update (rows s) (address s x m) (!(rows s (address s x m))))

private theorem rows_flip_same (s : Tables I X J) (x : ∀ i, X i) (m : Move I J) :
    rows (flip s x m) (address s x m) = !(rows s (address s x m)) := by
  classical
  simp [flip, rows_pack]

private theorem rows_flip_other (s : Tables I X J) (x : ∀ i, X i) (m : Move I J)
    (a : Address X J) (h : a ≠ address s x m) :
    rows (flip s x m) a = rows s a := by
  classical
  simp [flip, rows_pack, h]

/-- The selected old visited row differs from the destination. -/
def ChangesToward (s t : Tables I X J) (x : ∀ i, X i) (m : Move I J) : Prop :=
  rows s (address s x m) ≠ rows t (address s x m)

private theorem find_move (s t : Tables I X J) (x : ∀ i, X i)
    (h : s.predict x ≠ t.predict x) : ∃ m : Move I J, ChangesToward s t x m := by
  classical
  by_contra! hn
  have hb : bits s x = bits t x := funext fun i => not_not.mp (hn (.inl i))
  apply h
  funext j
  change s.output (bits s x) j = t.output (bits t x) j
  rw [← hb]
  exact not_not.mp (hn (.inr j))

/-- The result of revising the current query toward the chosen destination. -/
noncomputable def guide (t s : Tables I X J) (x : ∀ i, X i) : Tables I X J := by
  classical
  exact if h : s.predict x ≠ t.predict x then flip s x (find_move s t x h).choose else s

/-- The states along a schedule when the teacher keeps one destination fixed. -/
noncomputable def run (t s : Tables I X J) (schedule : ℕ → ∀ i, X i) : ℕ → Tables I X J
  | 0 => s
  | n + 1 => guide t (run t s schedule n) (schedule n)

variable [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]

private theorem hamming_sum {K : Type*} [Fintype K] (a b : K → Bool) :
    hammingDist a b = ∑ k, (if a k = b k then 0 else 1) := by
  classical
  unfold hammingDist
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : a k = b k <;> simp [h]

private theorem distance_rows (s t : Tables I X J) :
    rowDistance s t = hammingDist (rows s) (rows t) := by
  simp only [rowDistance, hamming_sum, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_prod_type, rows]
  rfl

private theorem row_distance_zero {s t : Tables I X J} (h : rowDistance s t = 0) : s = t := by
  rw [distance_rows] at h
  exact rows_injective (eq_of_hammingDist_eq_zero h)

private theorem flip_edits (s : Tables I X J) (x : ∀ i, X i) (m : Move I J) :
    rowDistance s (flip s x m) = 1 := by
  classical
  rw [distance_rows, hammingDist]
  have he : (Finset.univ.filter fun a => rows s a ≠ rows (flip s x m) a) = {address s x m} := by
    ext a
    by_cases h : a = address s x m
    · subst a; simp [rows_flip_same]
    · simp [rows_flip_other s x m a h, h]
  rw [he, Finset.card_singleton]

private theorem progress {s t : Tables I X J} {x : ∀ i, X i} {m : Move I J}
    (h : ChangesToward s t x m) : rowDistance (flip s x m) t + 1 = rowDistance s t := by
  classical
  rw [distance_rows, distance_rows, hammingDist, hammingDist]
  let a := address s x m
  have he : (Finset.univ.filter fun b => rows (flip s x m) b ≠ rows t b) =
      (Finset.univ.filter fun b => rows s b ≠ rows t b).erase a := by
    ext b
    by_cases hb : b = a
    · subst b
      have ht : Bool.not (rows s a) = rows t a := (Bool.eq_not_of_ne (Ne.symm h)).symm
      simp only [a, mem_filter, mem_univ, true_and, rows_flip_same, ht, not_true_eq_false,
        mem_erase, ne_eq, not_true_eq_false, false_and]
    · simp [rows_flip_other s x m b hb, hb]
  rw [he, Finset.card_erase_add_one]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private theorem local_triangle (r s t : Tables I X J) :
    rowDistance r t ≤ rowDistance r s + rowDistance s t := by
  simpa only [distance_rows] using hammingDist_triangle (rows r) (rows s) (rows t)

/-- A fixed destination is a nearest table realization of its own prediction. -/
def Nearest (s t : Tables I X J) : Prop :=
  ∀ r : Tables I X J, r.predict = t.predict → rowDistance s t ≤ rowDistance s r

private theorem nearest_exists (s : Tables I X J) (f : Realized X (J → Bool)) :
    ∃ t : Tables I X J, t.predict = f.val ∧ Nearest s t := by
  classical
  obtain ⟨f, b, H, h⟩ := f
  have hex : ∃ n, ∃ t : Tables I X J, t.predict = f ∧ rowDistance s t = n :=
    ⟨_, ⟨b, H⟩, h, rfl⟩
  obtain ⟨t, ht, hd⟩ := Nat.find_spec hex
  refine ⟨t, ht, fun r hr => ?_⟩
  rw [hd]
  exact Nat.find_min' hex ⟨r, hr.trans ht, rfl⟩

/-- A hint scheme chooses an old visited row that differs from the fixed destination on each
erroneous query. The student receives the current tables, query and stated label record. -/
def HintFeasible {C : Type*} (record : (J → Bool) → C) (k : ℕ) : Prop :=
  ∃ decode : Tables I X J → (∀ i, X i) → C → Fin k → Move I J,
    ∀ (s t : Tables I X J) (x : ∀ i, X i), s.predict x ≠ t.predict x →
      ∃ h, ChangesToward s t x (decode s x (record (t.predict x)) h)

omit [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] in
private theorem enough {C A : Type*} [Fintype A] [Nonempty A] (record : (J → Bool) → C)
    (read : Tables I X J → (∀ i, X i) → C → A → Move I J)
    (hread : ∀ s t x, s.predict x ≠ t.predict x →
      ∃ z, ChangesToward s t x (read s x (record (t.predict x)) z))
    (k : ℕ) (hk : Fintype.card A ≤ k) :
    HintFeasible (X := X) record k := by
  classical
  let e := Fintype.equivFin A
  let get (z : Fin k) : A :=
    if h : z.val < Fintype.card A then e.symm ⟨z.val, h⟩ else Classical.arbitrary A
  refine ⟨fun s x c z => read s x c (get z), fun s t x err => ?_⟩
  obtain ⟨z, hz⟩ := hread s t x err
  have hget : get (Fin.castLE hk (e z)) = z := by simp [get, (e z).isLt]
  exact ⟨Fin.castLE hk (e z), by simpa only [hget] using hz⟩

omit [DecidableEq I] [∀ i, Fintype (X i)] in
private theorem enough_error [Nonempty J] (k : ℕ) (hk : Fintype.card I + Fintype.card J ≤ k) :
    HintFeasible (X := X) (fun _ : J → Bool => ()) k := by
  apply enough _ (fun _ _ _ (m : Move I J) => m) (fun s t x h => find_move s t x h)
  simpa using hk

omit [DecidableEq I] [∀ i, Fintype (X i)] in
private theorem enough_label [Nonempty J] (k : ℕ) (hk : Fintype.card I + 1 ≤ k) :
    HintFeasible (X := X) (id : (J → Bool) → J → Bool) k := by
  classical
  let read (s : Tables I X J) (x : ∀ i, X i) (y : J → Bool) (a : Option I) : Move I J :=
    match a with
    | some i => .inl i
    | none => .inr (if h : ∃ j, s.predict x j ≠ y j then h.choose else Classical.arbitrary J)
  refine enough id read ?_ k (by simpa using hk)
  intro s t x err
  by_cases h : ∃ i, s.hidden i (x i) ≠ t.hidden i (x i)
  · obtain ⟨i, hi⟩ := h
    exact ⟨some i, hi⟩
  · push Not at h
    have hb : bits s x = bits t x := funext h
    have hj := Function.ne_iff.mp err
    refine ⟨none, ?_⟩
    simp only [read, id_eq, dite_eq_left hj, ChangesToward, rows, address]
    have hu := hj.choose_spec
    change s.output (bits s x) _ ≠ t.output (bits t x) _ at hu
    rwa [← hb] at hu

private theorem forced_move (s : Tables I X J) (x : ∀ i, X i) (m : Move I J)
    (hinj : Injective (fun p : Move I J => (flip s x p).predict))
    (t : Tables I X J) (ht : t.predict = (flip s x m).predict)
    (hmin : Nearest s t) (p : Move I J) (hp : ChangesToward s t x p) :
    p = m := by
  have hd := hmin (flip s x m) ht.symm
  rw [flip_edits] at hd
  have hz := progress hp
  have he : flip s x p = t := row_distance_zero (by omega)
  exact hinj ((congrArg Tables.predict he).trans ht)

omit [Fintype J] in
private theorem distinguishable_moves [Nonempty J] (hsize : ∀ i, 2 ≤ Fintype.card (X i)) :
    ∃ (s : Tables I X J) (x : ∀ i, X i) (j₀ : J),
      (∀ m : Move I J, s.predict x ≠ (flip s x m).predict x) ∧
      Injective (fun m : Move I J => (flip s x m).predict) ∧
      ∀ a : Option I, (flip s x (a.elim (Sum.inr j₀) Sum.inl)).predict x =
        (flip s x (Sum.inr j₀)).predict x := by
  classical
  have hpair (i : I) : ∃ a b : X i, a ≠ b := by
    have h := hsize i
    by_contra! hn
    have : Subsingleton (X i) := ⟨hn⟩
    have hh := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (X i))
    omega
  choose x alt halt using hpair
  let j₀ := Classical.arbitrary J
  let zero : I → Bool := fun _ => false
  let s : Tables I X J := ⟨fun _ _ => false, fun a j => decide (j = j₀ ∧ a ≠ zero)⟩
  let mark (j : J) : J → Bool := fun k => decide (k = j)
  have base (y : ∀ i, X i) : s.predict y = fun _ => false := by
    funext j
    change decide (j = j₀ ∧ zero ≠ zero) = false
    simp
  have out_formula (j : J) (y : ∀ i, X i) :
      (flip s x (.inr j)).predict y = mark j := by
    have hhidden (i : I) : (flip s x (.inr j)).hidden i (y i) = false := by
      change rows (flip s x (.inr j)) (.inl ⟨i,y i⟩) = false
      rw [rows_flip_other s x (.inr j) _ (by simp [address])]
      rfl
    have hbits : bits (flip s x (.inr j)) y = zero := funext hhidden
    funext k
    change rows (flip s x (.inr j)) (.inr (k, bits (flip s x (.inr j)) y)) = _
    rw [hbits]
    by_cases hk : k = j
    · subst k
      have had : address s x (.inr j) = .inr (j, zero) := rfl
      rw [← had, rows_flip_same]
      change Bool.not (decide (j = j₀ ∧ zero ≠ zero)) = decide (j = j)
      simp
    · rw [rows_flip_other s x (.inr j) _ (by simp [address, hk])]
      simp [rows, s, mark, hk]
  have hidden_yes (i : I) (y : ∀ k, X k) (h : y i = x i) :
      (flip s x (.inl i)).predict y = mark j₀ := by
    funext j
    change rows (flip s x (.inl i)) (.inr (j, bits (flip s x (.inl i)) y)) = _
    rw [rows_flip_other s x (.inl i) _ (by simp [address])]
    have hnon : bits (flip s x (.inl i)) y ≠ zero := by
      intro he
      have hi := congrFun he i
      change rows (flip s x (.inl i)) (.inl ⟨i,y i⟩) = false at hi
      rw [h] at hi
      change rows (flip s x (.inl i)) (address s x (.inl i)) = false at hi
      rw [rows_flip_same] at hi
      exact Bool.false_ne_true hi.symm
    change decide (j = j₀ ∧ bits (flip s x (.inl i)) y ≠ zero) = _
    simp [hnon, mark]
  have hidden_no (i : I) (y : ∀ k, X k) (h : y i ≠ x i) :
      (flip s x (.inl i)).predict y = fun _ => false := by
    have hbits : bits (flip s x (.inl i)) y = zero := by
      funext k
      change rows (flip s x (.inl i)) (.inl ⟨k, y k⟩) = false
      have hne : (Sum.inl ⟨k, y k⟩ : Address X J) ≠ address s x (.inl i) := by
        intro he
        have hk := (Sigma.mk.inj_iff.mp (Sum.inl.inj he)).1
        subst k
        exact h (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj he)).2)
      rw [rows_flip_other s x (.inl i) _ hne]
      rfl
    funext j
    change rows (flip s x (.inl i)) (.inr (j, bits (flip s x (.inl i)) y)) = false
    rw [rows_flip_other s x (.inl i) _ (by simp [address]), hbits]
    change decide (j = j₀ ∧ zero ≠ zero) = false
    simp
  have mark_ne (j : J) : (fun _ => false) ≠ mark j := by
    intro h
    have he := congrFun h j
    simp [mark] at he
  refine ⟨s, x, j₀, ?_, ?_, ?_⟩
  · intro m
    cases m with
    | inl i => rw [base, hidden_yes i x rfl]; exact mark_ne j₀
    | inr j => rw [base, out_formula]; exact mark_ne j
  · intro m p he
    cases m with
    | inl i =>
      let y := Function.update x i (alt i)
      have hi : y i ≠ x i := by simp [y, Ne.symm (halt i)]
      have hy := congrFun he y
      dsimp only at hy
      cases p with
      | inl k =>
        by_contra h
        have hk : k ≠ i := fun hki => h (by rw [hki])
        have hyk : y k = x k := Function.update_of_ne hk _ _
        rw [hidden_no i y hi, hidden_yes k y hyk] at hy
        exact mark_ne j₀ hy
      | inr j =>
        rw [hidden_no i y hi, out_formula] at hy
        exact (mark_ne j hy).elim
    | inr j =>
      cases p with
      | inl i =>
        let y := Function.update x i (alt i)
        have hi : y i ≠ x i := by simp [y, Ne.symm (halt i)]
        have hy := congrFun he y
        dsimp only at hy
        rw [out_formula, hidden_no i y hi] at hy
        exact (mark_ne j hy.symm).elim
      | inr k =>
        have hx := congrFun (congrFun he x) j
        dsimp only at hx
        rw [out_formula, out_formula] at hx
        by_contra hj
        have h : j ≠ k := fun heq => hj (by rw [heq])
        simp [mark] at hx
        exact h hx
  · intro a
    cases a with
    | none => rfl
    | some i =>
      change (flip s x (.inl i)).predict x = (flip s x (.inr j₀)).predict x
      rw [hidden_yes i x rfl, out_formula]

private theorem necessary {C A : Type*} [Fintype A] (record : (J → Bool) → C) {k : ℕ}
    (hf : HintFeasible (X := X) record k) (s : Tables I X J) (x : ∀ i, X i)
    (witness : A → Move I J) (hw : Injective witness)
    (hinj : Injective (fun m : Move I J => (flip s x m).predict))
    (herr : ∀ a, s.predict x ≠ (flip s x (witness a)).predict x)
    (hrecord : ∃ c, ∀ a, record ((flip s x (witness a)).predict x) = c) :
    Fintype.card A ≤ k := by
  classical
  obtain ⟨decode, hdecode⟩ := hf
  obtain ⟨c, hc⟩ := hrecord
  have h (a : A) : ∃ z : Fin k, decode s x c z = witness a := by
    obtain ⟨z, hp⟩ := hdecode s (flip s x (witness a)) x (herr a)
    rw [hc a] at hp
    have hnear : Nearest s (flip s x (witness a)) := by
      intro r hr
      rw [flip_edits]
      by_contra! hd
      have he := row_distance_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hd))
      apply herr a
      rw [← hr, ← he]
    exact ⟨z, forced_move s x _ hinj _ rfl hnear _ hp⟩
  choose label hl using h
  have hi : Injective label := by
    intro a b he
    apply hw
    rw [← hl a, ← hl b, he]
  simpa using Fintype.card_le_of_injective label hi

/-- The minimum alphabet sizes with only an error and with the correct output label. -/
theorem hint_thresholds [Nonempty J] (hsize : ∀ i, 2 ≤ Fintype.card (X i)) (k : ℕ) :
    (HintFeasible (X := X) (fun _ : J → Bool => ()) k ↔ Fintype.card I + Fintype.card J ≤ k) ∧
    (HintFeasible (X := X) (id : (J → Bool) → J → Bool) k ↔ Nat.succ (Fintype.card I) ≤ k) := by
  obtain ⟨s, x, j₀, herr, hinj, hrecord⟩ :=
    distinguishable_moves (X := X) (J := J) hsize
  refine ⟨⟨fun hf => ?_, enough_error k⟩, ⟨fun hf => ?_, enough_label k⟩⟩
  · have h := necessary (fun _ => ()) hf s x (id : Move I J → Move I J)
      Function.injective_id hinj herr ⟨(), fun _ => rfl⟩
    simpa using h
  · let pick a : Move I J := Option.elim a (.inr j₀) Sum.inl
    have hp : Injective pick := by
      intro a b h
      cases a <;> cases b <;> simp_all [pick]
    have h := necessary id hf s x pick hp hinj (fun a => herr (pick a))
      ⟨_, hrecord⟩
    simpa [Nat.succ_eq_add_one] using h

/-- Total row modifications across a finite prefix of a state sequence. -/
def pathCost (state : ℕ → Tables I X J) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, rowDistance (state k) (state (k + 1))

private theorem guide_balance (t s : Tables I X J) (x : ∀ i, X i) :
    rowDistance s (guide t s x) + rowDistance (guide t s x) t = rowDistance s t := by
  classical
  by_cases h : s.predict x ≠ t.predict x
  · simp only [guide, dite_eq_left h]
    rw [flip_edits, Nat.add_comm]
    exact progress (find_move s t x h).choose_spec
  · have hg : guide t s x = s := by simp [guide, h]
    rw [hg, distance_rows s s, hammingDist_self, Nat.zero_add]

private theorem balance (t s : Tables I X J) (schedule : ℕ → ∀ i, X i) (n : ℕ) :
    pathCost (run t s schedule) n + rowDistance (run t s schedule n) t = rowDistance s t := by
  induction n with
  | zero => simp [pathCost, run]
  | succ n ih =>
    rw [pathCost, Finset.sum_range_succ, ← pathCost, Nat.add_assoc]
    have h := guide_balance t (run t s schedule n) (schedule n)
    change rowDistance (run t s schedule n) (run t s schedule (n + 1)) +
      rowDistance (run t s schedule (n + 1)) t = _ at h
    rw [h, ih]

private theorem cost_lower_bound (s t : Tables I X J) (nearest : Nearest s t)
    (state : ℕ → Tables I X J) (h₀ : state 0 = s) (n : ℕ)
    (hn : (state n).predict = t.predict) :
    rowDistance s t ≤ pathCost state n := by
  apply (nearest _ hn).trans
  clear hn
  induction n with
  | zero => rw [h₀, distance_rows]; simp [pathCost]
  | succ n ih =>
    rw [pathCost, Finset.sum_range_succ, ← pathCost]
    exact (local_triangle s (state n) (state (n + 1))).trans (Nat.add_le_add_right ih _)

private theorem terminal (s t : Tables I X J) (schedule : ℕ → ∀ i, X i)
    (fair : ∀ x N, (∀ n ≥ N, (run t s schedule n).predict x ≠ t.predict x) →
      ∃ n ≥ N, schedule n = x) :
    ∃ N, (run t s schedule N).predict = t.predict := by
  classical
  let d n := rowDistance (run t s schedule n) t
  have he : ∃ m, ∃ n, d n = m := ⟨d 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec he
  have hs (n : ℕ) (hn : N ≤ n) : run t s schedule n = run t s schedule N := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n _ ih =>
      by_cases h : (run t s schedule n).predict (schedule n) ≠ t.predict (schedule n)
      · have hd := progress (find_move (run t s schedule n) t (schedule n) h).choose_spec
        have hn : run t s schedule (n + 1) =
            flip (run t s schedule n) (schedule n) (find_move (run t s schedule n) t (schedule n) h).choose := by
          simp only [run, guide, dite_eq_left h]
        rw [← hn] at hd
        have hmin := Nat.find_min' he ⟨n + 1, rfl⟩
        have heq : d n = d N := congrArg (fun r => rowDistance r t) ih
        change d (n + 1) + 1 = d n at hd
        omega
      · simpa only [run, guide, dite_eq_right h] using ih
  refine ⟨N, funext fun x => ?_⟩
  by_contra hx
  obtain ⟨n, hn, hq⟩ := fair x N (fun k hk => by rw [hs k hk]; exact hx)
  have he' : (run t s schedule n).predict (schedule n) ≠ t.predict (schedule n) := by
    rw [hs n hn, hq]
    exact hx
  have hm := (find_move (run t s schedule n) t (schedule n) he').choose_spec
  have hstep : run t s schedule (n + 1) =
      flip (run t s schedule n) (schedule n) (find_move (run t s schedule n) t (schedule n) he').choose := by
    simp only [run, guide, dite_eq_left he']
  have hb := progress hm
  rw [← hstep, hs (n + 1) (by omega), hs n hn] at hb
  omega

/-- The teacher can choose a fixed nearest representation, reaches the target under persistent
error recurrence, and uses as few row edits as any path that reaches the target. -/
theorem shortest_correction (s : Tables I X J) (f : Realized X (J → Bool)) :
    ∃ t : Tables I X J, t.predict = f.val ∧
      (∀ (state : ℕ → Tables I X J) (n : ℕ), state 0 = s → (state n).predict = f.val →
        rowDistance s t ≤ pathCost state n) ∧
      ∀ (schedule : ℕ → ∀ i, X i),
        (∀ x N, (∀ n ≥ N, (run t s schedule n).predict x ≠ f.val x) →
          ∃ n ≥ N, schedule n = x) →
        ∃ n, (run t s schedule n).predict = f.val ∧ pathCost (run t s schedule) n = rowDistance s t := by
  obtain ⟨t, ht, near⟩ := nearest_exists s f
  refine ⟨t, ht, fun state n h₀ hn => cost_lower_bound s t near state h₀ n (hn.trans ht.symm),
    fun schedule fair => ?_⟩
  rw [← ht] at fair
  obtain ⟨n, hn⟩ := terminal s t schedule fair
  have hc := balance t s schedule n
  have hl := cost_lower_bound s t near (run t s schedule) rfl n hn
  exact ⟨n, hn.trans ht, by omega⟩

end D5.S3.Observer.Separation.BooleanBlockTeacher
