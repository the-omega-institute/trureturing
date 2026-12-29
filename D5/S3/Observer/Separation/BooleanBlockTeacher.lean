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

/-- A hint scheme selects a row toward a nearest destination, for any realizable target and
erroneous query. The student receives the current tables, query and stated label record. -/
def HintFeasible {C : Type*} (record : (J → Bool) → C) (k : ℕ) : Prop :=
  ∃ decode : Tables I X J → (∀ i, X i) → C → Fin k → Move I J,
    ∀ (s : Tables I X J) (f : Realized X (J → Bool)),
      ∃ t, t.predict = f.val ∧ Nearest s t ∧
        ∀ (x : ∀ i, X i), s.predict x ≠ f.val x →
          ∃ h, ChangesToward s t x (decode s x (record (f.val x)) h)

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
  refine ⟨fun s x c z => read s x c (get z), fun s f => ?_⟩
  obtain ⟨t, ht, hmin⟩ := nearest_exists s f
  refine ⟨t, ht, hmin, fun x err => ?_⟩
  obtain ⟨z, hz⟩ := hread s t x (by rw [ht]; exact err)
  have hget : get (Fin.castLE hk (e z)) = z := by simp [get, (e z).isLt]
  refine ⟨Fin.castLE hk (e z), ?_⟩
  simpa only [hget, ht] using hz

private theorem enough_error [Nonempty J] (k : ℕ) (hk : Fintype.card I + Fintype.card J ≤ k) :
    HintFeasible (X := X) (fun _ : J → Bool => ()) k := by
  apply enough _ (fun _ _ _ (m : Move I J) => m) (fun s t x h => find_move s t x h)
  simpa using hk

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
  let f (a : A) : Realized X (J → Bool) :=
    ⟨(flip s x (witness a)).predict, (flip s x (witness a)).hidden,
      (flip s x (witness a)).output, rfl⟩
  have h (a : A) : ∃ z : Fin k, decode s x c z = witness a := by
    obtain ⟨t, ht, hmin, htoward⟩ := hdecode s (f a)
    obtain ⟨z, hp⟩ := htoward x (herr a)
    rw [show record ((f a).val x) = c from hc a] at hp
    exact ⟨z, forced_move s x _ hinj t ht hmin _ hp⟩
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

/-- The allowance for one visited-row flip followed by distance to a realization. -/
def FitsAllowance (s t : Tables I X J) (x : ∀ i, X i) (m : Move I J) (k : ℕ) : Prop :=
  ∃ r : Tables I X J, r.predict = t.predict ∧
    rowDistance (flip s x m) r + 1 ≤ rowDistance s t + k

private theorem distance_flip_away {s t : Tables I X J} {x : ∀ i, X i} {m : Move I J}
    (h : ¬ ChangesToward s t x m) :
    rowDistance (flip s x m) t = rowDistance s t + 1 := by
  classical
  rw [distance_rows, distance_rows, hammingDist, hammingDist]
  let a := address s x m
  have ht : rows s a = rows t a := not_not.mp h
  have ha : a ∉ (Finset.univ.filter fun b => rows s b ≠ rows t b) := by simp [ht]
  have he : (Finset.univ.filter fun b => rows (flip s x m) b ≠ rows t b) =
      insert a (Finset.univ.filter fun b => rows s b ≠ rows t b) := by
    ext b
    by_cases hb : b = a
    · subst b
      simp only [mem_filter, mem_univ, true_and, mem_insert, true_or]
      rw [show a = address s x m from rfl, rows_flip_same, show address s x m = a from rfl, ht]
      cases rows t a <;> decide
    · simp [rows_flip_other s x m b hb, hb]
  rw [he, Finset.card_insert_of_notMem ha]

/-- Below two extra edits a first move must differ from a sufficiently close realization.
At allowance two every visited move satisfies the bound. -/
theorem fits_allowance_iff {s t : Tables I X J} (ht : Nearest s t)
    (x : ∀ i, X i) (m : Move I J) (k : ℕ) :
    FitsAllowance s t x m k ↔ 2 ≤ k ∨
      ∃ r : Tables I X J, r.predict = t.predict ∧ ChangesToward s r x m ∧
        rowDistance s r ≤ rowDistance s t + k := by
  constructor
  · rintro ⟨r, hr, hcost⟩
    by_cases hm : ChangesToward s r x m
    · exact Or.inr ⟨r, hr, hm, (progress hm) ▸ hcost⟩
    · rw [distance_flip_away hm] at hcost
      exact Or.inl (by have := ht r hr; omega)
  · rintro (hk | ⟨r, hr, hm, hb⟩)
    · have hb := local_triangle (flip s x m) s t
      have hs : rowDistance (flip s x m) s = 1 := by
        rw [distance_rows, hammingDist_comm, ← distance_rows, flip_edits]
      exact ⟨t, rfl, by omega⟩
    · exact ⟨r, hr, (progress hm).symm ▸ hb⟩

private theorem no_spare_cost_iff {s t : Tables I X J} (ht : Nearest s t)
    (x : ∀ i, X i) (m : Move I J) :
    FitsAllowance s t x m 0 ↔
      ∃ r : Tables I X J, r.predict = t.predict ∧ Nearest s r ∧ ChangesToward s r x m := by
  rw [fits_allowance_iff ht]
  simp only [show ¬ 2 ≤ (0 : ℕ) by decide, false_or, Nat.add_zero]
  constructor
  · rintro ⟨r, hp, hm, hb⟩
    exact ⟨r, hp, fun r' ht' => hb.trans (ht r' (ht'.trans hp)), hm⟩
  · rintro ⟨r, hp, hn, hm⟩
    exact ⟨r, hp, hm, hn t hp.symm⟩


private theorem fits_mono {s t : Tables I X J} {x : ∀ i, X i} {m : Move I J}
    {a b : ℕ} (h : FitsAllowance s t x m a) (hab : a ≤ b) : FitsAllowance s t x m b := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨r, hr, hp.trans (Nat.add_le_add_left hab _)⟩

private theorem tables_self_dist (s : Tables I X J) : rowDistance s s = 0 := by
  rw [distance_rows, hammingDist_self]

private theorem exists_bit_split (K : Type*) [Fintype K] (hk : 2 ≤ Fintype.card K) :
    ∃ a b : K, a ≠ b := by
  exact (Fintype.one_lt_card_iff_nontrivial.mp hk).exists_pair_ne

/-- A pair of realizable targets agrees off one withheld point, but its nearest first moves
are disjoint. One extra edit is the exact common allowance for this pair. -/
theorem withheld_pair_allowance [Nonempty I] [Nonempty J]
    (hsize : ∀ i, 2 ≤ Fintype.card (X i)) :
    ∃ (s t u : Tables I X J) (q hiddenPoint : ∀ i, X i),
      q ≠ hiddenPoint ∧ t.predict hiddenPoint ≠ u.predict hiddenPoint ∧
      (∀ x, x ≠ hiddenPoint → t.predict x = u.predict x) ∧
      s.predict q ≠ t.predict q ∧ Nearest s t ∧ Nearest s u ∧
      (∀ k, (∃ m, FitsAllowance s t q m k ∧ FitsAllowance s u q m k) ↔ 1 ≤ k) ∧
      (∀ m t' u', t'.predict = t.predict → u'.predict = u.predict →
        Nearest s t' → Nearest s u' →
        ChangesToward s t' q m → ¬ ChangesToward s u' q m) := by
  classical
  choose hiddenPoint alt hneq using fun i => exists_bit_split (X i) (hsize i)
  let i₀ : I := Classical.arbitrary I
  let j₀ : J := Classical.arbitrary J
  let q := update hiddenPoint i₀ (alt i₀)
  let lab (j : J) := decide (j = j₀)
  let shape (i : I) (v : X i) :=
    decide (v = hiddenPoint i ∨ i = i₀ ∧ v = q i)
  let allOn (a : I → Bool) := decide (∀ i, a i = true)
  let s : Tables I X J := ⟨shape, fun a j => decide (j = j₀) && allOn a⟩
  let t := flip s q (.inr j₀)
  let u := flip s q (.inl i₀)
  have hqne : q ≠ hiddenPoint := by
    intro he
    exact hneq i₀ (by simpa [q] using (congrFun he i₀).symm)
  have hq0 : q i₀ ≠ hiddenPoint i₀ := by simp [q, Ne.symm (hneq i₀)]
  have hones : bits s q = fun _ => true := by
    funext i
    change shape i (q i) = true
    by_cases hi : i = i₀
    · simp [shape, hi]
    · simp [shape, q, hi]
  have hout (x : ∀ i, X i) : bits t x = bits s x := by
    funext i
    change rows t (.inl ⟨i, x i⟩) = rows s (.inl ⟨i, x i⟩)
    exact rows_flip_other s q (.inr j₀) _ (by simp [address])
  have hall (a : I → Bool) : allOn a = decide (a = (fun _ => true)) := by
    simp [allOn, funext_iff]
  have ht (x : ∀ i, X i) (j : J) : t.predict x j = false := by
    change rows t (.inr (j, bits t x)) = _
    rw [hout]
    by_cases haddr : (Sum.inr (j, bits s x) : Address X J) = address s q (.inr j₀)
    · rw [haddr, rows_flip_same]
      change (!s.output (bits s q) j₀) = false
      simp [s, allOn, hones]
    · rw [rows_flip_other s q (.inr j₀) _ haddr]
      change (lab j && allOn (bits s x)) = _
      rw [hall]
      by_cases hj : j = j₀
      · have hb : bits s x ≠ (fun _ => true) := by
          intro he
          apply haddr
          simp [address, hj, he, hones]
        simp [hb]
      · simp [lab, hj]
  have hu (x : ∀ i, X i) (j : J) :
      u.predict x j = (lab j && decide (x = hiddenPoint)) := by
    change rows u (.inr (j, bits u x)) = _
    rw [rows_flip_other s q (.inl i₀) _ (by simp [address])]
    change (lab j && allOn (bits u x)) = _
    suffices h : (∀ i, bits u x i = true) ↔ x = hiddenPoint by
      simp [allOn, h]
    have hi₀ : bits u x i₀ = true ↔ x i₀ = hiddenPoint i₀ := by
      change rows u (.inl ⟨i₀, x i₀⟩) = true ↔ _
      by_cases he : x i₀ = q i₀
      · rw [he]
        change rows u (address s q (.inl i₀)) = true ↔ _
        rw [rows_flip_same]
        change !(bits s q i₀) = true ↔ _
        simp [hones, hq0]
      · rw [rows_flip_other s q (.inl i₀) _ (by simpa [address] using he)]
        change shape i₀ (x i₀) = true ↔ _
        simp [shape, he]
    have hi (i : I) (hne : i ≠ i₀) : bits u x i = true ↔ x i = hiddenPoint i := by
      change rows u (.inl ⟨i, x i⟩) = true ↔ _
      rw [rows_flip_other s q (.inl i₀) _ (by simp [address, hne])]
      change shape i (x i) = true ↔ _
      simp [shape, hne]
    rw [funext_iff]
    exact forall_congr' fun i => by
      by_cases h : i = i₀
      · subst i
        exact hi₀
      · exact hi i h
  have htq : s.predict q ≠ t.predict q := by
    intro he
    have hj := congrFun he j₀
    rw [ht] at hj
    change (lab j₀ && allOn (bits s q)) = false at hj
    simp [lab, allOn, hones] at hj
  have htuneq : t.predict hiddenPoint ≠ u.predict hiddenPoint := by
    intro he
    have hj := congrFun he j₀
    rw [ht, hu] at hj
    simp [lab] at hj
  have hoff (x : ∀ i, X i) (hx : x ≠ hiddenPoint) : t.predict x = u.predict x := by
    funext j
    simp [ht, hu, hx]
  have huq : s.predict q ≠ u.predict q := by rwa [← hoff q hqne]
  have near (m : Move I J) (hm : s.predict q ≠ (flip s q m).predict q) :
      Nearest s (flip s q m) := by
    intro r hr
    rw [flip_edits]
    by_contra! hh
    have he : s = r := row_distance_zero (by omega)
    exact hm ((congrArg (fun a : Tables I X J => a.predict q) he).trans (congrFun hr q))
  have nt : Nearest s t := near _ htq
  have nu : Nearest s u := near _ huq
  have hdisj (m : Move I J) (t' u' : Tables I X J)
      (hpt : t'.predict = t.predict) (hpu : u'.predict = u.predict)
      (hnt : Nearest s t') (hnu : Nearest s u')
      (hmt : ChangesToward s t' q m) (hmu : ChangesToward s u' q m) : False := by
    have hdt := hnt t hpt.symm
    have hdu := hnu u hpu.symm
    have h1 : rowDistance s t = 1 := flip_edits s q (.inr j₀)
    have h2 : rowDistance s u = 1 := flip_edits s q (.inl i₀)
    have hmt' := progress hmt
    have hmu' := progress hmu
    have he : flip s q m = t' := row_distance_zero (by omega)
    have he' : flip s q m = u' := row_distance_zero (by omega)
    exact htuneq (by rw [← congrFun hpt hiddenPoint, ← congrFun hpu hiddenPoint, ← he, ← he'])
  refine ⟨s, t, u, q, hiddenPoint, hqne, htuneq, hoff, htq, nt, nu, ?_, hdisj⟩
  · intro k
    constructor
    · rintro ⟨m, hmt, hmu⟩
      by_contra! hn
      have hk : k = 0 := by omega
      subst k
      obtain ⟨r, hr, nr, hrt⟩ := (no_spare_cost_iff nt q m).1 hmt
      obtain ⟨v, hv, nv, hrv⟩ := (no_spare_cost_iff nu q m).1 hmu
      exact hdisj m r v hr hv nr nv hrt hrv
    · intro hk
      refine ⟨.inl i₀, fits_mono ?_ hk, fits_mono ?_ hk⟩
      · let v := flip u hiddenPoint (.inr j₀)
        have hb (x : ∀ i, X i) : bits v x = bits u x := by
          funext i
          change rows v (.inl ⟨i, x i⟩) = rows u (.inl ⟨i, x i⟩)
          exact rows_flip_other u hiddenPoint (.inr j₀) _ (by simp [address])
        have hv : v.predict = t.predict := by
          funext x j
          rw [ht]
          change rows v (.inr (j, bits v x)) = false
          rw [hb]
          by_cases ha : (Sum.inr (j, bits u x) : Address X J) = address u hiddenPoint (.inr j₀)
          · rw [ha, rows_flip_same]
            change (!u.predict hiddenPoint j₀) = false
            rw [hu]
            simp [lab]
          · rw [rows_flip_other u hiddenPoint (.inr j₀) _ ha]
            change u.predict x j = false
            by_cases hx : x = hiddenPoint
            · subst x
              have hj : j ≠ j₀ := by
                intro hj
                apply ha
                simp [address, hj]
              simp [hu, lab, hj]
            · simp [hu, hx]
        exact ⟨v, hv, by
          rw [show rowDistance (flip s q (.inl i₀)) v = 1 from flip_edits _ _ _,
            show rowDistance s t = 1 from flip_edits _ _ _]⟩
      · exact ⟨u, rfl, by
          rw [show rowDistance (flip s q (.inl i₀)) u = 0 from tables_self_dist _,
            show rowDistance s u = 1 from flip_edits _ _ _]
          omega⟩

private abbrev SingleTables (K : Type*) (L : Type*) := Tables Unit (fun _ : Unit => K) L

private def singleAddr (b : Bool) : Unit → Bool := fun _ => b

private def singleAddrEquiv : (Unit → Bool) ≃ Bool where
  toFun v := v ()
  invFun := singleAddr
  left_inv v := funext fun x => by cases x; rfl
  right_inv _ := rfl

private theorem single_output_distance {L : Type*} [Fintype L]
    (s t : (Unit → Bool) → L → Bool) :
    (∑ j, hammingDist (fun a => s a j) (fun a => t a j)) =
      hammingDist (s (singleAddr false)) (t (singleAddr false)) +
        hammingDist (s (singleAddr true)) (t (singleAddr true)) := by
  simp only [hamming_sum]
  rw [Finset.sum_comm]
  rw [Fintype.sum_equiv singleAddrEquiv _ (fun b : Bool =>
    ∑ j, if s (singleAddr b) j = t (singleAddr b) j then 0 else 1)
    (fun a => (congrArg (fun u : Unit → Bool => ∑ j, if s u j = t u j then (0 : ℕ) else 1) (singleAddrEquiv.left_inv a)).symm)]
  rw [Fintype.sum_bool, add_comm]

private theorem single_predict {K L : Type*} (s : SingleTables K L) (x : Unit → K) :
    s.predict x = s.output (singleAddr (s.hidden () (x ()))) := by
  change s.output (bits s x) = _
  exact congrArg s.output (singleAddrEquiv.left_inv _).symm

private noncomputable def targetTables {K L : Type*} (p : K) (off hit : L → Bool)
    (orientation : Bool) : SingleTables K L := by
  classical
  exact ⟨fun _ x => if x = p then orientation else !orientation,
    fun a => if a () = orientation then hit else off⟩

private theorem target_predict {K L : Type*} [DecidableEq K] {p : K} {off hit : L → Bool}
    (orientation : Bool) (x : Unit → K) : (targetTables p off hit orientation).predict x =
      if x () = p then hit else off := by
  classical
  rw [single_predict]
  by_cases hx : x () = p <;> cases orientation <;> simp [targetTables, singleAddr, hx]

private theorem single_orientations {K L : Type*} {p q : K} (hpq : q ≠ p)
    {off hit : L → Bool} (hne : hit ≠ off) (s : SingleTables K L)
    (hs : s.predict = (targetTables p off hit true).predict) :
    s = targetTables p off hit (s.hidden () p) := by
  classical
  have hl (x : K) : s.output (singleAddr (s.hidden () x)) = if x = p then hit else off := by
    have h := congrFun hs (fun _ => x)
    rw [target_predict, single_predict] at h
    exact h
  have hnot {x : K} (hx : x ≠ p) : s.hidden () x ≠ s.hidden () p := by
    intro he
    have h := hl x
    rw [ite_eq_right hx, he] at h
    exact hne ((by simpa using (hl p).symm : hit = s.output (singleAddr (s.hidden () p))).trans h)
  have ht {x : K} (hx : x ≠ p) : s.hidden () x = !(s.hidden () p) :=
    Bool.eq_not_of_ne (hnot hx)
  have hh : s.hidden = (targetTables p off hit (s.hidden () p)).hidden := by
    funext i x
    cases i
    by_cases hx : x = p
    · simp [targetTables, hx]
    · simpa [targetTables, hx] using ht hx
  have ho : s.output = (targetTables p off hit (s.hidden () p)).output := by
    funext a j
    have ha := singleAddrEquiv.left_inv a
    change singleAddr (a ()) = a at ha
    by_cases hb : a () = s.hidden () p
    · simpa [targetTables, hb] using congrFun (congrArg s.output ha.symm |>.trans
        (congrArg (fun b => s.output (singleAddr b)) hb |>.trans (by simpa using hl p))) j
    · have hc : a () = s.hidden () q :=
        (Bool.eq_not_of_ne hb).trans (ht hpq).symm
      have he := (congrArg (fun b => s.output (singleAddr b)) hc).trans
        (by simpa [hpq] using hl q)
      simpa [targetTables, hb] using congrFun ((congrArg s.output ha.symm).trans he) j
  cases s
  exact congrArg₂ Tables.mk hh ho


private noncomputable def oneColor {L : Type*} (j₁ : L) : L → Bool := by
  classical
  exact fun j => decide (j = j₁)

private noncomputable def twoColor {L : Type*} (j₁ j₂ : L) : L → Bool := by
  classical
  exact fun j => decide (j = j₁) || decide (j = j₂)

private def zeroColor {L : Type*} : L → Bool := fun _ => false

private noncomputable def singleStart {K L : Type*} (S : Finset K) (p : K) (j₁ j₂ : L) :
    SingleTables K L := by
  classical
  exact ⟨fun _ x => decide (x = p) != decide (x ∈ S),
    fun a => if a () then zeroColor else twoColor j₁ j₂⟩

private theorem hidden_distance_table {K L : Type*} [Fintype K] (S : Finset K) (p : K)
    (j₁ j₂ : L) (off hit : L → Bool) (o : Bool) :
    hammingDist ((singleStart S p j₁ j₂).hidden ()) ((targetTables p off hit o).hidden ()) =
      if o then S.card else Fintype.card K - S.card := by
  classical
  cases o
  · have he : (Finset.univ.filter fun x =>
        (singleStart S p j₁ j₂).hidden () x ≠ (targetTables p off hit false).hidden () x) = Sᶜ := by
      ext x
      by_cases hx : x = p <;> by_cases hs : x ∈ S <;> simp [singleStart, targetTables, hx, hs]
    simp [hammingDist, he, Finset.card_compl]
  · have he : (Finset.univ.filter fun x =>
        (singleStart S p j₁ j₂).hidden () x ≠ (targetTables p off hit true).hidden () x) = S := by
      ext x
      by_cases hx : x = p <;> by_cases hs : x ∈ S <;> simp [singleStart, targetTables, hx, hs]
    simp [hammingDist, he]

private theorem single_distance {K L : Type*} [Fintype K] [Fintype L] (S : Finset K) (p : K)
    (j₁ j₂ : L) (off hit : L → Bool) (o : Bool) :
    rowDistance (singleStart S p j₁ j₂) (targetTables p off hit o) =
      (if o then S.card else Fintype.card K - S.card) +
      (hammingDist (twoColor j₁ j₂) (if o then off else hit) +
        hammingDist zeroColor (if o then hit else off)) := by
  classical
  unfold rowDistance
  rw [Fintype.sum_unique, hidden_distance_table, single_output_distance]
  cases o <;> simp [singleStart, targetTables, singleAddr]

private theorem colors_distance {L : Type*} [Fintype L] {j₁ j₂ : L} (hne : j₁ ≠ j₂) :
    hammingDist (twoColor j₁ j₂) (oneColor j₁) = 1 ∧
    hammingDist zeroColor (oneColor j₁) = 1 ∧
    hammingDist (twoColor j₁ j₂) zeroColor = 2 := by
  classical
  unfold hammingDist
  have h₁ : Finset.univ.filter (fun j => twoColor j₁ j₂ j ≠ oneColor j₁ j) = {j₂} := by
    ext j
    by_cases he : j = j₁
    · subst j
      simp [twoColor, oneColor, hne]
    · simp [twoColor, oneColor, he]
  have h₂ : Finset.univ.filter (fun j => zeroColor j ≠ oneColor j₁ j) = {j₁} := by
    ext j
    simp [zeroColor, oneColor]
  have h₃ : Finset.univ.filter (fun j => twoColor j₁ j₂ j ≠ zeroColor j) = {j₁, j₂} := by
    ext j
    by_cases h : j = j₁ <;> simp [zeroColor, twoColor, h]
  rw [h₁, h₂, h₃, Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  simp

private theorem single_near_cases {K L : Type*} [Fintype K] [Fintype L]
    (S : Finset K) (hS : Fintype.card K = 2 * S.card)
    (p : K) {j₁ j₂ : L} (hne : j₁ ≠ j₂) :
    let s := singleStart S p j₁ j₂
    let off := oneColor j₁
    let both := twoColor j₁ j₂
    rowDistance s (targetTables p off zeroColor true) = S.card + 1 ∧
    rowDistance s (targetTables p off both false) = S.card + 1 ∧
    rowDistance s (targetTables p off zeroColor false) = S.card + 3 ∧
    rowDistance s (targetTables p off both true) = S.card + 3 := by
  dsimp only
  obtain ⟨h₁, h₂, h₃⟩ := colors_distance hne
  have h₄ := (hammingDist_comm zeroColor (twoColor j₁ j₂)).trans h₃
  rw [single_distance, single_distance, single_distance, single_distance]
  simp [h₁, h₂, h₃, h₄]
  omega


/-- Two extra edits are necessary in the worst case, even with just two completions.
The hidden carrier can have any even size of at least four. -/
theorem withheld_pair_sharp_two {K L : Type*} [Fintype K] [Fintype L]
    (heven : Even (Fintype.card K)) (hsize : 4 ≤ Fintype.card K) (hout : 2 ≤ Fintype.card L) :
    ∃ (s t u : Tables Unit (fun _ : Unit => K) L) (q hole : Unit → K),
      q ≠ hole ∧ t.predict hole ≠ u.predict hole ∧
      (∀ x, x ≠ hole → t.predict x = u.predict x) ∧
      s.predict q ≠ t.predict q ∧ Nearest s t ∧ Nearest s u ∧
      ∀ k, (∃ m, FitsAllowance s t q m k ∧ FitsAllowance s u q m k) ↔ 2 ≤ k := by
  classical
  have hK : Nonempty K := Fintype.card_pos_iff.mp (by omega)
  let hole : K := Classical.arbitrary K
  obtain ⟨h, hh⟩ := heven
  have hh' : h + 1 ≤ (Finset.univ.erase hole).card := by
    rw [Finset.card_erase_of_mem (mem_univ hole), Finset.card_univ]
    omega
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hh'
  have hnon : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨query, hquery⟩ := hnon
  have hne : query ≠ hole := (Finset.mem_erase.mp (hA hquery)).1
  let S := A.erase query
  have hS : S.card = h := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hquery, hAc]
    omega
  have hSc : Fintype.card K = 2 * S.card := by omega
  have hqS : query ∉ S := Finset.notMem_erase _ _
  obtain ⟨j₁, j₂, hj⟩ := exists_bit_split L hout
  let off := oneColor j₁
  let both := twoColor j₁ j₂
  let s := singleStart S hole j₁ j₂
  let t := targetTables hole off zeroColor true
  let u := targetTables hole off both false
  let q : Unit → K := fun _ => query
  let p : Unit → K := fun _ => hole
  have hzero : (zeroColor : L → Bool) ≠ off := by
    intro h'
    have hbit := congrFun h' j₁
    simp [zeroColor, off, oneColor] at hbit
  have hboth : both ≠ off := by
    intro h'
    have hbit := congrFun h' j₂
    simp [both, off, oneColor, twoColor, Ne.symm hj] at hbit
  have hneq : (zeroColor : L → Bool) ≠ both := by
    intro h'
    have hbit := congrFun h' j₁
    simp [zeroColor, both, twoColor] at hbit
  have hqp : q ≠ p := fun he => hne (congrFun he ())
  have htp : t.predict p = zeroColor := by simp [t, p, target_predict]
  have hup : u.predict p = both := by simp [u, p, target_predict]
  have htq : t.predict q = off := by simp [t, q, target_predict, hne]
  have hbq : bits s q = singleAddr false := by
    funext i
    cases i
    simp [bits, s, singleStart, q, hne, hqS, singleAddr]
  have hs : s.predict q = both := by
    change s.output (bits s q) = _
    rw [hbq]
    simp [s, both, singleStart, singleAddr]
  obtain ⟨ht, hu, htfar, hufar⟩ := single_near_cases S hSc hole hj
  change rowDistance s t = S.card + 1 at ht
  change rowDistance s u = S.card + 1 at hu
  change rowDistance s (targetTables hole off zeroColor false) = S.card + 3 at htfar
  change rowDistance s (targetTables hole off both true) = S.card + 3 at hufar
  have orientU (r : SingleTables K L) (hr : r.predict = u.predict) :
      r = u ∨ r = targetTables hole off both true := by
    have hu' : u.predict = (targetTables hole off both true).predict := by
      funext x
      simp [u, target_predict]
    have he := single_orientations hne hboth r (hr.trans hu')
    rw [he]
    cases r.hidden () hole <;> simp [u]
  have orientT (r : SingleTables K L) (hr : r.predict = t.predict) :
      r = t ∨ r = targetTables hole off zeroColor false := by
    have he := single_orientations hne hzero r hr
    rw [he]
    cases r.hidden () hole <;> simp [t]
  have nt : Nearest s t := by
    intro r hr
    rcases orientT r hr with rfl | rfl
    · exact le_rfl
    · omega
  have nu : Nearest s u := by
    intro r hr
    rcases orientU r hr with rfl | rfl
    · exact le_rfl
    · omega
  refine ⟨s, t, u, q, p, hqp, by rwa [htp, hup], ?_, by rwa [hs, htq], nt, nu, ?_⟩
  · intro x hx
    have hn : x () ≠ hole := fun he => hx (funext fun i => by cases i; exact he)
    simp [t, u, target_predict, hn]
  · intro k
    constructor
    · rintro ⟨m, hmt, hmu⟩
      by_contra! hsmall
      obtain ⟨r, hr, hn, hd⟩ :=
        ((fits_allowance_iff nt q m k).1 hmt).resolve_left (by omega)
      obtain ⟨r', hr', hn', hd'⟩ :=
        ((fits_allowance_iff nu q m k).1 hmu).resolve_left (by omega)
      have hrt : r = t := (orientT r hr).resolve_right (fun he => by rw [he] at hd; omega)
      have hru : r' = u := (orientU r' hr').resolve_right (fun he => by rw [he] at hd'; omega)
      rw [hrt] at hn
      rw [hru] at hn'
      cases m with
      | inl i =>
        cases i
        change s.hidden () query ≠ t.hidden () query at hn
        simp [s, t, singleStart, targetTables, hne, hqS] at hn
      | inr j =>
        change s.output (bits s q) j ≠ u.output (bits s q) j at hn'
        rw [hbq] at hn'
        simp [s, u, singleStart, targetTables, singleAddr, both] at hn'
    · intro hk
      exact ⟨.inl (), (fits_allowance_iff nt q _ k).2 (Or.inl hk),
        (fits_allowance_iff nu q _ k).2 (Or.inl hk)⟩

end D5.S3.Observer.Separation.BooleanBlockTeacher
