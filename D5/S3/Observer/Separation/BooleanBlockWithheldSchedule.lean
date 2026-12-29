/- GID: D5/S3/Observer/Separation/BooleanBlockWithheldSchedule
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanBlockWithheldSchedule
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact shared query lengths for a withheld Boolean block label. -/

import D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion

/-! Common query schedules for all completions of one omitted Boolean block label. -/

namespace D5.S3.Observer.Separation.BooleanBlockWithheldSchedule

open Function Finset Completion
open BooleanBlockRowRadius (Tables rowDistance)
open BooleanBlockTeacher (Move Address ChangesToward Nearest flip progress rows_flip_same rows_flip_other)
open FixedBlockSliceCapacity (fill fill_at_hole)
open scoped BigOperators

variable {I J : Type*} {X : I → Type*}

/-- A teacher may choose any permitted visited row that differs from the fixed destination. -/
inductive Path (P : Tables I X J → Query X → Move I J → Prop) (t : Tables I X J) :
    List (Query X) → Tables I X J → Tables I X J → Prop
  | nil (s) : Path P t [] s s
  | idle {x xs s r} : s.predict x = t.predict x → Path P t xs s r → Path P t (x :: xs) s r
  | edit {x xs s r} (m) : s.predict x ≠ t.predict x → P s x m → ChangesToward s t x m →
      Path P t xs (flip s x m) r → Path P t (x :: xs) s r

private abbrev Free {I J : Type*} {X : I → Type*} :=
  (fun _ _ _ => True : Tables I X J → Query X → Move I J → Prop)

/-- Output moves may be limited to the positions that currently disagree with the shown label. -/
def correctsBit (label : J → Bool) (s : Tables I X J) (x : Query X) : Move I J → Prop
  | .inl _ => True
  | .inr j => s.predict x j ≠ label j

/-- The three kinds of terminal agreement. -/
inductive Endpoint
  | withheld
  | displayed
  | full

/-- The same list admits a path for each completion to the required endpoint. -/
def Achieves [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    (s : Tables I X J) (u : Query X) (label : J → Bool)
    (endpoint : Endpoint) (xs : List (Query X)) : Prop :=
  ∀ v : J → Bool, ∃ t r : Tables I X J, t.predict = fill (fun _ => label) u v ∧
    Nearest s t ∧ Path Free t xs s r ∧ r.predict u = v ∧
    match endpoint with
    | .withheld => True
    | .displayed => ∀ x ∈ xs, r.predict x = label
    | .full => r.predict = t.predict

/-- A common list of queries is chosen before the value of the missing label. -/
def Feasible [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    (s : Tables I X J) (u q : Query X) (label : J → Bool) (endpoint : Endpoint) (k : ℕ) : Prop :=
  ∃ xs : List (Query X), xs.head? = some q ∧ u ∉ xs ∧ xs.length ≤ k ∧
    Achieves s u label endpoint xs

private theorem predict_eq (s : Tables I X J) (x : Query X) : s.predict x = s.output (code s x) := rfl

private theorem unit_ne_zero (j₀ : J) : unitOutput j₀ ≠ zeroOutput J := by
  intro h
  simpa [unitOutput] using congrFun h j₀

private theorem hidden_change (s t : Tables I X J) (x : Query X) (i : I) :
    ChangesToward s t x (.inl i) ↔ s.hidden i (x i) ≠ t.hidden i (x i) := Iff.rfl

private theorem output_change (s t : Tables I X J) (x : Query X) (j : J) :
    ChangesToward s t x (.inr j) ↔ s.output (code s x) j ≠ t.output (code s x) j := Iff.rfl

private theorem flip_hidden [DecidableEq I] [∀ i, DecidableEq (X i)]
    (s : Tables I X J) (x : Query X) (i : I) :
    flip s x (.inl i) =
      ⟨Function.update s.hidden i (Function.update (s.hidden i) (x i) (!(s.hidden i (x i)))),
        s.output⟩ := by
  classical
  change Tables.mk (flip s x (.inl i)).hidden (flip s x (.inl i)).output = _
  rw [Tables.mk.injEq]
  constructor
  · funext j a
    by_cases hij : j = i
    · subst j
      rw [Function.update_self]
      by_cases ha : a = x i
      · subst a
        rw [Function.update_self]
        exact rows_flip_same s x (.inl i)
      · rw [Function.update_of_ne ha]
        refine rows_flip_other s x (.inl i) (.inl ⟨i, a⟩) ?_
        change (Sum.inl ⟨i, a⟩ : Address X J) ≠ .inl ⟨i, x i⟩
        simpa using ha
    · rw [Function.update_of_ne hij]
      refine rows_flip_other s x (.inl i) (.inl ⟨j, a⟩) ?_
      change (Sum.inl ⟨j, a⟩ : Address X J) ≠ .inl ⟨i, x i⟩
      exact fun h => hij (congrArg Sigma.fst (Sum.inl.inj h))
  · funext a j
    refine rows_flip_other s x (.inl i) (.inr ⟨j, a⟩) ?_
    change (Sum.inr (j, a) : Address X J) ≠ .inl ⟨i, x i⟩
    simp

private theorem flip_output [DecidableEq I] [DecidableEq J] [DecidableEq (I → Bool)]
    (s : Tables I X J) (x : Query X) (j : J) :
    flip s x (.inr j) =
      ⟨s.hidden, Function.update s.output (code s x)
        (Function.update (s.output (code s x)) j (!(s.output (code s x) j)))⟩ := by
  classical
  change Tables.mk (flip s x (.inr j)).hidden (flip s x (.inr j)).output = _
  rw [Tables.mk.injEq]
  constructor
  · funext i a
    refine rows_flip_other s x (.inr j) (.inl ⟨i, a⟩) ?_
    change (Sum.inl ⟨i, a⟩ : Address X J) ≠ .inr (j, code s x)
    simp
  · funext a k
    by_cases ha : a = code s x
    · subst a
      rw [Function.update_self]
      by_cases hk : k = j
      · subst k
        rw [Function.update_self]
        exact rows_flip_same s x (.inr j)
      · rw [Function.update_of_ne hk]
        refine rows_flip_other s x (.inr j) (.inr ⟨k, code s x⟩) ?_
        change (Sum.inr (k, code s x) : Address X J) ≠ .inr (j, code s x)
        simpa using hk
    · rw [Function.update_of_ne ha]
      refine rows_flip_other s x (.inr j) (.inr ⟨k, a⟩) ?_
      change (Sum.inr (k, a) : Address X J) ≠ .inr (j, code s x)
      exact fun h => ha (congrArg Prod.snd (Sum.inr.inj h))

private theorem Path.append {P : Tables I X J → Query X → Move I J → Prop} {t s r w}
    {xs ys : List (Query X)} (p : Path P t xs s r) (z : Path P t ys r w) :
    Path P t (xs ++ ys) s w := by
  induction p with
  | nil => exact z
  | idle h _ ih => exact .idle h (ih z)
  | edit m h hp hm _ ih => exact .edit m h hp hm (ih z)

private theorem idle_replicate {P : Tables I X J → Query X → Move I J → Prop} {s t}
    (n : ℕ) (q : Query X) (ok : s.predict q = t.predict q) :
    Path P t (List.replicate n q) s s := by
  induction n with
  | zero => exact .nil s
  | succ n ih => exact .idle ok ih

private theorem path_length [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    {P : Tables I X J → Query X → Move I J → Prop} {t s r} {xs}
    (p : Path P t xs s r) : rowDistance s t ≤ rowDistance r t + xs.length := by
  induction p with
  | nil => simp
  | idle _ _ ih => simp only [List.length_cons]; omega
  | edit _ _ _ h _ ih =>
    have eq := progress h
    simp only [List.length_cons]
    omega

/-- A bit-correcting output rule preserves the common two-label outer range. -/
theorem restricted_labels (v : J → Bool) {t s r : Tables I X J} {xs : List (Query X)}
    (p : Path (correctsBit v) t xs s r)
    (h : ∀ a, s.output a = zeroOutput J ∨ s.output a = v) (x : Query X)
    (hv : ∃ j₀, v = unitOutput j₀) :
    r.predict x = zeroOutput J ∨ r.predict x = v := by
  obtain ⟨j₀, rfl⟩ := hv
  classical
  suffices aux : ∀ a, r.output a = zeroOutput J ∨ r.output a = unitOutput j₀ by
    exact aux (code r x)
  induction p with
  | nil => exact h
  | idle _ _ ih => exact ih h
  | @edit x xs s r m _ hp _ _ ih =>
    apply ih
    intro a
    cases m with
    | inl i => rw [flip_hidden]; exact h a
    | inr j =>
      change s.output (code s x) j ≠ unitOutput j₀ j at hp
      rw [flip_output]
      dsimp only
      by_cases ha : a = code s x
      · subst a
        rcases h (code s x) with hz | hu
        · have hj : j = j₀ := by
            by_contra hn
            exact hp (by simp [hz, unitOutput, hn])
          rw [Function.update_self, hz, hj]
          right
          funext k
          by_cases hk : k = j₀
          · subst k
            simp [unitOutput]
          · simp [unitOutput, hk]
        · exact False.elim (hp (congrFun hu j))
      · exact (by simpa only [Function.update_of_ne ha] using h a)

variable [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]

namespace Completion.Model

noncomputable section

local instance {A : Type*} : DecidableEq A := Classical.decEq A

variable (d : Model I X J)

omit [Fintype I] [Fintype J] in
private theorem code_set (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool)
    (x : Query X) (i : I) (ho : ∀ j ≠ i, x j = d.u j)
    (hi : x i ≠ d.u i) :
    code (d.table S out) x = if (⟨i, x i⟩ : HiddenRow X) ∈ S then top
      else Function.update top i false := by
  funext j
  by_cases he : j = i
  · subst j
    by_cases hs : (⟨i, x i⟩ : HiddenRow X) ∈ S <;>
      simp [code, BooleanBlockTeacher.bits, table, top, hi, hs]
  · by_cases hs : (⟨i, x i⟩ : HiddenRow X) ∈ S <;>
      simp [code, BooleanBlockTeacher.bits, table, top, ho j he, Function.update_of_ne he, hs]

omit [Fintype I] [Fintype J] in
private theorem code_at_row (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool)
    (r : HiddenRow X) (hr : r.2 ≠ d.u r.1) :
    code (d.table S out) (d.queryAt r) =
      if r ∈ S then top else Function.update top r.1 false := by
  rcases r with ⟨i, a⟩
  rw [d.code_set S out (d.queryAt ⟨i, a⟩) i]
  · simp [queryAt]
  · intro j hj
    simp [queryAt, Function.update_of_ne hj]
  · simpa [queryAt] using hr

omit [Fintype I] [Fintype J] in
private theorem table_hidden_edit (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool)
    (r : HiddenRow X) (hr : r.2 ≠ d.u r.1) (hm : r ∈ S) :
    flip (d.table S out) (d.queryAt r) (.inl r.1) = d.table (S.erase r) out := by
  rw [flip_hidden]
  change Tables.mk _ _ = Tables.mk _ _
  rw [Tables.mk.injEq]
  refine ⟨?_, rfl⟩
  funext i a
  obtain ⟨j, b⟩ := r
  by_cases hj : i = j
  · subst i
    simp only [Function.update_self, queryAt]
    by_cases ha : a = b
    · subst a
      simp [table, hr, hm]
    · simp [table, ha]
  · rw [Function.update_of_ne hj]
    have he : (⟨i,a⟩ : HiddenRow X) ≠ ⟨j,b⟩ := fun h => hj (congrArg Sigma.fst h)
    simp [table, Finset.mem_erase, he]

omit [Fintype J] in
private theorem table_output_edit (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool)
    (x : Query X) (j : J) :
    flip (d.table S out) x (.inr j) =
      d.table S (Function.update out (code (d.table S out) x)
        (Function.update (out (code (d.table S out) x)) j (!(out (code (d.table S out) x) j)))) :=
  flip_output _ _ _

private def paint (w : J → Bool) : (I → Bool) → J → Bool :=
  Function.update d.initialOutput top w

private theorem paint_zero : d.paint (zeroOutput J) = d.initialOutput := by
  rw [← d.equations.initial_top]
  exact Function.update_eq_self _ _

private theorem paint_top (w : J → Bool) : d.paint w top = w := Function.update_self _ _ _

private theorem paint_target (h : Fintype.card J ≠ 1) (v : J → Bool) :
    d.paint v = d.targetOutput v := by
  funext a
  by_cases ha : a = top
  · subst a; simp [paint, targetOutput]
  · simp [paint, targetOutput, initialOutput, ha, h]

private theorem paint_first (w : J → Bool) :
    (d.table d.repairs (d.paint w)).predict d.first = w := by
  rw [predict_eq, show code (d.table d.repairs (d.paint w)) d.first = top from d.equations.code_initial_first]
  exact d.paint_top _

private theorem paint_u (S : Finset (HiddenRow X)) (w : J → Bool) :
    (d.table S (d.paint w)).predict d.u = w := by
  rw [predict_eq, d.equations.code_u]
  exact d.paint_top _

private theorem paint_edit {t : Tables I X J}
    (hshow : t.predict d.first = d.label) (w : J → Bool) (j : J)
    (hwrong : w ≠ d.label) (hj : w j ≠ t.output top j) :
    Path Free t [d.first] (d.table d.repairs (d.paint w))
      (d.table d.repairs (d.paint (Function.update w j (t.output top j)))) := by
  have haddr : code (d.table d.repairs (d.paint w)) d.first = top := d.equations.code_initial_first
  have hflip : flip (d.table d.repairs (d.paint w)) d.first (.inr j) =
      d.table d.repairs (d.paint (Function.update w j (t.output top j))) := by
    rw [d.table_output_edit, haddr, d.paint_top, Bool.eq_not_of_ne hj]
    simp [paint, Function.update_idem]
  refine .edit (.inr j) (by simpa [d.paint_first, hshow] using hwrong) trivial ?_ ?_
  · rwa [output_change, haddr, show (d.table d.repairs (d.paint w)).output top = w from d.paint_top w]
  · rw [hflip]
    exact .nil _

private noncomputable def mask (B : Finset J) : J → Bool := fun j => decide (j ∈ B)

private theorem paint_many {t : Tables I X J}
    (hshow : t.predict d.first = d.label) (B : Finset J)
    (hn : d.unitBit ∉ B) (hB : ∀ j ∈ B, t.output top j = true) :
    Path Free t (List.replicate B.card d.first) d.start (d.table d.repairs (d.paint (mask B))) := by
  induction B using Finset.induction_on with
  | empty =>
    have he : mask (∅ : Finset J) = zeroOutput J := by funext j; simp [mask]
    rw [he, d.paint_zero]
    exact .nil _
  | @insert j B hj ih =>
    have p := ih (fun h => hn (Finset.mem_insert_of_mem h))
      (fun k hk => hB k (Finset.mem_insert_of_mem hk))
    have hwrong : mask B ≠ d.label := by
      intro h
      have hB' : d.unitBit ∉ B := fun h => hn (Finset.mem_insert_of_mem h)
      simpa [mask, hB', unitOutput] using congrFun h d.unitBit
    have hj0 : mask B j ≠ t.output top j := by simp [mask, hj, hB j (Finset.mem_insert_self _ _)]
    have one := d.paint_edit hshow (mask B) j hwrong hj0
    have he : Function.update (mask B) j (t.output top j) = mask (insert j B) := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [mask, hB j (Finset.mem_insert_self _ _)]
      · simp [mask, hk]
    rw [he] at one
    simpa only [Finset.card_insert_of_notMem hj, List.replicate_add, List.replicate_one] using
      p.append one

private theorem paint_path {t : Tables I X J} (hshow : t.predict d.first = d.label) :
    Path Free t (List.replicate (hammingDist (zeroOutput J) (t.output top)) d.first)
      d.start (d.table d.repairs (d.paint (t.output top))) := by
  let B := Finset.univ.filter fun j => t.output top j = true
  have weight : hammingDist (zeroOutput J) (t.output top) = B.card := by
    unfold hammingDist
    congr 1
    ext j
    cases h : t.output top j <;> simp [B, h]
  have hmask : mask B = t.output top := by
    funext j
    cases h : t.output top j <;> simp [mask, B, h]
  rw [weight, ← hmask]
  by_cases hn : d.unitBit ∈ B
  · have p := d.paint_many hshow (B.erase d.unitBit) (by simp)
      (fun j h => (mem_filter.mp (mem_of_mem_erase h)).2)
    have hwrong : mask (B.erase d.unitBit) ≠ d.label := by
      intro h
      simpa [mask, unitOutput] using congrFun h d.unitBit
    have hm : t.output top d.unitBit = true := (mem_filter.mp hn).2
    have hj : mask (B.erase d.unitBit) d.unitBit ≠ t.output top d.unitBit := by
      simp [mask, hm]
    have one := d.paint_edit hshow (mask (B.erase d.unitBit)) d.unitBit hwrong hj
    have he : Function.update (mask (B.erase d.unitBit)) d.unitBit (t.output top d.unitBit) =
        mask B := by
      funext k
      by_cases hk : k = d.unitBit
      · subst k
        simp [mask, hn, hm]
      · simp [mask, hk]
    rw [he] at one
    have hlen := Finset.card_erase_add_one hn
    simpa only [← hlen, List.replicate_add, List.replicate_one] using p.append one
  · exact d.paint_many hshow B hn (fun j h => (mem_filter.mp h).2)

private theorem erase_edit (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool)
    (v : J → Bool) (r : HiddenRow X) (hr : r.2 ≠ d.u r.1) (hm : r ∈ S)
    (hwrong : out top ≠ d.label) :
    Path Free (d.target v) [d.queryAt r] (d.table S out) (d.table (S.erase r) out) := by
  have hcode := d.code_at_row S out r hr
  rw [ite_eq_left hm] at hcode
  refine .edit (.inl r.1) ?_ trivial ?_ ?_
  · rwa [d.equations.target_off v (d.equations.queryAt_ne hr), predict_eq, hcode]
  · rw [hidden_change]
    simp [queryAt, table, hr, hm]
  · rw [d.table_hidden_edit S out r hr hm]
    exact .nil _

private theorem repair_path (v : J → Bool) (hv : v ≠ d.label) (l : List (HiddenRow X))
    (hl : ∀ r ∈ l, r.2 ≠ d.u r.1) (S : Finset (HiddenRow X)) :
    Path Free (d.target v) (l.map d.queryAt) (d.table S (d.targetOutput v))
      (d.table (S \ l.toFinset) (d.targetOutput v)) := by
  induction l generalizing S with
  | nil => simpa using Path.nil (t := d.target v) (P := Free) (d.table S (d.targetOutput v))
  | cons r l ih =>
    have hr := hl r (List.mem_cons_self ..)
    have hl' (z : HiddenRow X) (hz : z ∈ l) := hl z (List.mem_cons_of_mem r hz)
    have he : S \ (r :: l).toFinset = S.erase r \ l.toFinset := by ext z; simp; tauto
    rw [he]
    by_cases hm : r ∈ S
    · exact (d.erase_edit S (d.targetOutput v) v r hr hm
        (by simpa [targetOutput] using hv)).append (ih hl' (S.erase r))
    · rw [Finset.erase_eq_of_notMem hm]
      refine .idle ?_ (ih hl' S)
      rw [d.equations.target_off v (d.equations.queryAt_ne hr), predict_eq, d.code_at_row S _ r hr, ite_eq_right hm]
      have hn : Function.update top r.1 false ≠ top := by
        intro h
        simpa [top] using congrFun h r.1
      simp [table, targetOutput, hn]

omit [Fintype I] [Fintype J] in
private theorem first_table (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool) :
    code (d.table S out) d.first = if d.firstRow ∈ S then top else d.other := by
  exact d.code_at_row S out d.firstRow d.inside_ne

private theorem next_table (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool)
    (hs : S ⊆ d.repairs) : code (d.table S out) d.next = d.other := by
  have hn : d.outside ≠ d.u d.axis := fun h => d.outside_not_mem (h ▸ d.u_mem d.axis)
  have hm : (⟨d.axis, d.outside⟩ : HiddenRow X) ∉ S := fun h =>
    d.outside_not_mem ((d.equations.mem_repairs _).mp (hs h)).2
  exact (d.code_at_row S out ⟨d.axis, d.outside⟩ hn).trans (ite_eq_right hm)

private theorem first_target_repaired (S : Finset (HiddenRow X)) (v : J → Bool) :
    (d.table (S.erase d.firstRow) (d.targetOutput v)).predict d.first = d.label := by
  rw [predict_eq, d.first_table, ite_eq_right (Finset.notMem_erase _ _)]
  simp [table, targetOutput, d.equations.other_ne]

private theorem target_at_first (v : J → Bool) : (d.target v).predict d.first = d.label :=
  d.equations.target_off v d.equations.first_ne

private theorem target_at_hole (v : J → Bool) : (d.target v).predict d.u = v := by
  rw [d.equations.target_predict, fill_at_hole]

private theorem const_at (x : Query X) : d.constantTarget.predict x = d.label := rfl

omit [Fintype I] [Fintype J] in
private theorem displayed_first {r : Tables I X J} (h : r.predict d.first = d.label) (n : ℕ) :
    ∀ x ∈ List.replicate n d.first, r.predict x = d.label := by
  intro x hx
  exact (List.eq_of_mem_replicate hx) ▸ h

private theorem weight_le (v : J → Bool) : hammingDist (zeroOutput J) v ≤ Fintype.card J :=
  hammingDist_le_card_fintype

private theorem weight_all : hammingDist (zeroOutput J) (fun _ => true) = Fintype.card J := by
  unfold hammingDist
  simp

omit [Fintype J] [∀ i, Fintype (X i)] in
private theorem code_preserved {P : Tables I X J → Query X → Move I J → Prop}
    {t s r : Tables I X J} {xs} (p : Path P t xs s r) (x : Query X)
    (h : code s x = code t x) : code r x = code t x := by
  induction p with
  | nil => exact h
  | idle _ _ ih => exact ih h
  | @edit q xs s r m _ _ hm _ ih =>
    apply ih
    cases m with
    | inr j => rw [flip_output]; exact h
    | inl i =>
      have hn : x i ≠ q i := by
        intro he
        apply (hidden_change s t q i).mp hm
        exact he ▸ congrFun h i
      rw [flip_hidden]
      funext j
      by_cases he : j = i
      · subst j
        simpa [code, BooleanBlockTeacher.bits, hn] using congrFun h i
      · simpa [code, BooleanBlockTeacher.bits, update_of_ne he] using congrFun h j

private theorem updated_weight_le (w : J → Bool) (j : J) (v : Bool) :
    hammingDist w (Function.update w j v) ≤ 1 := by
  unfold hammingDist
  have hm : (Finset.univ.filter fun k => w k ≠ Function.update w j v k) ⊆ {j} := by
    intro k hk
    by_contra he
    have hn : k ≠ j := by simpa using he
    exact (Finset.mem_filter.mp hk).2 (Function.update_of_ne hn _ _).symm
  exact (Finset.card_le_card hm).trans_eq (Finset.card_singleton _)

private theorem path_output_bound {P : Tables I X J → Query X → Move I J → Prop}
    {t s r : Tables I X J} {xs} (p : Path P t xs s r) (a : I → Bool) :
    hammingDist (s.output a) (r.output a) ≤ xs.length ∧
      (hammingDist (s.output a) (r.output a) = xs.length → r.hidden = s.hidden) := by
  induction p with
  | nil => simp
  | idle _ _ ih =>
    simp only [List.length_cons]
    exact ⟨by omega, fun h => by omega⟩
  | @edit x xs s r m _ _ _ _ ih =>
    cases m with
    | inl i =>
      rw [flip_hidden] at ih
      dsimp only at ih
      simp only [List.length_cons]
      exact ⟨by omega, fun h => by omega⟩
    | inr j =>
      have hcost : hammingDist (s.output a) ((flip s x (.inr j)).output a) ≤ 1 := by
        rw [flip_output]
        dsimp only
        by_cases ha : a = code s x
        · rw [ha, Function.update_self]
          exact updated_weight_le _ _ _
        · simp [ha]
      have htri := hammingDist_triangle (s.output a) ((flip s x (.inr j)).output a) (r.output a)
      simp only [List.length_cons]
      refine ⟨by omega, fun h => ?_⟩
      have he := ih.2 (by omega)
      rwa [flip_output] at he

private theorem unique_nearest (v : J → Bool) (hv : v ≠ d.label)
    (heven : ∀ i, Even (Fintype.card (X i))) {t : Tables I X J}
    (ht : t.predict = fill (fun _ => d.label) d.u v) (hn : Nearest d.start t) :
    t = d.target v := by
  rw [← d.equations.target_predict] at ht
  exact (d.target_nearest v hv heven t ht).2 (hn _ ht.symm)

omit [Fintype I] [DecidableEq I] in
private theorem all_ne_unit (h : Fintype.card J ≠ 1) :
    (fun _ : J => true) ≠ d.label := by
  have hnonempty : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨d.unitBit⟩
  let : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hj⟩ := exists_ne d.unitBit
  intro he
  simpa [unitOutput, hj] using congrFun he j

private theorem terminal_code {v : J → Bool} {P : Tables I X J → Query X → Move I J → Prop}
    {r : Tables I X J} {xs} (p : Path P (d.target v) xs d.start r) : code r d.u = top := by
  have he := code_preserved p d.u ((d.equations.code_u _ _).trans (d.equations.code_u _ _).symm)
  exact he.trans (d.equations.code_u _ _)

private theorem normal_lower (h : Fintype.card J ≠ 1)
    (heven : ∀ i, Even (Fintype.card (X i))) (xs : List (Query X)) (e : Endpoint)
    (first : d.first ∈ xs) (ok : Achieves d.start d.u d.label e xs) :
    (match e with
      | .withheld => Fintype.card J
      | .displayed => Fintype.card J + 1
      | .full => d.repairs.card + Fintype.card J) ≤ xs.length := by
  obtain ⟨t, r, ht, hn, p, hu, he⟩ := ok (fun _ => true)
  have hv := d.all_ne_unit h
  have eq := d.unique_nearest _ hv heven ht hn
  subst t
  have codeu := d.terminal_code p
  rw [predict_eq, codeu] at hu
  have hbound := path_output_bound p (top (I := I))
  change hammingDist (d.initialOutput top) (r.output top) ≤ xs.length ∧
    (hammingDist (d.initialOutput top) (r.output top) = xs.length → r.hidden = d.start.hidden) at hbound
  rw [d.equations.initial_top, hu, weight_all] at hbound
  cases e with
  | withheld => exact hbound.1
  | displayed =>
    change ∀ x ∈ xs, r.predict x = d.label at he
    by_contra! hlt
    have hl : Fintype.card J = xs.length := by omega
    have hh := hbound.2 hl
    have hcode : code r d.first = top :=
      (congrArg (fun b => fun i => b i (d.first i)) hh).trans d.equations.code_initial_first
    have hh' := he d.first first
    rw [predict_eq, hcode, hu] at hh'
    exact hv hh'
  | full =>
    change r.predict = (d.target _).predict at he
    have hr := d.equations.target_of_code _ hv r he codeu
    subst r
    have hl := path_length p
    rw [d.equations.target_distance _ heven, weight_all] at hl
    have hzero : rowDistance (d.target (fun _ => true)) (d.target (fun _ => true)) = 0 := by
      simp [rowDistance]
    rw [hzero, zero_add] at hl
    simpa [h] using hl

private theorem singleton_lower (h : Fintype.card J = 1)
    (heven : ∀ i, Even (Fintype.card (X i))) (xs : List (Query X)) (e : Endpoint)
    (first : d.first ∈ xs) (ok : Achieves d.start d.u d.label e xs) :
    (match e with
      | .withheld => 1
      | .displayed => 2
      | .full => d.repairs.card + 1) ≤ xs.length := by
  have h1 : 1 ≤ xs.length := by
    cases xs with
    | nil => simp at first
    | cons => simp
  cases e with
  | withheld => exact h1
  | displayed =>
    obtain ⟨t, r, ht, hn, p, _, he⟩ := ok (zeroOutput J)
    have hv : zeroOutput J ≠ d.label := (unit_ne_zero _).symm
    have eq := d.unique_nearest _ hv heven ht hn
    subst t
    have nlt : xs.length ≠ 1 := by
      intro hl
      have hx : xs = [d.first] := by
        cases xs with
        | nil => simp at first
        | cons x tail =>
          have hn : tail.length = 0 := by simp only [List.length_cons] at hl; omega
          have he' := List.length_eq_zero_iff.mp hn
          subst tail
          have hx : x = d.first := by simpa [eq_comm] using first
          rw [hx]
      have hr := he d.first first
      rw [hx] at p
      cases p with
      | idle hh _ =>
        rw [d.equations.start_first, d.target_at_first] at hh
        exact hv hh
      | edit m _ _ hm p =>
        cases p
        cases m with
        | inl i =>
          by_cases hi : i = d.axis
          · subst i
            rw [show flip d.start d.first (.inl d.axis) =
                d.table (d.repairs.erase d.firstRow) d.initialOutput from
              d.table_hidden_edit d.repairs d.initialOutput d.firstRow d.inside_ne d.equations.firstRow_mem] at hr
            rw [predict_eq, d.first_table, ite_eq_right (Finset.notMem_erase _ _)] at hr
            change d.initialOutput d.other = d.label at hr
            exact hv (by simpa [initialOutput, h, d.equations.other_ne] using hr)
          · rw [hidden_change] at hm
            have hh : d.first i = d.u i := Function.update_of_ne hi _ _
            rw [hh, d.equations.start_hidden, d.equations.target_hidden] at hm
            simp [d.u_mem] at hm
        | inr j =>
          rw [output_change, d.equations.code_initial_first] at hm
          change d.initialOutput top j ≠ d.targetOutput (zeroOutput J) top j at hm
          simp [d.equations.initial_top, targetOutput] at hm
    change 2 ≤ xs.length
    omega
  | full =>
    obtain ⟨t, r, ht, hn, p, _, he⟩ := ok (zeroOutput J)
    have hv : zeroOutput J ≠ d.label := (unit_ne_zero _).symm
    have eq := d.unique_nearest _ hv heven ht hn
    subst t
    change r.predict = (d.target (zeroOutput J)).predict at he
    have hr := d.equations.target_of_code _ hv r he (d.terminal_code p)
    subst r
    have hl := path_length p
    rw [d.equations.target_distance _ heven, h, ite_eq_left rfl, hammingDist_self] at hl
    simpa [rowDistance] using hl

omit [Fintype I] [Fintype J] in
private theorem pad_first {t s r : Tables I X J} {n k : ℕ}
    (p : Path Free t (List.replicate n d.first) s r) (hk : n ≤ k)
    (ok : r.predict d.first = t.predict d.first) :
    Path Free t (List.replicate k d.first) s r := by
  have e : n + (k - n) = k := by omega
  rw [← e, List.replicate_add]
  exact p.append (idle_replicate (k - n) d.first ok)

private theorem const_paint_path :
    Path Free d.constantTarget [d.first] d.start (d.table d.repairs (d.paint d.label)) := by
  have p := d.paint_path (t := d.constantTarget) (d.const_at d.first)
  simpa only [show d.constantTarget.output top = d.label from rfl, d.equations.weight_unit,
    List.replicate_one] using p

private theorem singleton_const_path (h : Fintype.card J = 1) :
    Path Free d.constantTarget [d.first, d.next] d.start d.constantTarget := by
  let s := d.table d.repairs (d.paint d.label)
  have hp : code s d.next = d.other := d.equations.code_initial_next
  have hz : s.output d.other = zeroOutput J := by
    change d.paint d.label d.other = _
    simp [paint, d.equations.other_ne, initialOutput, h]
  have hf : flip s d.next (.inr d.unitBit) = d.constantTarget := by
    rw [d.table_output_edit, hp, show d.paint d.label d.other = zeroOutput J from hz]
    change Tables.mk _ _ = Tables.mk _ _
    rw [Tables.mk.injEq]
    refine ⟨rfl, ?_⟩
    funext a j
    rw [d.equations.only_bit h j]
    by_cases ha : a = d.other
    · subst a; simp [unitOutput]
    · by_cases ht : a = top
      · subst a; simp [ha, paint]
      · simp [ha, ht, paint, initialOutput]
  have p : Path Free d.constantTarget [d.next] s d.constantTarget := by
    refine .edit (.inr d.unitBit) ?_ trivial ?_ ?_
    · rw [predict_eq, hp, hz, d.const_at]
      exact (unit_ne_zero _).symm
    · rw [output_change, hp, hz]
      change false ≠ unitOutput d.unitBit d.unitBit
      simp [unitOutput]
    · rw [hf]; exact .nil _
  exact d.const_paint_path.append p

private theorem singleton_target_path (h : Fintype.card J = 1) (x : Query X) (hx : x ≠ d.u)
    (hp : code (d.table (d.repairs.erase d.firstRow) d.initialOutput) x = d.other) :
    Path Free (d.target (zeroOutput J)) [d.first, x] d.start
      (d.table (d.repairs.erase d.firstRow) (d.targetOutput (zeroOutput J))) := by
  let s := d.table (d.repairs.erase d.firstRow) d.initialOutput
  have p : Path Free (d.target (zeroOutput J)) [d.first] d.start s :=
    d.erase_edit d.repairs d.initialOutput (zeroOutput J) d.firstRow d.inside_ne d.equations.firstRow_mem
      (d.equations.initial_top.trans_ne (unit_ne_zero _).symm)
  change code s x = d.other at hp
  have hz : s.output d.other = zeroOutput J := by
    change d.initialOutput d.other = _
    simp [initialOutput, h]
  have hf : flip s x (.inr d.unitBit) =
      d.table (d.repairs.erase d.firstRow) (d.targetOutput (zeroOutput J)) := by
    rw [d.table_output_edit, hp, show d.initialOutput d.other = zeroOutput J from hz]
    change Tables.mk _ _ = Tables.mk _ _
    rw [Tables.mk.injEq]
    refine ⟨rfl, ?_⟩
    funext a j
    rw [d.equations.only_bit h j]
    by_cases ha : a = d.other
    · subst a; simp [targetOutput, d.equations.other_ne, unitOutput]
    · by_cases ht : a = top
      · subst a; simp [ha, initialOutput, targetOutput]
      · simp [ha, ht, initialOutput, targetOutput]
  have z : Path Free (d.target (zeroOutput J)) [x] s
      (d.table (d.repairs.erase d.firstRow) (d.targetOutput (zeroOutput J))) := by
    refine .edit (.inr d.unitBit) ?_ trivial ?_ ?_
    · rw [predict_eq, hp, hz, d.equations.target_off _ hx]
      exact (unit_ne_zero _).symm
    · rw [output_change, hp, hz]
      change false ≠ d.targetOutput (zeroOutput J) d.other d.unitBit
      simp [targetOutput, d.equations.other_ne, unitOutput]
    · rw [hf]; exact .nil _
  exact p.append z

private theorem const_displayed (n : ℕ) (hn : 1 ≤ n) :
    ∃ r, Path Free d.constantTarget (List.replicate n d.first) d.start r ∧
      r.predict d.u = d.label ∧ r.predict d.first = d.label := by
  refine ⟨_, d.pad_first (by simpa only [List.replicate_one] using d.const_paint_path) hn ?_,
    d.paint_u _ _, d.paint_first _⟩
  rw [d.paint_first, d.const_at]

private theorem painted_target_path (v : J → Bool) :
    Path Free (d.target v) (List.replicate (hammingDist (zeroOutput J) v) d.first)
      d.start (d.table d.repairs (d.paint v)) := by
  have p := d.paint_path (d.target_at_first v)
  have h : (d.target v).output top = v := by simp [table, targetOutput]
  simpa only [h] using p

private theorem normal_after (h : Fintype.card J ≠ 1) (v : J → Bool) (hv : v ≠ d.label)
    (k : ℕ) (hk : hammingDist (zeroOutput J) v + 1 ≤ k) :
    Path Free (d.target v) (List.replicate k d.first) d.start
      (d.table (d.repairs.erase d.firstRow) (d.targetOutput v)) := by
  have p := d.painted_target_path v
  rw [d.paint_target h] at p
  have e := d.erase_edit d.repairs (d.targetOutput v) v d.firstRow d.inside_ne d.equations.firstRow_mem
    (by simpa [targetOutput] using hv)
  have z := p.append e
  change Path Free (d.target v)
    (List.replicate (hammingDist (zeroOutput J) v) d.first ++ [d.first]) d.start _ at z
  have z' : Path Free (d.target v) (List.replicate (hammingDist (zeroOutput J) v + 1) d.first)
      d.start (d.table (d.repairs.erase d.firstRow) (d.targetOutput v)) := by
    simpa only [List.replicate_add, List.replicate_one] using z
  exact d.pad_first z' hk (by rw [d.first_target_repaired, d.target_at_first])

private theorem read_target_hole (S : Finset (HiddenRow X)) (v : J → Bool) :
    (d.table S (d.targetOutput v)).predict d.u = v := by
  rw [predict_eq, d.equations.code_u]
  simp [table, targetOutput]

private theorem achieve_partial (heven : ∀ i, Even (Fintype.card (X i))) :
    Achieves d.start d.u d.label .withheld (List.replicate (Fintype.card J) d.first) := by
  intro v
  by_cases hv : v = d.label
  · subst v
    obtain ⟨r, p, hu, _⟩ := d.const_displayed _ (Fintype.card_pos_iff.mpr ⟨d.unitBit⟩)
    exact ⟨_, r, d.equations.constant_predict, d.equations.constant_nearest, p, hu, trivial⟩
  have hn : Nearest d.start (d.target v) := fun r hr => (d.target_nearest v hv heven r hr).1
  by_cases hs : Fintype.card J = 1
  · have eq := d.equations.eq_zero_of_not_unit hs v hv
    subst v
    rw [hs, List.replicate_one]
    have p := d.erase_edit d.repairs d.initialOutput (zeroOutput J) d.firstRow d.inside_ne
      d.equations.firstRow_mem (d.equations.initial_top.trans_ne (unit_ne_zero _).symm)
    exact ⟨_, _, d.equations.target_predict _, hn, p, by rw [predict_eq, d.equations.code_u]; exact d.equations.initial_top, trivial⟩
  · by_cases ht : hammingDist (zeroOutput J) v = Fintype.card J
    · have p := d.painted_target_path v
      rw [ht] at p
      exact ⟨_, _, d.equations.target_predict _, hn, p, d.paint_u _ _, trivial⟩
    · have hw := weight_le v
      have p := d.normal_after hs v hv (Fintype.card J) (by omega)
      exact ⟨_, _, d.equations.target_predict _, hn, p, d.read_target_hole _ _, trivial⟩

private theorem achieve_displayed (heven : ∀ i, Even (Fintype.card (X i))) :
    Achieves d.start d.u d.label .displayed (List.replicate (Fintype.card J + 1) d.first) := by
  intro v
  by_cases hv : v = d.label
  · subst v
    obtain ⟨r, p, hu, hq⟩ := d.const_displayed (Fintype.card J + 1) (by omega)
    exact ⟨_, r, d.equations.constant_predict, d.equations.constant_nearest, p, hu, d.displayed_first hq _⟩
  have hn : Nearest d.start (d.target v) := fun r hr => (d.target_nearest v hv heven r hr).1
  by_cases hs : Fintype.card J = 1
  · have eq := d.equations.eq_zero_of_not_unit hs v hv
    subst v
    have he : code (d.table (d.repairs.erase d.firstRow) d.initialOutput) d.first = d.other := by
      rw [d.first_table, ite_eq_right (Finset.notMem_erase _ _)]
    have p := d.singleton_target_path hs d.first d.equations.first_ne he
    rw [hs]
    exact ⟨_, _, d.equations.target_predict _, hn, p, d.read_target_hole _ _,
      d.displayed_first (d.first_target_repaired _ _) 2⟩
  · have p := d.normal_after hs v hv _ (Nat.add_le_add_right (weight_le v) 1)
    exact ⟨_, _, d.equations.target_predict v, hn, p, d.read_target_hole _ _,
      d.displayed_first (d.first_target_repaired _ _) _⟩

omit [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] in
private theorem idle_every (t : Tables I X J) (xs : List (Query X)) : Path Free t xs t t := by
  induction xs with
  | nil => exact .nil _
  | cons _ _ ih => exact .idle rfl ih

private def remainingRows : List (HiddenRow X) := (d.repairs.erase d.firstRow).toList

omit [Fintype J] in
private theorem remainingRows_spec : d.remainingRows.toFinset = d.repairs.erase d.firstRow := by
  simp [remainingRows]

private theorem remainingRows_length : d.remainingRows.length + 1 = d.repairs.card := by
  rw [remainingRows, Finset.length_toList, Finset.card_erase_add_one d.equations.firstRow_mem]

private def allRows : List (HiddenRow X) := d.firstRow :: d.remainingRows

private theorem allRows_spec : d.allRows.toFinset = d.repairs := by
  rw [allRows, List.toFinset_cons, d.remainingRows_spec, Finset.insert_erase d.equations.firstRow_mem]

private theorem repair_end (v : J → Bool) (hv : v ≠ d.label) (l : List (HiddenRow X))
    (hs : l.toFinset ⊆ d.repairs) (S : Finset (HiddenRow X)) (hl : S ⊆ l.toFinset) :
    Path Free (d.target v) (l.map d.queryAt) (d.table S (d.targetOutput v)) (d.target v) := by
  have p := d.repair_path v hv l (fun r hr =>
    ((d.equations.mem_repairs r).mp (hs (List.mem_toFinset.mpr hr))).1) S
  simpa only [Finset.sdiff_eq_empty_iff_subset.mpr hl] using p

private def fullSchedule : List (Query X) :=
  if Fintype.card J = 1 then [d.first, d.next] ++ d.remainingRows.map d.queryAt
  else List.replicate (Fintype.card J) d.first ++ d.allRows.map d.queryAt

omit [Fintype I] [DecidableEq I] in
private theorem card_out_pos (d : Model I X J) : 0 < Fintype.card J :=
  Fintype.card_pos_iff.mpr ⟨d.unitBit⟩

private theorem fullSchedule_head : d.fullSchedule.head? = some d.first := by
  unfold fullSchedule
  split
  · rfl
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card J = n + 1 := ⟨Fintype.card J - 1, by have := d.card_out_pos; omega⟩
    simp [hn, List.replicate_succ]

private theorem fullSchedule_length : d.fullSchedule.length = d.repairs.card + Fintype.card J := by
  unfold fullSchedule
  split
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    have := d.remainingRows_length
    omega
  · simp only [allRows, List.length_append, List.length_replicate, List.length_map, List.length_cons]
    have := d.remainingRows_length
    omega

private theorem fullSchedule_omits : d.u ∉ d.fullSchedule := by
  have hk (l : List (HiddenRow X)) (h : l.toFinset ⊆ d.repairs) : d.u ∉ l.map d.queryAt := by
    intro hm
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    exact d.equations.queryAt_ne ((d.equations.mem_repairs _).mp (h (List.mem_toFinset.mpr hr))).1 he
  unfold fullSchedule
  split
  · have h := hk d.remainingRows (by rw [d.remainingRows_spec]; exact Finset.erase_subset _ _)
    simp [Ne.symm d.equations.first_ne, Ne.symm d.equations.next_ne, h]
  · have h := hk d.allRows (by rw [d.allRows_spec])
    simp [List.mem_replicate, Ne.symm d.equations.first_ne, h]

private theorem achieve_full (heven : ∀ i, Even (Fintype.card (X i))) :
    Achieves d.start d.u d.label .full d.fullSchedule := by
  intro v
  by_cases hv : v = d.label
  · subst v
    refine ⟨d.constantTarget, d.constantTarget, d.equations.constant_predict, d.equations.constant_nearest, ?_,
      d.const_at d.u, rfl⟩
    unfold fullSchedule
    split
    · exact (d.singleton_const_path ‹Fintype.card J = 1›).append (idle_every _ _)
    · rename_i h
      have p := d.const_paint_path
      rw [d.paint_target h] at p
      have he : d.targetOutput d.label = fun _ => d.label := by funext a; simp [targetOutput]
      rw [he] at p
      have hp : Path Free d.constantTarget (List.replicate (Fintype.card J) d.first) d.start
          d.constantTarget :=
        d.pad_first (n := 1) p d.card_out_pos (d.const_at _)
      exact hp.append (idle_every _ _)
  have hn : Nearest d.start (d.target v) := fun r hr => (d.target_nearest v hv heven r hr).1
  refine ⟨d.target v, d.target v, d.equations.target_predict v, hn, ?_, d.target_at_hole v, rfl⟩
  unfold fullSchedule
  split
  · rename_i h
    have eq := d.equations.eq_zero_of_not_unit h v hv
    subst v
    have hp := d.next_table (d.repairs.erase d.firstRow) d.initialOutput (Finset.erase_subset _ _)
    exact (d.singleton_target_path h d.next d.equations.next_ne hp).append
      (d.repair_end _ hv d.remainingRows (by rw [d.remainingRows_spec]; exact Finset.erase_subset _ _)
        _ (by rw [d.remainingRows_spec]))
  · rename_i h
    have he := d.allRows_spec
    by_cases hw : hammingDist (zeroOutput J) v = Fintype.card J
    · have p := d.painted_target_path v
      rw [d.paint_target h, hw] at p
      exact p.append (d.repair_end v hv d.allRows (by rw [he]) _ (by rw [he]))
    · have hwt := weight_le v
      have p := d.normal_after h v hv (Fintype.card J) (by omega)
      exact p.append
        (d.repair_end v hv d.allRows (by rw [he]) _ (by rw [he]; exact Finset.erase_subset _ _))

private theorem feasible_replicate {e : Endpoint} {n k : ℕ} (hn : 0 < n) (hk : n ≤ k)
    (ok : Achieves d.start d.u d.label e (List.replicate n d.first)) :
    Feasible d.start d.u d.first d.label e k := by
  rcases n with _ | n
  · exact False.elim (Nat.not_lt_zero _ hn)
  · refine ⟨_, rfl, ?_, by simpa using hk, ok⟩
    simp [List.mem_replicate, Ne.symm d.equations.first_ne]

private theorem lower (heven : ∀ i, Even (Fintype.card (X i))) (e : Endpoint) (k : ℕ)
    (h : Feasible d.start d.u d.first d.label e k) :
    (match e with
      | .withheld => Fintype.card J
      | .displayed => Fintype.card J + 1
      | .full => d.repairs.card + Fintype.card J) ≤ k := by
  obtain ⟨xs, hq, _, hk, ok⟩ := h
  have first : d.first ∈ xs := by
    cases xs with
    | nil => simp at hq
    | cons x tail =>
      have hx : x = d.first := Option.some.inj hq
      subst x
      exact List.mem_cons_self ..
  apply le_trans _ hk
  by_cases hcard : Fintype.card J = 1
  · cases e <;> simpa [hcard] using d.singleton_lower hcard heven xs _ first ok
  · cases e <;> exact d.normal_lower hcard heven xs _ first ok

end

end Completion.Model

/-- A starting state, its two repeated-query witnesses, and its three exact thresholds. -/
def SharpSchedule (s : Tables I X J) (u q : Query X) (j₀ : J) (m : ℕ) : Prop :=
      q ≠ u ∧ s.predict u = zeroOutput J ∧ s.predict q = zeroOutput J ∧
      (∀ a, s.output a = zeroOutput J ∨ s.output a = unitOutput j₀) ∧
      Achieves s u (unitOutput j₀) .withheld (List.replicate m q) ∧
      Achieves s u (unitOutput j₀) .displayed (List.replicate (m + 1) q) ∧
      ∀ k : ℕ,
        (Feasible s u q (unitOutput j₀) .withheld k ↔ m ≤ k) ∧
        (Feasible s u q (unitOutput j₀) .displayed k ↔ m + 1 ≤ k) ∧
        (Feasible s u q (unitOutput j₀) .full k ↔
          (∑ i, (Fintype.card (X i) / 2 - 1)) + Fintype.card J ≤ k)

/-- One starting state attains all three exact common-query thresholds. The first two
upper bounds use only repetitions of the same query, and every schedule omits the hole. -/
theorem sharp_schedule_lengths [Nonempty I] [Nonempty J]
    (hsize : ∀ i, 4 ≤ Fintype.card (X i)) (heven : ∀ i, Even (Fintype.card (X i))) :
    ∃ (s : Tables I X J) (u q : Query X) (j₀ : J), SharpSchedule s u q j₀ (Fintype.card J) := by
  let d := Model.ofSizes (J := J) hsize
  unfold SharpSchedule
  refine ⟨d.start, d.u, d.first, d.unitBit, d.equations.first_ne, d.equations.start_u, d.equations.start_first,
    d.equations.initial_range, d.achieve_partial heven, d.achieve_displayed heven, fun k => ?_⟩
  refine ⟨⟨d.lower heven .withheld k, fun hk =>
      d.feasible_replicate d.card_out_pos hk (d.achieve_partial heven)⟩,
    ⟨d.lower heven .displayed k, fun hk =>
      d.feasible_replicate (Nat.zero_lt_succ _) hk (d.achieve_displayed heven)⟩, ?_⟩
  rw [← d.equations.repairs_card]
  exact ⟨d.lower heven .full k, fun h =>
    ⟨d.fullSchedule, d.fullSchedule_head, d.fullSchedule_omits,
      d.fullSchedule_length.trans_le h, d.achieve_full heven⟩⟩

#print axioms restricted_labels
#print axioms sharp_schedule_lengths

end D5.S3.Observer.Separation.BooleanBlockWithheldSchedule
