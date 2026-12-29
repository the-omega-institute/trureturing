/- GID: D5/S3/Observer/Separation/BooleanBlockWithheldSchedule/Completion
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanBlockWithheldSchedule/Completion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nearest completions of one missing label from a balanced Boolean table. -/

import D5.S3.Observer.Separation.BooleanBlockTeacher
import D5.S3.Observer.Separation.FixedBlockSliceCapacity

/-! Balanced initial tables and their nearest one-hole completions. -/

namespace D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion

open Function Finset
open BooleanBlockRowRadius (Tables rowDistance)
open BooleanBlockTeacher (Nearest)
open FixedBlockSliceCapacity (fill fill_at_hole fill_off_hole)
open scoped BigOperators

variable {I J : Type*} {X : I → Type*}

abbrev Query (X : I → Type*) := (i : I) → X i

/-- The hidden address computed by the current tables. -/
abbrev code (s : Tables I X J) (x : Query X) : I → Bool := BooleanBlockTeacher.bits s x

/-- The unit output with the indicated bit set. -/
noncomputable def unitOutput (j₀ : J) : J → Bool := by
  classical
  exact fun j => decide (j = j₀)

abbrev zeroOutput (J : Type*) : J → Bool := fun _ => false

private theorem unit_apply (j₀ : J) : unitOutput j₀ j₀ = true := by simp [unitOutput]

abbrev HiddenRow (X : I → Type*) := Σ i, X i

/-- A balanced initial split in each block and the points used by the shared schedules. -/
structure Model (I : Type*) (X : I → Type*) (J : Type*)
    [∀ i, Fintype (X i)] where
  u : Query X
  axis : I
  inside : X axis
  outside : X axis
  unitBit : J
  half : ∀ i, Finset (X i)
  size : ∀ i, 4 ≤ Fintype.card (X i)
  u_mem : ∀ i, u i ∈ half i
  inside_mem : inside ∈ half axis
  inside_ne : inside ≠ u axis
  outside_not_mem : outside ∉ half axis
  half_card : ∀ i, (half i).card = Fintype.card (X i) / 2

variable [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]

omit [Fintype I] [DecidableEq I] [Fintype J] in
private theorem model_exists [Nonempty I] [Nonempty J]
    (hsize : ∀ i, 4 ≤ Fintype.card (X i)) : Nonempty (Model I X J) := by
  classical
  let u : Query X := fun i => Classical.choice (Fintype.card_pos_iff.mp (by have := hsize i; omega))
  have hc (i : I) : Fintype.card (X i) / 2 - 1 ≤ (Finset.univ.erase (u i)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  choose A sub cardA using fun i => Finset.exists_subset_card_eq (hc i)
  let half i := insert (u i) (A i)
  have hA (i : I) : u i ∉ A i := fun h =>
    Finset.ne_of_mem_erase (sub i h) rfl
  have hh (i : I) : (half i).card = Fintype.card (X i) / 2 := by
    rw [Finset.card_insert_of_notMem (hA i), cardA]
    have := hsize i
    omega
  let axis : I := Classical.arbitrary I
  have hpos : 0 < (A axis).card := by rw [cardA]; have := hsize axis; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  have hproper : (half axis).card < (Finset.univ : Finset (X axis)).card := by
    rw [hh, Finset.card_univ]
    have := hsize axis
    omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hproper
  exact ⟨⟨u, axis, a, b, Classical.arbitrary J, half, hsize, fun i => Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem ha, fun h => hA axis (h ▸ ha), hb, hh⟩⟩

namespace Model

noncomputable section

local instance {A : Type*} : DecidableEq A := Classical.decEq A

variable (d : Model I X J)

abbrev label := unitOutput d.unitBit

def first : Query X := Function.update d.u d.axis d.inside

def next : Query X := Function.update d.u d.axis d.outside

def firstRow : HiddenRow X := ⟨d.axis, d.inside⟩

def queryAt (r : HiddenRow X) : Query X := Function.update d.u r.1 r.2

omit [Fintype I] [Fintype J] in
private theorem first_ne : d.first ≠ d.u := by
  intro h
  exact d.inside_ne (by simpa [first] using congrFun h d.axis)

omit [Fintype I] [Fintype J] in
private theorem next_ne : d.next ≠ d.u := by
  intro h
  apply d.outside_not_mem
  have : d.outside = d.u d.axis := by simpa [next] using congrFun h d.axis
  rw [this]
  exact d.u_mem _

omit [Fintype I] [Fintype J] in
private theorem queryAt_ne {r : HiddenRow X} (hr : r.2 ≠ d.u r.1) : d.queryAt r ≠ d.u := by
  intro h
  exact hr (by simpa [queryAt] using congrFun h r.1)

def top : I → Bool := fun _ => true

def other : I → Bool := Function.update (top (I := I)) d.axis false

omit [Fintype I] [Fintype J] in
private theorem other_ne : d.other ≠ top := by
  intro h
  simpa [other, top] using congrFun h d.axis

noncomputable def initialOutput (a : I → Bool) : J → Bool := by
  classical
  exact if a = top ∨ (Fintype.card J = 1 ∧ a = d.other) then zeroOutput J else d.label

noncomputable def repairs : Finset (HiddenRow X) := by
  classical
  exact Finset.univ.sigma fun i => (d.half i).erase (d.u i)

omit [DecidableEq I] [Fintype J] in
private theorem mem_repairs (r : HiddenRow X) :
    r ∈ d.repairs ↔ r.2 ≠ d.u r.1 ∧ r.2 ∈ d.half r.1 := by
  simp [repairs]

omit [DecidableEq I] [Fintype J] in
private theorem firstRow_mem : d.firstRow ∈ d.repairs :=
  (d.mem_repairs _).mpr ⟨d.inside_ne, d.inside_mem⟩

omit [DecidableEq I] [Fintype J] in
private theorem repairs_card :
    d.repairs.card = ∑ i, (Fintype.card (X i) / 2 - 1) := by
  classical
  simp [repairs, Finset.card_sigma, Finset.card_erase_of_mem, d.u_mem, d.half_card]

noncomputable def table (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool) :
    Tables I X J := by
  classical
  exact ⟨fun i a => decide (a = d.u i ∨ ⟨i, a⟩ ∈ S), out⟩

abbrev start := d.table d.repairs d.initialOutput

noncomputable def targetOutput (v : J → Bool) (a : I → Bool) : J → Bool := by
  classical
  exact if a = top then v else d.label

abbrev target (v : J → Bool) := d.table ∅ (d.targetOutput v)

abbrev constantTarget : Tables I X J := ⟨d.start.hidden, fun _ => d.label⟩

private theorem start_hidden (i : I) (a : X i) :
    d.start.hidden i a = decide (a ∈ d.half i) := by
  classical
  simp only [table, mem_repairs]
  congr 1
  exact propext ⟨fun h => h.elim (fun h => h.symm ▸ d.u_mem i) And.right,
    fun h => Classical.em (a = d.u i) |>.imp id (fun hn => ⟨hn, h⟩)⟩

omit [Fintype J] in
private theorem target_hidden (v : J → Bool) (i : I) (a : X i) :
    (d.target v).hidden i a = decide (a = d.u i) := by
  classical
  simp [table]

omit [Fintype I] [Fintype J] in
private theorem code_u (S : Finset (HiddenRow X)) (out : (I → Bool) → J → Bool) :
    code (d.table S out) d.u = top := by
  classical
  funext i
  simp [code, BooleanBlockTeacher.bits, table, top]

omit [Fintype J] in
private theorem code_target_iff (v : J → Bool) (x : Query X) :
    code (d.target v) x = top ↔ x = d.u := by
  classical
  constructor
  · intro h
    funext i
    simpa [code, BooleanBlockTeacher.bits, top, target_hidden] using congrFun h i
  · rintro rfl
    exact d.code_u _ _

omit [Fintype J] in
private theorem target_predict (v : J → Bool) :
    (d.target v).predict = fill (fun _ => d.label) d.u v := by
  classical
  funext x
  change d.targetOutput v (code (d.target v) x) = _
  simp [targetOutput, code_target_iff, fill]

private theorem constant_predict :
    d.constantTarget.predict = fill (fun _ => d.label) d.u d.label := by
  funext x
  by_cases h : x = d.u
  · rw [h, fill_at_hole]
    rfl
  · rw [fill_off_hole _ _ _ _ h]
    rfl

private theorem start_u : d.start.predict d.u = zeroOutput J := by
  change d.initialOutput (code d.start d.u) = _
  rw [d.code_u]
  simp [initialOutput]

private theorem code_initial_first : code d.start d.first = top := by
  funext i
  by_cases hi : i = d.axis
  · subst i
    simp [code, BooleanBlockTeacher.bits, first, start_hidden, d.inside_mem, top]
  · simp [code, BooleanBlockTeacher.bits, first, start_hidden, Function.update_of_ne hi, d.u_mem, top]

private theorem code_initial_next : code d.start d.next = d.other := by
  funext i
  by_cases hi : i = d.axis
  · subst i
    simp [code, BooleanBlockTeacher.bits, next, start_hidden, other, d.outside_not_mem]
  · simp [code, BooleanBlockTeacher.bits, next, start_hidden, other, Function.update_of_ne hi, d.u_mem, top]

private theorem start_first : d.start.predict d.first = zeroOutput J := by
  change d.initialOutput (code d.start d.first) = _
  rw [d.code_initial_first]
  simp [initialOutput]

omit [Fintype I] [DecidableEq I] in
private theorem only_bit (h : Fintype.card J = 1) (j : J) : j = d.unitBit := by
  have := Fintype.card_le_one_iff.mp h.le
  exact this j d.unitBit

omit [Fintype I] [DecidableEq I] in
private theorem eq_zero_of_not_unit (h : Fintype.card J = 1) (v : J → Bool)
    (hv : v ≠ d.label) : v = zeroOutput J := by
  have hn : v d.unitBit = false := by
    cases hb : v d.unitBit
    · rfl
    · exfalso
      apply hv
      funext j
      rw [d.only_bit h j, hb]
      exact (unit_apply _).symm
  funext j
  exact d.only_bit h j ▸ hn

omit [Fintype J] in
private theorem target_off (v : J → Bool) {x : Query X} (hx : x ≠ d.u) :
    (d.target v).predict x = d.label := by
  rw [d.target_predict, fill_off_hole _ _ _ _ hx]

private theorem hidden_count (r : Tables I X J) (i : I)
    (hr : ∀ a, r.hidden i a = (if a = d.u i then r.hidden i (d.u i) else !(r.hidden i (d.u i))))
    (heven : Even (Fintype.card (X i))) :
    hammingDist (d.start.hidden i) (r.hidden i) =
      Fintype.card (X i) / 2 - 1 + (if r.hidden i (d.u i) = true then 0 else 2) := by
  let A := d.half i
  have hA : A.card = Fintype.card (X i) / 2 := d.half_card i
  rcases hb : r.hidden i (d.u i) with _ | _
  · have hf : (Finset.univ.filter fun a => d.start.hidden i a ≠ r.hidden i a) =
        insert (d.u i) (Finset.univ \ A) := by
      ext a
      by_cases hu : a = d.u i
      · subst a
        simp [start_hidden, hb, d.u_mem]
      · simp [start_hidden, hr a, hb, hu, A]
    unfold hammingDist
    rw [hf, Finset.card_insert_of_notMem (by simp [A, d.u_mem]),
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hp : 1 ≤ Fintype.card (X i) / 2 := by
      rw [← hA]
      exact Finset.card_pos.mpr ⟨d.u i, d.u_mem i⟩
    obtain ⟨n, hn⟩ := heven
    omega
  · have hf : (Finset.univ.filter fun a => d.start.hidden i a ≠ r.hidden i a) = A.erase (d.u i) := by
      ext a
      by_cases hu : a = d.u i
      · subst a; simp [start_hidden, hb, d.u_mem]
      · simp [start_hidden, hr a, hb, hu, A]
    unfold hammingDist
    rw [hf, Finset.card_erase_of_mem (d.u_mem i), hA]
    simp

omit [Fintype J] in
private theorem split_for_target (v : J → Bool) (hv : v ≠ d.label)
    (r : Tables I X J) (hr : r.predict = (d.target v).predict) (i : I) (a : X i) :
    r.hidden i a = if a = d.u i then r.hidden i (d.u i) else !(r.hidden i (d.u i)) := by
  by_cases hu : a = d.u i
  · simp [hu]
  · rw [ite_eq_right hu]
    apply Bool.eq_not_of_ne
    intro he
    have eq : r.predict (Function.update d.u i a) = r.predict d.u := by
      apply congrArg r.output
      funext j
      by_cases h : j = i
      · subst j; simpa using he
      · simp [Function.update_of_ne h]
    have hne : Function.update d.u i a ≠ d.u := by
      intro h
      exact hu (by simpa using congrFun h i)
    rw [hr, d.target_off v hne, d.target_predict, fill_at_hole] at eq
    exact hv eq.symm

private theorem hidden_target_cost (v : J → Bool) (heven : ∀ i, Even (Fintype.card (X i))) :
    (∑ i, hammingDist (d.start.hidden i) ((d.target v).hidden i)) = d.repairs.card := by
  rw [d.repairs_card]
  apply Finset.sum_congr rfl
  intro i _
  have hs (a : X i) :
      (d.target v).hidden i a =
        if a = d.u i then (d.target v).hidden i (d.u i) else !((d.target v).hidden i (d.u i)) := by
    simp only [target_hidden, decide_true, Bool.not_true]
    by_cases hu : a = d.u i <;> simp [hu]
  rw [d.hidden_count _ i hs (heven i)]
  simp [target_hidden]

omit [Fintype J] in
private theorem output_of_target (v : J → Bool) (hv : v ≠ d.label)
    (r : Tables I X J) (hr : r.predict = (d.target v).predict) (a : I → Bool) :
    r.output a = if a = code r d.u then v else d.label := by
  by_cases h : a = code r d.u
  · rw [ite_eq_left h, h]
    change r.predict d.u = _
    rw [hr, d.target_predict, fill_at_hole]
  · rw [ite_eq_right h]
    have hit (i : I) : ∃ x, r.hidden i x = a i := by
      by_cases hi : a i = r.hidden i (d.u i)
      · exact ⟨d.u i, hi.symm⟩
      · have hcard : 1 < Fintype.card (X i) := by have := d.size i; omega
        let : Nontrivial (X i) := Fintype.one_lt_card_iff_nontrivial.mp hcard
        obtain ⟨x, hx⟩ := exists_ne (d.u i)
        exact ⟨x, by rw [d.split_for_target v hv r hr i x, ite_eq_right hx]; exact (Bool.eq_not_of_ne hi).symm⟩
    choose x hx using hit
    have hxa : code r x = a := funext hx
    have hxu : x ≠ d.u := fun he => h (hxa.symm.trans (congrArg (code r) he))
    rw [← hxa]
    change r.predict x = _
    rw [hr, d.target_off v hxu]

private abbrev outputCost (r : Tables I X J) :=
  ∑ a, hammingDist (d.initialOutput a) (r.output a)

private theorem distance_split (r : Tables I X J) :
    rowDistance d.start r =
      (∑ i, hammingDist (d.start.hidden i) (r.hidden i)) + d.outputCost r := by
  unfold rowDistance
  congr 1
  simp only [outputCost, hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter, table]
  exact Finset.sum_comm

omit [Fintype I] [DecidableEq I] in
private theorem weight_unit : hammingDist (zeroOutput J) d.label = 1 := by
  unfold hammingDist
  rw [show (Finset.univ.filter fun j => zeroOutput J j ≠ d.label j) = {d.unitBit} by
    ext j
    simp [unitOutput]]
  simp

private theorem initial_top : d.initialOutput top = zeroOutput J := by simp [initialOutput]

private theorem constant_outputCost :
    d.outputCost d.constantTarget = if Fintype.card J = 1 then 2 else 1 := by
  let bad : Finset (I → Bool) := if Fintype.card J = 1 then {top, d.other} else {top}
  have hn (a : I → Bool) :
      hammingDist (d.initialOutput a) (d.constantTarget.output a) = if a ∈ bad then 1 else 0 := by
    by_cases ha : a ∈ bad
    · have hw : a = top ∨ (Fintype.card J = 1 ∧ a = d.other) := by
        by_cases h : Fintype.card J = 1 <;> simpa [bad, h] using ha
      simp [ha, initialOutput, hw, weight_unit]
    · have hw : ¬(a = top ∨ (Fintype.card J = 1 ∧ a = d.other)) := by
        by_cases h : Fintype.card J = 1 <;> simpa [bad, h] using ha
      simp [ha, initialOutput, hw]
  change (∑ a, _) = _
  simp only [hn, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [show (Finset.univ.filter fun a => a ∈ bad) = bad by ext; simp]
  by_cases h : Fintype.card J = 1
  · simp [bad, h, d.other_ne.symm]
  · simp [bad, h]

private theorem output_spike (r : Tables I X J) (v : J → Bool) (a : I → Bool)
    (hr : ∀ b, r.output b = if b = a then v else d.label) :
    d.outputCost r + hammingDist (d.initialOutput a) d.label =
      d.outputCost d.constantTarget + hammingDist (d.initialOutput a) v := by
  have eq : ∑ b ∈ Finset.univ.erase a, hammingDist (d.initialOutput b) (r.output b) =
      ∑ b ∈ Finset.univ.erase a, hammingDist (d.initialOutput b) (d.constantTarget.output b) := by
    apply Finset.sum_congr rfl
    intro b hb
    simp [hr b, Finset.ne_of_mem_erase hb]
  change (∑ b, hammingDist (d.initialOutput b) (r.output b)) + _ =
    (∑ b, hammingDist (d.initialOutput b) (d.constantTarget.output b)) + _
  have eq1 := Finset.sum_erase_add (f := fun b => hammingDist (d.initialOutput b) (r.output b))
    Finset.univ (Finset.mem_univ a)
  have eq2 := Finset.sum_erase_add (f := fun b => hammingDist (d.initialOutput b)
    (d.constantTarget.output b)) Finset.univ (Finset.mem_univ a)
  rw [← eq1, ← eq2, eq, hr a, ite_eq_left rfl]
  simp only
  omega

private theorem target_output_cost (v : J → Bool) :
    d.outputCost (d.target v) =
      (if Fintype.card J = 1 then 1 else 0) + hammingDist (zeroOutput J) v := by
  have hs := d.output_spike (d.target v) v top (fun _ => rfl)
  rw [d.initial_top, d.weight_unit, d.constant_outputCost] at hs
  by_cases h : Fintype.card J = 1 <;> simp only [h, ↓reduceIte] at hs ⊢ <;> omega

private theorem target_distance (v : J → Bool) (heven : ∀ i, Even (Fintype.card (X i))) :
    rowDistance d.start (d.target v) =
      d.repairs.card + (if Fintype.card J = 1 then 1 else 0) + hammingDist (zeroOutput J) v := by
  rw [d.distance_split, d.hidden_target_cost v heven, d.target_output_cost]
  omega

omit [Fintype J] in
private theorem target_of_code (v : J → Bool) (hv : v ≠ d.label)
    (r : Tables I X J) (hr : r.predict = (d.target v).predict) (hu : code r d.u = top) :
    r = d.target v := by
  have hh : r.hidden = (d.target v).hidden := by
    funext i a
    have hi := congrFun hu i
    change r.hidden i (d.u i) = true at hi
    rw [d.split_for_target v hv r hr, hi, d.target_hidden]
    by_cases ha : a = d.u i <;> simp [ha]
  have ho : r.output = (d.target v).output := funext fun a => by
    rw [d.output_of_target v hv r hr, hu]
    rfl
  cases r
  exact congrArg₂ Tables.mk hh ho

private theorem constant_nearest : Nearest d.start d.constantTarget := by
  intro r hr
  rw [d.distance_split, d.distance_split, d.constant_outputCost]
  change (∑ i, hammingDist (d.start.hidden i) (d.start.hidden i)) + _ ≤ _
  simp only [hammingDist_self, Finset.sum_const_zero, zero_add]
  by_cases hall : ∀ i, Surjective (r.hidden i)
  · have hout : r.output = d.constantTarget.output := by
      funext a
      choose x hx using fun i => hall i (a i)
      have he : code r x = a := funext hx
      rw [← he]
      change r.predict x = d.constantTarget.output (code r x)
      rw [hr]
      rfl
    rw [show d.outputCost r = d.outputCost d.constantTarget by simp only [outputCost, hout],
      d.constant_outputCost]
    omega
  · push Not at hall
    obtain ⟨i, h⟩ := hall
    unfold Surjective at h
    push Not at h
    obtain ⟨b, hb⟩ := h
    have hconst (x : X i) : r.hidden i x = !b := by
      cases b <;> cases he : r.hidden i x <;> simp_all
    have hcost : 2 ≤ hammingDist (d.start.hidden i) (r.hidden i) := by
      unfold hammingDist
      cases b
      · rw [show (Finset.univ.filter fun x => d.start.hidden i x ≠ r.hidden i x) =
            Finset.univ \ d.half i by ext x; simp [hconst, start_hidden]]
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, d.half_card]
        have := d.size i
        omega
      · rw [show (Finset.univ.filter fun x => d.start.hidden i x ≠ r.hidden i x) =
            d.half i by ext x; simp [hconst, start_hidden]]
        rw [d.half_card]
        have := d.size i
        omega
    have hle := Finset.single_le_sum (f := fun i => hammingDist (d.start.hidden i) (r.hidden i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    split <;> omega

private theorem initial_range (a : I → Bool) :
    d.start.output a = zeroOutput J ∨ d.start.output a = d.label := by
  change d.initialOutput a = _ ∨ d.initialOutput a = _
  unfold initialOutput
  split <;> simp


/-- The equations of the starting state and the chosen completion tables. -/
class Equations : Prop where
  first_ne : d.first ≠ d.u
  next_ne : d.next ≠ d.u
  queryAt_ne : ∀ {r : HiddenRow X}, r.2 ≠ d.u r.1 → d.queryAt r ≠ d.u
  other_ne : d.other ≠ top
  mem_repairs : ∀ r : HiddenRow X, r ∈ d.repairs ↔ r.2 ≠ d.u r.1 ∧ r.2 ∈ d.half r.1
  firstRow_mem : d.firstRow ∈ d.repairs
  repairs_card : d.repairs.card = ∑ i, (Fintype.card (X i) / 2 - 1)
  start_hidden : ∀ i (a : X i), d.start.hidden i a = decide (a ∈ d.half i)
  target_hidden : ∀ v (i : I) (a : X i), (d.target v).hidden i a = decide (a = d.u i)
  code_u : ∀ S out, code (d.table S out) d.u = top
  target_predict : ∀ v, (d.target v).predict = fill (fun _ => d.label) d.u v
  constant_predict : d.constantTarget.predict = fill (fun _ => d.label) d.u d.label
  start_u : d.start.predict d.u = zeroOutput J
  code_initial_first : code d.start d.first = top
  code_initial_next : code d.start d.next = d.other
  start_first : d.start.predict d.first = zeroOutput J
  only_bit : Fintype.card J = 1 → ∀ j, j = d.unitBit
  eq_zero_of_not_unit : Fintype.card J = 1 → ∀ v, v ≠ d.label → v = zeroOutput J
  target_off : ∀ v {x : Query X}, x ≠ d.u → (d.target v).predict x = d.label
  weight_unit : hammingDist (zeroOutput J) d.label = 1
  initial_top : d.initialOutput top = zeroOutput J
  target_distance : ∀ v, (∀ i, Even (Fintype.card (X i))) →
    rowDistance d.start (d.target v) =
      d.repairs.card + (if Fintype.card J = 1 then 1 else 0) + hammingDist (zeroOutput J) v
  target_of_code : ∀ v, v ≠ d.label → ∀ r : Tables I X J,
    r.predict = (d.target v).predict → code r d.u = top → r = d.target v
  constant_nearest : Nearest d.start d.constantTarget
  initial_range : ∀ a, d.start.output a = zeroOutput J ∨ d.start.output a = d.label

/-- Every balanced starting model satisfies the completion equations. -/
instance equations : Equations d where
  first_ne := d.first_ne
  next_ne := d.next_ne
  queryAt_ne := d.queryAt_ne
  other_ne := d.other_ne
  mem_repairs := d.mem_repairs
  firstRow_mem := d.firstRow_mem
  repairs_card := d.repairs_card
  start_hidden := d.start_hidden
  target_hidden := d.target_hidden
  code_u := d.code_u
  target_predict := d.target_predict
  constant_predict := d.constant_predict
  start_u := d.start_u
  code_initial_first := d.code_initial_first
  code_initial_next := d.code_initial_next
  start_first := d.start_first
  only_bit := d.only_bit
  eq_zero_of_not_unit := d.eq_zero_of_not_unit
  target_off := d.target_off
  weight_unit := d.weight_unit
  initial_top := d.initial_top
  target_distance := d.target_distance
  target_of_code := d.target_of_code
  constant_nearest := d.constant_nearest
  initial_range := d.initial_range

/-- Choose a balanced starting model, one axis, and two distinct visible queries. -/
noncomputable def ofSizes [Nonempty I] [Nonempty J]
    (hsize : ∀ i, 4 ≤ Fintype.card (X i)) : Model I X J :=
  Classical.choice (model_exists hsize)

end

end Model

/-- A nonconstant completion has a unique nearest realization. -/
theorem target_nearest (d : Model I X J) (v : J → Bool) (hv : v ≠ d.label)
    (heven : ∀ i, Even (Fintype.card (X i))) (r : Tables I X J)
    (hr : r.predict = (d.target v).predict) :
    rowDistance d.start (d.target v) ≤ rowDistance d.start r ∧
      (rowDistance d.start r ≤ rowDistance d.start (d.target v) → r = d.target v) := by
  have hout : d.outputCost (d.target v) ≤ d.outputCost r := by
    have ht := d.output_spike (d.target v) v Model.top (fun _ => rfl)
    have hs := d.output_spike r v (code r d.u) (d.output_of_target v hv r hr)
    rw [d.initial_top, d.weight_unit] at ht
    rcases (show d.initialOutput (code r d.u) = zeroOutput J ∨
        d.initialOutput (code r d.u) = d.label by
          unfold Model.initialOutput
          split <;> simp) with h | h
    · rw [h, d.weight_unit] at hs
      omega
    · rw [h, hammingDist_self] at hs
      have ht' := hammingDist_triangle (zeroOutput J) d.label v
      rw [d.weight_unit] at ht'
      omega
  have hsplit : (∑ i, hammingDist (d.start.hidden i) (r.hidden i)) =
      d.repairs.card + ∑ i, if r.hidden i (d.u i) = true then 0 else 2 := by
    simp only [d.hidden_count r _ (d.split_for_target v hv r hr _) (heven _), Finset.sum_add_distrib]
    rw [← d.repairs_card]
  rw [d.distance_split, d.distance_split, d.hidden_target_cost v heven, hsplit]
  refine ⟨by omega, fun h => ?_⟩
  have hs : (∑ i, if r.hidden i (d.u i) = true then 0 else 2) = 0 := by omega
  have hu (i : I) : r.hidden i (d.u i) = true := by
    by_contra h
    have hle := Finset.single_le_sum (f := fun i => if r.hidden i (d.u i) = true then 0 else 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hs, ite_eq_right h] at hle
    omega
  exact d.target_of_code v hv r hr (funext hu)


end D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion
