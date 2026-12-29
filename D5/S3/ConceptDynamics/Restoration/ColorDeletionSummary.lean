/- GID: D5/S3/ConceptDynamics/Restoration/ColorDeletionSummary
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Restoration/ColorDeletionSummary
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Derive sharp timing-dependent color summaries for recovery after one deletion. -/

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-! A color query reserves one position after a deletion. The remaining
positions of nonforbidden colors determine a label only when they agree
across all legal choices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary

open Finset Function

universe u v

variable {X : Type u} {Y : Type v}

def fiber [Fintype X] [DecidableEq Y] (g : X → Y) (v : Y) : Finset X :=
  univ.filter fun i => g i = v

def after [Fintype X] [DecidableEq X] [DecidableEq Y]
    (g : X → Y) (j : X) (v : Y) : Finset X :=
  (fiber g v).erase j

def palette [Fintype X] [DecidableEq Y] (g : X → Y) : Finset Y := univ.image g

/-- Both multiplicity bounds on the original color classes. -/
def Caps [Fintype X] [DecidableEq X] [DecidableEq Y] (g : X → Y) : Prop :=
  (∀ v, (fiber g v).card + 4 ≤ Fintype.card X) ∧
  ∀ v r, v ≠ r → ((fiber g v) ∪ fiber g r).card + 2 ≤ Fintype.card X

/-- The row k can be chosen after deleting j and reserving another row of color v. -/
def Possible (g z : X → Y) (j : X) (v : Y) (k : X) : Prop :=
  k ≠ j ∧ g k ≠ z j ∧ ∃ t, t ≠ j ∧ t ≠ k ∧ g t = v

/-- There is at least one legal second row. -/
def Legal (g z : X → Y) (j : X) (v : Y) : Prop := ∃ k, Possible g z j v k

/-- All possible second rows have the same color, and some such row exists. -/
def UniqueColor (g z : X → Y) (j : X) (v r : Y) : Prop :=
  Legal g z j v ∧ ∀ k, Possible g z j v k → g k = r

/-- The unique color, or none when the possible second rows have no unique color. -/
noncomputable def answer (g z : X → Y) (j : X) (v : Y) : Option Y := by
  classical
  exact if h : ∃ r, UniqueColor g z j v r then some (Classical.choose h) else none

variable {g z : X → Y}

private theorem uniqueColor_value {j : X} {v r s : Y}
    (hr : UniqueColor g z j v r) (hs : UniqueColor g z j v s) : r = s := by
  obtain ⟨k, hk⟩ := hr.1
  exact (hr.2 k hk).symm.trans (hs.2 k hk)

private theorem answer_eq_some {j : X} {v r : Y} :
    answer g z j v = some r ↔ UniqueColor g z j v r := by
  classical
  unfold answer
  split
  · rename_i h
    exact ⟨fun e => (Option.some.inj e) ▸ Classical.choose_spec h,
      fun h' => congrArg some (uniqueColor_value (Classical.choose_spec h) h')⟩
  · rename_i h
    exact ⟨fun e => by contradiction, fun h' => (h ⟨r, h'⟩).elim⟩

private theorem legal_occurs {j : X} {v : Y} (h : Legal g z j v) :
    ∃ t, t ≠ j ∧ g t = v := by
  obtain ⟨k, _, _, t, ht, _, hv⟩ := h
  exact ⟨t, ht, hv⟩

variable [Fintype X] [DecidableEq X] [DecidableEq Y]

private theorem after_mem {j x : X} {v : Y} :
    x ∈ after g j v ↔ x ≠ j ∧ g x = v := by
  simp [after, fiber]

private theorem pair_cover (h : Caps g) {j : X} {v r : Y}
    (hu : UniqueColor g z j v r) :
    ∃ t, t ≠ j ∧ g t = v ∧ z j ≠ r ∧
      ({j, t} : Finset X)ᶜ = fiber g (z j) ∪ fiber g r := by
  obtain ⟨k, hk, hkz, t, ht, htk, htv⟩ := hu.1
  have hkr := hu.2 k ⟨hk, hkz, t, ht, htk, htv⟩
  have hzr : z j ≠ r := fun e => hkz (hkr.trans e.symm)
  let S : Finset X := {j, t}
  let U := fiber g (z j) ∪ fiber g r
  have hS : S.card = 2 := card_pair_eq_two_iff.mpr ht.symm
  have hbound : U.card + 2 ≤ Fintype.card X := h.2 _ _ hzr
  have hsub : Sᶜ ⊆ U := by
    intro x hx
    have hx' : x ≠ j ∧ x ≠ t := by simpa [S] using hx
    by_cases hxz : g x = z j
    · simp [U, fiber, hxz]
    · have hxr := hu.2 x ⟨hx'.1, hxz, t, ht, hx'.2.symm, htv⟩
      simp [U, fiber, hxr]
  have htotal := card_add_card_compl S
  have hcard : U.card ≤ Sᶜ.card := by omega
  exact ⟨t, ht, htv, hzr, eq_of_subset_of_card_le hsub hcard⟩

/-- A unique answer leaves a singleton queried color and two other colors,
each represented at least twice after the deletion. -/
private theorem unique_color_shape (h : Caps g) {j : X} {v r : Y}
    (hu : UniqueColor g z j v r) :
    (after g j v).card = 1 ∧ 2 ≤ (after g j (z j)).card ∧ 2 ≤ (after g j r).card ∧
    v ≠ z j ∧ v ≠ r ∧ z j ≠ r ∧
    ∀ x, x ≠ j → g x = v ∨ g x = z j ∨ g x = r := by
  obtain ⟨t, ht, htv, hzr, hc⟩ := pair_cover h hu
  let S : Finset X := {j, t}
  have hS : S.card = 2 := card_pair_eq_two_iff.mpr ht.symm
  have htU : t ∉ fiber g (z j) ∪ fiber g r := by rw [← hc]; simp
  have hjU : j ∉ fiber g (z j) ∪ fiber g r := by rw [← hc]; simp
  have hv : v ≠ z j ∧ v ≠ r := by simpa [fiber, htv] using htU
  have hj : j ∉ fiber g (z j) ∧ j ∉ fiber g r := by simpa only [mem_union, not_or] using hjU
  have hSV : after g j v = {t} := by
    ext x
    rw [after_mem, mem_singleton]
    constructor
    · intro hx
      by_contra hn
      have hm : x ∈ Sᶜ := by simp [S, hx.1, hn]
      change x ∈ ({j,t} : Finset X)ᶜ at hm
      rw [hc] at hm
      simp [fiber, hx.2, hv.1, hv.2] at hm
    · rintro rfl
      exact ⟨ht, htv⟩
  have htotal := card_add_card_compl S
  change (S : Finset X)ᶜ = fiber g (z j) ∪ fiber g r at hc
  rw [hc] at htotal
  have hsum := card_union_le (fiber g (z j)) (fiber g r)
  have hz := h.1 (z j)
  have hr := h.1 r
  have hzAfter : after g j (z j) = fiber g (z j) := erase_eq_of_notMem hj.1
  have hrAfter : after g j r = fiber g r := erase_eq_of_notMem hj.2
  refine ⟨by rw [hSV, card_singleton], by rw [hzAfter]; omega,
    by rw [hrAfter]; omega, hv.1, hv.2, hzr, ?_⟩
  intro x hx
  by_cases hxt : x = t
  · exact Or.inl (hxt ▸ htv)
  · have hm : x ∈ Sᶜ := by simp [S, hx, hxt]
    rw [hc] at hm
    exact Or.inr (by simpa [fiber] using hm)

private theorem same_answer_on_singletons (h : Caps g) {j : X} {v w : Y}
    (hv : Legal g z j v) (hw : Legal g z j w)
    (he : (after g j v).card = 1 ↔ (after g j w).card = 1) :
    answer g z j v = answer g z j w := by
  have next (d e r : Y) (hu : UniqueColor g z j d r)
      (hlegal : Legal g z j e) (heq : (after g j d).card = 1 ↔ (after g j e).card = 1) :
      e = d := by
    obtain ⟨hs, hz, hr, _, _, _, hall⟩ := unique_color_shape h hu
    have he1 := heq.mp hs
    obtain ⟨t, ht, hte⟩ := legal_occurs hlegal
    rcases hall t ht with hd | htz | htr
    · exact hte.symm.trans hd
    · rw [hte.symm.trans htz] at he1
      omega
    · rw [hte.symm.trans htr] at he1
      omega
  cases hx : answer g z j v with
  | some r =>
    have hwv := next v w r (answer_eq_some.mp hx) hw he
    rw [hwv]
    exact hx.symm
  | none =>
    cases hy : answer g z j w with
    | none => rfl
    | some r =>
      have hvw := next w v r (answer_eq_some.mp hy) hv he.symm
      rw [hvw] at hx
      exact hx.symm.trans hy

/-- Zero-error recovery on legal pairs. Only the decoder must always see j. -/
def Recovers {M : Type*} (g z : X → Y) (encode : X → Y → M) : Prop :=
  ∃ decode : X → M → Option Y, ∀ j v, Legal g z j v → decode j (encode j v) = answer g z j v

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem decoder_of_equal_messages {M : Type*} (encode : X → Y → M)
    (h : ∀ j v w, Legal g z j v → Legal g z j w → encode j v = encode j w →
      answer g z j v = answer g z j w) :
    Recovers g z encode := by
  let S := {p : X × Y // Legal g z p.1 p.2}
  let read : S → X × M := fun p => (p.val.1, encode p.val.1 p.val.2)
  let value : S → Option Y := fun p => answer g z p.val.1 p.val.2
  have hf : FactorsThrough value read := by
    rintro ⟨⟨j, v⟩, hv⟩ ⟨⟨k, w⟩, hw⟩ e
    change (j, encode j v) = (k, encode k w) at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    exact h j v w hv hw e'
  obtain ⟨dec, hdec⟩ := (factorsThrough_iff value).mp hf
  exact ⟨fun j m => dec (j, m), fun j v hv => (congrFun hdec ⟨(j,v),hv⟩).symm⟩

/-- A bit computed after deletion distinguishes singleton queries from all others. -/
private theorem informed_bit (h : Caps g) (z : X → Y) :
    Recovers g z (fun j v => decide ((after g j v).card = 1)) := by
  refine decoder_of_equal_messages _ fun j v w hv hw he => ?_
  exact same_answer_on_singletons h hv hw (by simpa only [decide_eq_decide] using he)

private theorem singleton_before_of_large_palette (h : Caps g)
    (hpal : 3 < (palette g).card) {j : X} {v r : Y} (hu : UniqueColor g z j v r) :
    (fiber g (g j)).card = 1 ∧ (fiber g v).card = 1 := by
  obtain ⟨hs, _, _, hvz, hvr, _, hall⟩ := unique_color_shape h hu
  have hj : g j ≠ v ∧ g j ≠ z j ∧ g j ≠ r := by
    have hsub : ¬ (g j = v ∨ g j = z j ∨ g j = r) := by
      intro he
      have hs' : palette g ⊆ ({v,z j,r} : Finset Y) := by
        intro d hd
        obtain ⟨x, _, rfl⟩ := mem_image.mp hd
        by_cases heq : x = j
        · simpa only [heq, mem_insert, mem_singleton] using he
        · simpa only [mem_insert, mem_singleton] using hall x heq
      exact (not_le_of_gt hpal) ((card_le_card hs').trans card_le_three)
    simpa [not_or] using hsub
  have hf : fiber g (g j) = {j} := by
    ext x
    simp only [fiber, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun he => ?_, fun e => congrArg g e⟩
    by_contra hne
    have hh := hall x hne
    rw [he] at hh
    exact hh.elim hj.1 (fun h' => h'.elim hj.2.1 hj.2.2)
  have hnot : j ∉ fiber g v := by simp [fiber, hj.1]
  rw [show after g j v = fiber g v from erase_eq_of_notMem hnot] at hs
  exact ⟨by rw [hf,card_singleton], hs⟩

/-- When more than three colors occur, one bit sent before the deletion suffices.
Every uniquely answered case deletes a singleton of the original coloring. -/
private theorem original_singleton_bit (h : Caps g) (hpal : 3 < (palette g).card) (z : X → Y) :
    (∀ j v r, UniqueColor g z j v r → (fiber g (g j)).card = 1 ∧ (fiber g v).card = 1) ∧
    Recovers g z (fun _ v => decide ((fiber g v).card = 1)) := by
  refine ⟨fun _ _ _ hu => singleton_before_of_large_palette h hpal hu, ?_⟩
  refine decoder_of_equal_messages _ fun j v w hv hw he => ?_
  have heq : (fiber g v).card = 1 ↔ (fiber g w).card = 1 := by
    simpa only [decide_eq_decide] using he
  have transfer (d e r : Y) (hu : UniqueColor g z j d r) (hlegal : Legal g z j e)
      (he' : (fiber g d).card = 1 ↔ (fiber g e).card = 1) : e = d := by
    have h1 := (singleton_before_of_large_palette h hpal hu).2
    have h2 := he'.mp h1
    obtain ⟨x, hx, hxe⟩ := legal_occurs hlegal
    have hrow := (unique_color_shape h hu).2.2.2.2.2.2 x hx
    have hle : (after g j e).card ≤ (fiber g e).card := card_le_card (erase_subset _ _)
    obtain ⟨_, hz, hr, _, _, _, _⟩ := unique_color_shape h hu
    rcases hrow with hd | hz' | hr'
    · exact hxe.symm.trans hd
    · have hez := hxe.symm.trans hz'
      rw [hez] at hle h2
      omega
    · have her := hxe.symm.trans hr'
      rw [her] at hle h2
      omega
  cases hx : answer g z j v with
  | some r =>
    have he' := transfer v w r (answer_eq_some.mp hx) hw heq
    rw [he']
    exact hx.symm
  | none =>
    cases hy : answer g z j w with
    | none => rfl
    | some r =>
      have he' := transfer w v r (answer_eq_some.mp hy) hv heq.symm
      rw [he'] at hx
      exact hx.symm.trans hy


/-- A summary sent before the deleted position is known can always use three messages. -/
private theorem three_messages (h : Caps g) (z : X → Y) :
    ∃ encode : Y → Fin 3, Recovers g z (fun _ v => encode v) := by
  classical
  by_cases hp : 3 < (palette g).card
  · let liftBit : Bool → Fin 3 := fun b => if b then 1 else 0
    have hinj : Injective liftBit := by
      intro b c e
      cases b <;> cases c <;> simp_all [liftBit]
    let encode : Y → Fin 3 := fun v => liftBit (decide ((fiber g v).card = 1))
    obtain ⟨dec, hd⟩ := (original_singleton_bit h hp z).2
    refine ⟨encode, decoder_of_equal_messages _ fun j v w hv hw he => ?_⟩
    have he' : decide ((fiber g v).card = 1) = decide ((fiber g w).card = 1) := hinj he
    exact (hd j v hv).symm.trans ((congrArg (dec j) he').trans (hd j w hw))
  · have hP : Fintype.card ↥(palette g) ≤ 3 := by
      simpa only [Fintype.card_coe] using Nat.le_of_not_gt hp
    let emb : ↥(palette g) → Fin 3 := fun a => Fin.castLE hP (Fintype.equivFin _ a)
    have hi : Injective emb := (Fin.castLE_injective hP).comp (Fintype.equivFin _).injective
    let encode : Y → Fin 3 := fun v => if hmem : v ∈ palette g then emb ⟨v, hmem⟩ else 0
    refine ⟨encode, decoder_of_equal_messages _ fun j v w hv hw he => ?_⟩
    have hmem (c : Y) (hc : Legal g z j c) : c ∈ palette g := by
      obtain ⟨t, _, ht⟩ := legal_occurs hc
      exact mem_image.mpr ⟨t, mem_univ _, ht⟩
    change encode v = encode w at he
    simp only [encode, dite_eq_left (hmem v hv), dite_eq_left (hmem w hw)] at he
    have eq := congrArg Subtype.val (hi he)
    have evw : v = w := by simpa using eq
    subst w
    rfl

private theorem no_unique_at_five (h : Caps g) (hn : Fintype.card X = 5)
    (j : X) (v r : Y) : ¬ UniqueColor g z j v r := by
  intro hu
  have ha := (unique_color_shape h hu).2.1
  have hs : (after g j (z j)).card ≤ (fiber g (z j)).card := card_le_card (erase_subset _ _)
  have hb := h.1 (z j)
  omega

/-- At cardinality five all legal answers are ambiguous. -/
private theorem one_message_at_five (h : Caps g) (hn : Fintype.card X = 5) (z : X → Y) :
    ∀ j v, answer g z j v = none := by
  intro j v
  cases e : answer g z j v with
  | none => rfl
  | some r => exact (no_unique_at_five h hn j v r (answer_eq_some.mp e)).elim

/-- A budget when the encoder may use the deleted position. -/
def AfterBudget (g z : X → Y) (m : ℕ) : Prop :=
  ∃ encode : X → Y → Fin m, Recovers g z encode

/-- A budget when the encoder must send its message before seeing the deletion. -/
def BeforeBudget (g z : X → Y) (m : ℕ) : Prop :=
  ∃ encode : Y → Fin m, Recovers g z (fun _ v => encode v)

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem lift_messages {V M : Type*} {e : X → Y → V} (h : Recovers g z e)
    (lift : V → M) (hi : Injective lift) : Recovers g z (fun j v => lift (e j v)) := by
  obtain ⟨decode, hd⟩ := h
  refine decoder_of_equal_messages _ fun j v w hv hw he => ?_
  have he' := congrArg (decode j) (hi he)
  rw [hd j v hv, hd j w hw] at he'
  exact he'

/-- The one-bit and three-message constructions into arbitrary sufficient finite budgets. -/
private theorem sufficient_budgets (h : Caps g) (z : X → Y) (m : ℕ) :
    (2 ≤ m → AfterBudget g z m) ∧ (3 ≤ m → BeforeBudget g z m) := by
  constructor
  · intro hm
    let emb : Bool → Fin m := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi : Injective emb := by
      intro b c e
      cases b <;> cases c <;> simp_all [emb]
    exact ⟨_, lift_messages (informed_bit h z) emb hi⟩
  · intro hm
    obtain ⟨enc, henc⟩ := three_messages h z
    exact ⟨(Fin.castLE hm) ∘ enc, lift_messages henc (Fin.castLE hm) (Fin.castLE_injective hm)⟩

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem no_zero_budget [Nonempty X] (z : X → Y) :
    ¬ AfterBudget g z 0 ∧ ¬ BeforeBudget g z 0 := by
  obtain ⟨j⟩ := ‹Nonempty X›
  refine ⟨?_, ?_⟩
  · rintro ⟨enc, _⟩
    exact Fin.elim0 (enc j (g j))
  · rintro ⟨enc, _⟩
    exact Fin.elim0 (enc (g j))

/-- A finite budget of two suffices when the encoder knows the deletion, and
three suffice before it does. In a uniquely answered case the post-deletion
queried color is singleton. With more than three original colors, the original
singleton bit already works before the deletion. -/
theorem summary_budgets (h : Caps g) (z : X → Y) (k : ℕ) :
    (2 ≤ k → AfterBudget g z k) ∧ (3 ≤ k → BeforeBudget g z k) ∧
    Recovers g z (fun j v => decide ((after g j v).card = 1)) ∧
    (∀ j v r, UniqueColor g z j v r →
      (after g j v).card = 1 ∧ 2 ≤ (after g j (z j)).card ∧ 2 ≤ (after g j r).card ∧
      v ≠ z j ∧ v ≠ r ∧ z j ≠ r ∧ ∀ x, x ≠ j → g x = v ∨ g x = z j ∨ g x = r) ∧
    (3 < (palette g).card →
      (∀ j v r, UniqueColor g z j v r →
        (fiber g (g j)).card = 1 ∧ (fiber g v).card = 1) ∧
      Recovers g z (fun _ v => decide ((fiber g v).card = 1))) :=
  ⟨(sufficient_budgets h z k).1, (sufficient_budgets h z k).2,
    informed_bit h z, fun _ _ _ hu => unique_color_shape h hu, fun hp => original_singleton_bit h hp z⟩

/-- At size five every legal pair has an ambiguous answer. Each timing model has
exactly the budgets containing at least one message. -/
theorem small_budgets (hn : Fintype.card X = 5) (h : ∀ v, (fiber g v).card ≤ 1)
    (z : X → Y) (k : ℕ) :
    (∀ j v, answer g z j v = none) ∧
    (AfterBudget g z k ↔ 1 ≤ k) ∧ (BeforeBudget g z k ↔ 1 ≤ k) := by
  have nonempty : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  have caps : Caps g := by
    refine ⟨fun v => by have := h v; omega, fun v r _ => ?_⟩
    have hUnion := card_union_le (fiber g v) (fiber g r)
    have hv := h v
    have hr := h r
    omega
  have ha := one_message_at_five caps hn z
  have hz := @no_zero_budget X Y g nonempty z
  refine ⟨ha, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hk
    by_contra! he
    have he' : k = 0 := by omega
    exact hz.1 (he' ▸ hk)
  · intro hk
    exact ⟨fun _ _ => ⟨0, hk⟩, fun _ _ => none, fun j v _ => (ha j v).symm⟩
  · intro hk
    by_contra! he
    have he' : k = 0 := by omega
    exact hz.2 (he' ▸ hk)
  · intro hk
    exact ⟨fun _ => ⟨0, hk⟩, fun _ _ => none, fun j v _ => (ha j v).symm⟩

/-- The sharpness family has n = m+6 and three color classes of sizes m+2, 2 and 2. -/
abbrev SharpRows (m : ℕ) := Fin (m + 2) ⊕ (Bool × Bool)

private def sharpColor {m : ℕ} : SharpRows m → Option Bool
  | .inl _ => none
  | .inr (b, _) => some b

private def sharpForbidden {m : ℕ} (_ : SharpRows m) : Option Bool := none

private theorem sharp_counts (m : ℕ) (v : Option Bool) :
    (fiber (sharpColor (m := m)) v).card =
      match v with | none => m+2 | some _ => 2 := by
  cases v with
  | none =>
    let e : Fin (m+2) ↪ SharpRows m := ⟨Sum.inl, Sum.inl_injective⟩
    have hs : fiber (sharpColor (m := m)) none = univ.map e := by
      ext x
      simp only [fiber, mem_filter, mem_univ, true_and, mem_map, e, Function.Embedding.coeFn_mk]
      rcases x with x | ⟨b,c⟩ <;> simp [sharpColor]
    simp [hs]
  | some b =>
    let e : Bool ↪ SharpRows m := ⟨fun c => Sum.inr (b,c),
      fun _ _ h => (Prod.mk.inj (Sum.inr_injective h)).2⟩
    have hs : fiber (sharpColor (m := m)) (some b) = univ.map e := by
      ext x
      simp only [fiber, mem_filter, mem_univ, true_and, mem_map]
      rcases x with x | ⟨c,t⟩
      · simp [sharpColor]
      · change some c = some b ↔ ∃ a : Bool, (Sum.inr (b,a) : SharpRows m) = .inr (c,t)
        simp [eq_comm]
    simp [hs]

private theorem sharp_caps (m : ℕ) : Caps (sharpColor (m := m)) := by
  have hn : Fintype.card (SharpRows m) = m + 6 := by
    simp [SharpRows, Fintype.card_sum, Fintype.card_prod]
  refine ⟨fun v => ?_, fun v r hvr => ?_⟩
  · rw [sharp_counts, hn]
    cases v <;> simp
  · have hu := card_union_le (fiber (sharpColor (m := m)) v) (fiber sharpColor r)
    rw [sharp_counts, sharp_counts] at hu
    rw [hn]
    cases v <;> cases r <;> simp_all <;> omega

private def deletion {m : ℕ} (b : Bool) : SharpRows m := .inr (b,false)

private theorem sharp_unique (m : ℕ) (b : Bool) :
    UniqueColor sharpColor sharpForbidden (deletion (m := m) b) (some b) (some (!b)) := by
  constructor
  · refine ⟨Sum.inr (!b, false), ?_, ?_, Sum.inr (b,true), ?_, ?_, ?_⟩ <;>
      cases b <;> simp [deletion, sharpColor, sharpForbidden]
  · intro k hk
    rcases k with k | ⟨c,i⟩
    · exact (hk.2.1 rfl).elim
    · obtain ⟨hne, _, t, ht, htk, hg⟩ := hk
      rcases t with t | ⟨d,s⟩
      · simp [sharpColor] at hg
      · cases b <;> cases c <;> cases i <;> cases d <;> cases s <;>
          simp_all [deletion, sharpColor]

private theorem sharp_none (m : ℕ) (b : Bool) :
    Legal sharpColor sharpForbidden (deletion (m := m) b) none ∧
    answer sharpColor sharpForbidden (deletion (m := m) b) none = none := by
  have h₁ : Possible sharpColor sharpForbidden (deletion (m := m) b) none
      (.inr (b,true)) := by
    refine ⟨?_, by simp [sharpColor, sharpForbidden], .inl ⟨0, by omega⟩, ?_, ?_, rfl⟩ <;> simp [deletion]
  have h₂ : Possible sharpColor sharpForbidden (deletion (m := m) b) none
      (.inr (!b,false)) := by
    refine ⟨?_, by simp [sharpColor, sharpForbidden], .inl ⟨0, by omega⟩, ?_, ?_, rfl⟩ <;>
      cases b <;> simp [deletion]
  refine ⟨⟨_,h₁⟩, ?_⟩
  cases e : answer sharpColor sharpForbidden (deletion (m := m) b) none with
  | none => rfl
  | some r =>
    have h := answer_eq_some.mp e
    have hne : (some b : Option Bool) ≠ some (!b) := by cases b <;> decide
    exact (hne ((h.2 _ h₁).trans (h.2 _ h₂).symm)).elim

private theorem sharp_other (m : ℕ) (b : Bool) :
    Legal sharpColor sharpForbidden (deletion (m := m) b) (some (!b)) ∧
    answer sharpColor sharpForbidden (deletion (m := m) b) (some (!b)) = none := by
  have h₁ : Possible sharpColor sharpForbidden (deletion (m := m) b) (some (!b))
      (.inr (b,true)) := by
    refine ⟨?_, ?_, .inr (!b,true), ?_, ?_, rfl⟩ <;>
      cases b <;> simp [sharpColor, sharpForbidden, deletion]
  have h₂ : Possible sharpColor sharpForbidden (deletion (m := m) b) (some (!b))
      (.inr (!b,false)) := by
    refine ⟨?_, ?_, .inr (!b,true), ?_, ?_, rfl⟩ <;>
      cases b <;> simp [sharpColor, sharpForbidden, deletion]
  refine ⟨⟨_,h₁⟩, ?_⟩
  cases e : answer sharpColor sharpForbidden (deletion (m := m) b) (some (!b)) with
  | none => rfl
  | some r =>
    have h := answer_eq_some.mp e
    have hne : (some b : Option Bool) ≠ some (!b) := by cases b <;> decide
    exact (hne ((h.2 _ h₁).trans (h.2 _ h₂).symm)).elim

/-- At every size at least six the two timing-dependent message bounds are sharp. -/
theorem sharp_budgets (m : ℕ) :
    Fintype.card (SharpRows m) = m + 6 ∧
    ∃ g z : SharpRows m → Option Bool, Caps g ∧
      ∀ k, (AfterBudget g z k ↔ 2 ≤ k) ∧ (BeforeBudget g z k ↔ 3 ≤ k) := by
  refine ⟨by simp [SharpRows, Fintype.card_sum, Fintype.card_prod],
    sharpColor, sharpForbidden, sharp_caps m, fun k => ⟨⟨?_, (sufficient_budgets (sharp_caps m) _ k).1⟩,
      ⟨?_, (sufficient_budgets (sharp_caps m) _ k).2⟩⟩⟩
  · rintro ⟨enc, dec, hdec⟩
    let E : Bool → Fin k := fun b => enc (deletion false) (if b then some false else none)
    have hc := sharp_unique m false
    have hn := sharp_none m false
    have hinj : Injective E := by
      intro b c h
      cases b <;> cases c <;> try rfl
      · have h' := congrArg (dec (deletion false)) h
        change dec (deletion false) (enc (deletion false) none) =
          dec (deletion false) (enc (deletion false) (some false)) at h'
        rw [hdec _ _ hn.1, hdec _ _ hc.1, hn.2, answer_eq_some.mpr hc] at h'
        contradiction
      · have h' := congrArg (dec (deletion false)) h.symm
        change dec (deletion false) (enc (deletion false) none) =
          dec (deletion false) (enc (deletion false) (some false)) at h'
        rw [hdec _ _ hn.1, hdec _ _ hc.1, hn.2, answer_eq_some.mpr hc] at h'
        contradiction
    simpa using Fintype.card_le_of_injective E hinj
  · rintro ⟨enc, dec, hdec⟩
    have hspecial (b : Bool) : ∀ v, v = none ∨ v = some (!b) →
        enc (some b) ≠ enc v := by
      intro v hv he
      have hc := sharp_unique m b
      have hn : Legal sharpColor sharpForbidden (deletion (m := m) b) v ∧
          answer sharpColor sharpForbidden (deletion (m := m) b) v = none := by
        rcases hv with rfl | rfl
        · exact sharp_none m b
        · exact sharp_other m b
      have he' := congrArg (dec (deletion b)) he
      rw [hdec _ _ hc.1, hdec _ _ hn.1, answer_eq_some.mpr hc, hn.2] at he'
      contradiction
    have hinj : Injective enc := by
      intro x y he
      rcases x with _ | b <;> rcases y with _ | c
      · rfl
      · exact (hspecial c none (Or.inl rfl) he.symm).elim
      · exact (hspecial b none (Or.inl rfl) he).elim
      · by_contra hne
        have hn : c = !b := by cases b <;> cases c <;> simp_all
        exact hspecial b (some c) (Or.inr (congrArg some hn)) he
    simpa using Fintype.card_le_of_injective enc hinj

end D5.S3.ConceptDynamics.Restoration.ColorDeletionSummary
