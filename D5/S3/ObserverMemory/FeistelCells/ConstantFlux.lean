/- GID: D5/S3/ObserverMemory/FeistelCells/ConstantFlux
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/ConstantFlux
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Under a constant flux the record classes are code exchanges on ambiguous axes. -/

import D5.S3.ObserverMemory.FeistelCells.Indistinguishability
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Constant flux: the classes of states with the same record

Under one constant flux `E` the ring cell is a controlled system with a single input letter. Two
states have the same record when `controlledBehavior` of that system agrees on them, that is, when
their outputs agree at all times. `ambiguousAxes E s` is the set of axes on which the orbit of `s`
hides the code.

* `sameRecord_iff`: the states with the record of `s` arise by exchanging the code `2` and one
  cyclic code on ambiguous axes.
* `ncard_sameRecord`: the class of `s` has `2 ^ |A|` states, where `A` is the set of its ambiguous
  axes.
* `ambiguousAt_iff`: ambiguity of an axis is a property of the public orbit alone.
* `sameRecord_classes`: `B ↦ exchange E s B` is a bijection from the subsets of the ambiguous axes
  onto the class of `s`; states of one class have the same ambiguous axes; ambiguous axes are never
  cyclically adjacent; the minimal controlled completion has as many states as there are states
  carrying the code `2` on every ambiguous axis.
* `exists_commuting_iff`: a map other than the identity that preserves `(p, n)` and commutes with
  the tick exists exactly if two different states have the same record.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.ConstantFlux

open D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open D5.S3.ObserverMemory.FeistelCells.Indistinguishability

section Constant

variable {d : ℕ}

/-- The states `s`, `s'` have the same record under the constant flux `E`: the controlled system
with the single letter `E` gives them the same readout after every word. -/
def SameRecord (E : Bits d) (s s' : State d) : Prop :=
  controlledBehavior (fun (_ : Unit) => ringTick E) output s =
    controlledBehavior (fun (_ : Unit) => ringTick E) output s'

private lemma runWord_const (E : Bits d) (w : List Unit) (s : State d) :
    runWord (fun (_ : Unit) => ringTick E) w s = (ringTick E)^[w.length] s := by
  induction w generalizing s with
  | nil => rfl
  | cons _ w ih => rw [runWord, ih, List.length_cons, Function.iterate_succ_apply]

private lemma sameRecord_iff_iterate (E : Bits d) (s s' : State d) :
    SameRecord E s s' ↔ ∀ t : ℕ, output ((ringTick E)^[t] s) = output ((ringTick E)^[t] s') := by
  constructor
  · intro h t
    have h1 := congrFun h (List.replicate t ())
    simpa [controlledBehavior, runWord_const] using h1
  · intro h
    funext w
    simp only [controlledBehavior, runWord_const]
    exact h _

/-- Axis `k` of the state `s` is ambiguous with phase `a` under the constant flux `E`: the next axis
follows `wave a`, the one after it is `0` at the times `t ≡ a - 1 (mod 3)`, and the code on `k` is
`2` or the cyclic code `cyc a`. -/
structure AmbiguousAt (E : Bits d) (s : State d) (k : ZMod d) (a : ZMod 3) : Prop where
  next_eq : ∀ t : ℕ, ((ringTick E)^[t] s).2.1 (k + 1) = wave a t
  second_eq : ∀ t : ℕ, (t : ZMod 3) = a - 1 → ((ringTick E)^[t] s).2.1 (k + 2) = 0
  code : s.2.2 k = 2 ∨ s.2.2 k = cyc a

/-- The ambiguous axes of a state under a constant flux. -/
def ambiguousAxes (E : Bits d) (s : State d) : Set (ZMod d) := {k | ∃ a, AmbiguousAt E s k a}

private lemma iter_private (E : Bits d) (s : State d) (t : ℕ) (k : ZMod d) :
    ((ringTick E)^[t] s).2.2 k = rot^[t] (s.2.2 k) :=
  code_orbits.2.2.2.2 d E s t k

private lemma iter_previous (E : Bits d) (s : State d) (t : ℕ) :
    ((ringTick E)^[t + 1] s).1 = ((ringTick E)^[t] s).2.1 := by
  rw [Function.iterate_succ_apply']; rfl

private lemma iter_position (E : Bits d) (s : State d) (t : ℕ) (k : ZMod d) :
    ((ringTick E)^[t + 1] s).2.1 k = ((ringTick E)^[t] s).1 k +
      gate (rot^[t] (s.2.2 k)) (((ringTick E)^[t] s).2.1 (k + 1))
        (((ringTick E)^[t] s).2.1 (k + 2)) + E k := by
  rw [Function.iterate_succ_apply', ← iter_private E]; rfl

private lemma gate_cyc_iff : ∀ a τ : ZMod 3, ∀ y z : ZMod 2,
    y = gate (cyc (a - τ)) y z ↔ y = wave a τ ∧ (τ = a - 1 → z = 0) := by decide

private lemma sameRecord_iff_readings (E : Bits d) (s s' : State d) :
    SameRecord E s s' ↔ output s = output s' ∧ ∀ (k : ZMod d) (t : ℕ),
      gate (rot^[t] (s.2.2 k)) (((ringTick E)^[t] s).2.1 (k + 1))
        (((ringTick E)^[t] s).2.1 (k + 2)) =
      gate (rot^[t] (s'.2.2 k)) (((ringTick E)^[t] s).2.1 (k + 1))
        (((ringTick E)^[t] s).2.1 (k + 2)) := by
  rw [sameRecord_iff_iterate]
  constructor
  · intro h
    refine ⟨h 0, fun k t => ?_⟩
    have h1 := congrFun ((Prod.ext_iff.1 (h (t + 1))).2) k
    have h2 : ((ringTick E)^[t] s).1 = ((ringTick E)^[t] s').1 := (Prod.ext_iff.1 (h t)).1
    have h3 : ((ringTick E)^[t] s).2.1 = ((ringTick E)^[t] s').2.1 := (Prod.ext_iff.1 (h t)).2
    simp only [output] at h1
    rw [iter_position, iter_position, ← h2, ← h3] at h1
    simpa using h1
  · rintro ⟨h0, h⟩ t
    induction t with
    | zero => exact h0
    | succ t ih =>
      have h2 : ((ringTick E)^[t] s).1 = ((ringTick E)^[t] s').1 := (Prod.ext_iff.1 ih).1
      have h3 : ((ringTick E)^[t] s).2.1 = ((ringTick E)^[t] s').2.1 := (Prod.ext_iff.1 ih).2
      refine Prod.ext ?_ ?_
      · simp only [output]
        rw [iter_previous, iter_previous, h3]
      · funext k
        simp only [output]
        rw [iter_position, iter_position, ← h2, ← h3, h k t]

/-- **States with the same record.** Under constant flux, `s'` has the output of `s` forever exactly
if `(p, n)` agree and on every axis the codes agree, or the axis is ambiguous for `s` with some
phase `a` and the codes are `2` and `cyc a`. -/
theorem sameRecord_iff (E : Bits d) (s s' : State d) :
    SameRecord E s s' ↔ output s = output s' ∧ ∀ k, s'.2.2 k = s.2.2 k ∨
      ∃ a, AmbiguousAt E s k a ∧
        (s.2.2 k = 2 ∧ s'.2.2 k = cyc a ∨ s.2.2 k = cyc a ∧ s'.2.2 k = 2) := by
  rw [sameRecord_iff_readings]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  by_cases hk : s'.2.2 k = s.2.2 k
  · simp [hk]
  have h := two_wave_iff (W := Set.univ) (fun _ _ => Set.mem_univ _)
    (fun t => ((ringTick E)^[t] s).2.1 (k + 1)) (fun t => ((ringTick E)^[t] s).2.1 (k + 2))
    (Ne.symm hk)
  simp only [Set.mem_univ, true_imp_iff] at h
  rw [h]
  constructor
  · rintro ⟨a, h1, h2, h3⟩
    exact Or.inr ⟨a, ⟨h1, h2, h3.imp And.left And.left⟩, h3⟩
  · rintro (h1 | ⟨a, h1, h2⟩)
    · exact absurd h1 hk
    · exact ⟨a, h1.next_eq, h1.second_eq, h2⟩

private lemma cyc_ne_two : ∀ a : ZMod 3, cyc a ≠ 2 := code_orbits.2.2.2.1

private lemma gate_cyc_other : ∀ a b : ZMod 3, b ≠ a → ∃ i : Fin 3, ∀ z : ZMod 2,
    gate (cyc (b - (i.val : ZMod 3))) (wave a (i.val : ZMod 3)) z ≠ wave a (i.val : ZMod 3) := by
  decide

/-- **Ambiguity is visible in the public orbit.** Given the two conditions on the next two axes, the
code on axis `k` is `2` or `cyc a` exactly if the bit `k` of the public orbit satisfies
`n (t + 1) + n (t - 1) = wave a t + E k` at all times. -/
private theorem code_iff_recursion (E : Bits d) (s : State d) (k : ZMod d) (a : ZMod 3)
    (h1 : ∀ t : ℕ, ((ringTick E)^[t] s).2.1 (k + 1) = wave a t)
    (h2 : ∀ t : ℕ, (t : ZMod 3) = a - 1 → ((ringTick E)^[t] s).2.1 (k + 2) = 0) :
    (s.2.2 k = 2 ∨ s.2.2 k = cyc a) ↔
      ∀ t : ℕ, ((ringTick E)^[t + 1] s).2.1 k + ((ringTick E)^[t] s).1 k = wave a t + E k := by
  have key : ∀ x g e w : ZMod 2, x + g + e + x = w + e ↔ g = w := by decide
  have h : (∀ t : ℕ, ((ringTick E)^[t + 1] s).2.1 k + ((ringTick E)^[t] s).1 k =
      wave a t + E k) ↔
      ∀ t : ℕ, gate (rot^[t] (s.2.2 k)) (wave a t) (((ringTick E)^[t] s).2.1 (k + 2)) =
        wave a t := by
    refine forall_congr' fun t => ?_
    rw [iter_position, h1, key]
  rw [h]
  constructor
  · rintro (h3 | h3) t
    · rw [h3, code_orbits.1,
      show ∀ y z : ZMod 2, gate 2 y z = y from fun _ _ => rfl]
    · rw [h3, code_orbits.2.1]
      exact ((gate_cyc_iff a t (wave a t) _).2 ⟨rfl, h2 t⟩).symm
  · intro h4
    rcases code_orbits.2.2.1 (s.2.2 k) with h5 | ⟨b, h5⟩
    · exact Or.inl h5
    · by_cases hb : b = a
      · exact Or.inr (hb ▸ h5)
      · obtain ⟨i, hi⟩ := gate_cyc_other a b hb
        have h6 := h4 i.val
        rw [h5, code_orbits.2.1] at h6
        exact absurd h6 (hi _)

private lemma ambiguousAt_congr {E : Bits d} {s s' : State d} (h : SameRecord E s s')
    {k : ZMod d} {a : ZMod 3} (hs : AmbiguousAt E s k a) : AmbiguousAt E s' k a := by
  have h := (sameRecord_iff_iterate E s s').1 h
  have hn : ∀ t, ((ringTick E)^[t] s').2.1 = ((ringTick E)^[t] s).2.1 :=
    fun t => ((Prod.ext_iff.1 (h t)).2).symm
  have hp : ∀ t, ((ringTick E)^[t] s').1 = ((ringTick E)^[t] s).1 :=
    fun t => ((Prod.ext_iff.1 (h t)).1).symm
  have h1 : ∀ t : ℕ, ((ringTick E)^[t] s').2.1 (k + 1) = wave a t := fun t => by
    rw [hn]; exact hs.next_eq t
  have h2 : ∀ t : ℕ, (t : ZMod 3) = a - 1 → ((ringTick E)^[t] s').2.1 (k + 2) = 0 :=
    fun t ht => by rw [hn]; exact hs.second_eq t ht
  refine ⟨h1, h2, (code_iff_recursion E s' k a h1 h2).2 fun t => ?_⟩
  rw [hn, hp]
  exact (code_iff_recursion E s k a hs.next_eq hs.second_eq).1 hs.code t

/-- States with the same record have the same ambiguous axes. -/
private theorem SameRecord.ambiguousAxes_eq {E : Bits d} {s s' : State d} (h : SameRecord E s s') :
    ambiguousAxes E s = ambiguousAxes E s' := by
  ext k
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ambiguousAt_congr h ha⟩,
    fun ⟨a, ha⟩ => ⟨a, ambiguousAt_congr h.symm ha⟩⟩

/-- Ambiguous axes are not cyclically adjacent. -/
private theorem ambiguousAxes_not_adjacent {E : Bits d} {s : State d} {k : ZMod d}
    (hk : k ∈ ambiguousAxes E s) : k + 1 ∉ ambiguousAxes E s := by
  rintro ⟨a', ha'⟩
  obtain ⟨a, ha⟩ := hk
  have h1 := (code_iff_recursion E s (k + 1) a' ha'.next_eq ha'.second_eq).1 ha'.code
  have h2 : ∀ t : ℕ, wave a ((t + 2 : ℕ) : ZMod 3) + wave a (t : ZMod 3) =
      wave a' ((t + 1 : ℕ) : ZMod 3) + E (k + 1) := by
    intro t
    have h3 := h1 (t + 1)
    rw [iter_previous, ha.next_eq, ha.next_eq] at h3
    exact h3
  have h4 : ∀ t : ℕ, (t : ZMod 3) = a - 1 → wave a' (t : ZMod 3) = 0 := by
    intro t ht
    have h5 := ha.second_eq t ht
    rw [← ha'.next_eq t, show k + 1 + 1 = k + 2 by ring]
    exact h5
  have key : ∀ (a a' : ZMod 3) (e : ZMod 2),
      (∀ i : Fin 3, ((i.val : ℕ) : ZMod 3) = a - 1 → wave a' ((i.val : ℕ) : ZMod 3) = 0) →
      (∀ i : Fin 3, wave a ((i.val + 2 : ℕ) : ZMod 3) + wave a ((i.val : ℕ) : ZMod 3) =
        wave a' ((i.val + 1 : ℕ) : ZMod 3) + e) → False := by decide
  exact key a a' (E (k + 1)) (fun i => h4 i.val) fun i => h2 i.val

/-- The phase read off from the first two positions of the next axis. -/
def phase (E : Bits d) (s : State d) (k : ZMod d) : ZMod 3 :=
  if s.2.1 (k + 1) = 0 then 0 else if (ringTick E s).2.1 (k + 1) = 0 then 1 else 2

private lemma AmbiguousAt.phase_eq {E : Bits d} {s : State d} {k : ZMod d} {a : ZMod 3}
    (h : AmbiguousAt E s k a) : phase E s k = a := by
  have h0 : s.2.1 (k + 1) = wave a 0 := by simpa using h.next_eq 0
  have h1 : (ringTick E s).2.1 (k + 1) = wave a 1 := by simpa using h.next_eq 1
  have key : ∀ a : ZMod 3, (if wave a 0 = 0 then 0 else if wave a 1 = 0 then 1 else 2 : ZMod 3) =
      a := by decide
  rw [phase, h0, h1]
  exact key a

open Classical in
/-- Exchange the code `2` and the cyclic code of the phase on the axes of `B`. -/
noncomputable def exchange (E : Bits d) (s : State d) (B : Set (ZMod d)) : State d :=
  (s.1, s.2.1, fun k =>
    if k ∈ B then (if s.2.2 k = 2 then cyc (phase E s k) else 2) else s.2.2 k)

private lemma exchange_code_ne {E : Bits d} {s : State d} {B : Set (ZMod d)} {k : ZMod d}
    (hk : k ∈ B) : (exchange E s B).2.2 k ≠ s.2.2 k := by
  simp only [exchange, ite_eq_left hk]
  split_ifs with h
  · rw [h]; exact cyc_ne_two _
  · exact Ne.symm h

private lemma exchange_code_eq {E : Bits d} {s : State d} {B : Set (ZMod d)} {k : ZMod d}
    (hk : k ∉ B) : (exchange E s B).2.2 k = s.2.2 k := by
  simp only [exchange, ite_eq_right hk]

private lemma sameRecord_exchange (E : Bits d) (s : State d) {B : Set (ZMod d)}
    (hB : B ⊆ ambiguousAxes E s) : SameRecord E s (exchange E s B) := by
  refine (sameRecord_iff E s _).2 ⟨rfl, fun k => ?_⟩
  by_cases hk : k ∈ B
  · obtain ⟨a, ha⟩ := hB hk
    refine Or.inr ⟨a, ha, ?_⟩
    simp only [exchange, ite_eq_left hk, ha.phase_eq]
    rcases ha.code with h | h
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right (h ▸ cyc_ne_two a)⟩
  · exact Or.inl (exchange_code_eq hk)

/-- **The class of a state.** `B ↦ exchange E s B` is a bijection from the subsets of the ambiguous
axes of `s` onto the states with the same record as `s`. -/
private theorem bijOn_exchange (E : Bits d) (s : State d) :
    Set.BijOn (exchange E s) (𝒫 ambiguousAxes E s) {s' | SameRecord E s s'} := by
  refine ⟨fun B hB => sameRecord_exchange E s hB, ?_, ?_⟩
  · intro B _ B' _ h
    have key : ∀ C : Set (ZMod d), C = {k | (exchange E s C).2.2 k ≠ s.2.2 k} := by
      intro C
      ext k
      exact ⟨exchange_code_ne, fun hk => by_contra fun hC => hk (exchange_code_eq hC)⟩
    rw [key B, key B', h]
  · intro s' hs'
    obtain ⟨h0, h1⟩ := (sameRecord_iff E s s').1 hs'
    refine ⟨{k | s'.2.2 k ≠ s.2.2 k}, ?_, ?_⟩
    · intro k hk
      obtain ⟨a, ha, -⟩ := (h1 k).resolve_left hk
      exact ⟨a, ha⟩
    · refine Prod.ext ((Prod.ext_iff.1 h0).1) (Prod.ext ((Prod.ext_iff.1 h0).2) ?_)
      funext k
      by_cases hk : s'.2.2 k = s.2.2 k
      · rw [exchange_code_eq (by simpa using hk), hk]
      · obtain ⟨a, ha, h2⟩ := (h1 k).resolve_left hk
        have hk' : k ∈ {k | s'.2.2 k ≠ s.2.2 k} := hk
        simp only [exchange, ite_eq_left hk', ha.phase_eq]
        rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · rw [ite_eq_left h3, h4]
        · rw [ite_eq_right (h3 ▸ cyc_ne_two a), h4]

/-- **The size of a class.** On a ring of `d ≥ 1` axes the class of `s` under a constant flux has
`2 ^ |A|` states, where `A` is the set of ambiguous axes of `s`. -/
theorem ncard_sameRecord [NeZero d] (E : Bits d) (s : State d) :
    {s' | SameRecord E s s'}.ncard = 2 ^ (ambiguousAxes E s).ncard := by
  rw [← (bijOn_exchange E s).image_eq, (bijOn_exchange E s).injOn.ncard_image,
    Set.ncard_powerset]

/-- The number of behaviours: each class contains exactly one state whose code is `2` on every
ambiguous axis. -/
private theorem card_completion (E : Bits d) :
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) =
      {s : State d | ∀ k ∈ ambiguousAxes E s, s.2.2 k = 2}.ncard := by
  rw [Nat.card_congr (completionRangeEquiv _ _), Nat.card_coe_set_eq]
  have himage : Set.range (controlledBehavior (fun (_ : Unit) => ringTick E) output) =
      controlledBehavior (fun (_ : Unit) => ringTick E) output ''
        {s : State d | ∀ k ∈ ambiguousAxes E s, s.2.2 k = 2} := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨s, rfl⟩
    let C : Set (ZMod d) := {k | k ∈ ambiguousAxes E s ∧ s.2.2 k ≠ 2}
    have hC : SameRecord E s (exchange E s C) := sameRecord_exchange E s fun k hk => hk.1
    refine ⟨exchange E s C, fun k hk => ?_, hC.symm⟩
    rw [← hC.ambiguousAxes_eq] at hk
    by_cases h2 : s.2.2 k = 2
    · have hkC : k ∉ C := fun h => h.2 h2
      rw [exchange_code_eq hkC, h2]
    · have hkC : k ∈ C := ⟨hk, h2⟩
      simp only [exchange, ite_eq_left hkC, ite_eq_right h2]
  rw [himage]
  refine Set.InjOn.ncard_image ?_
  intro s hs s' hs' h
  have h1 : SameRecord E s s' := h
  obtain ⟨h2, h3⟩ := (sameRecord_iff E s s').1 h1
  refine Prod.ext ((Prod.ext_iff.1 h2).1) (Prod.ext ((Prod.ext_iff.1 h2).2) (funext fun k => ?_))
  rcases h3 k with h4 | ⟨a, ha, h4⟩
  · exact h4.symm
  · have hk : k ∈ ambiguousAxes E s := ⟨a, ha⟩
    have hk' : k ∈ ambiguousAxes E s' := h1.ambiguousAxes_eq ▸ hk
    rw [hs k hk, hs' k hk']

/-- **Ambiguity is a property of the public orbit.** Axis `k` of `s` is ambiguous with phase `a`
under the constant flux `E` exactly if the next axis follows `wave a`, the axis after it is `0` at
the times `t ≡ a - 1 (mod 3)`, and the bit `k` of the orbit satisfies
`n (t + 1) + p t = wave a t + E k` at all times. -/
theorem ambiguousAt_iff (E : Bits d) (s : State d) (k : ZMod d) (a : ZMod 3) :
    AmbiguousAt E s k a ↔ (∀ t : ℕ, ((ringTick E)^[t] s).2.1 (k + 1) = wave a t) ∧
      (∀ t : ℕ, (t : ZMod 3) = a - 1 → ((ringTick E)^[t] s).2.1 (k + 2) = 0) ∧
      ∀ t : ℕ, ((ringTick E)^[t + 1] s).2.1 k + ((ringTick E)^[t] s).1 k = wave a t + E k :=
  ⟨fun h => ⟨h.next_eq, h.second_eq, (code_iff_recursion E s k a h.next_eq h.second_eq).1 h.code⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, (code_iff_recursion E s k a h1 h2).2 h3⟩⟩

/-- **The classes of states with the same record.** For every constant flux `E`:
`B ↦ exchange E s B` is a bijection from the subsets of the ambiguous axes of `s` onto the states
with the record of `s`; states with the same record have the same ambiguous axes; two cyclically
adjacent axes are never both ambiguous; and the controlled completion of the single-letter system
has exactly as many states as there are states that carry the code `2` on each of their ambiguous
axes. -/
theorem sameRecord_classes (E : Bits d) :
    (∀ s : State d, Set.BijOn (exchange E s) (𝒫 ambiguousAxes E s) {s' | SameRecord E s s'}) ∧
    (∀ s s' : State d, SameRecord E s s' → ambiguousAxes E s = ambiguousAxes E s') ∧
    (∀ (s : State d) (k : ZMod d), k ∈ ambiguousAxes E s → k + 1 ∉ ambiguousAxes E s) ∧
    Nat.card (ControlledCompletion (fun (_ : Unit) => ringTick E) output) =
      {s : State d | ∀ k ∈ ambiguousAxes E s, s.2.2 k = 2}.ncard :=
  ⟨bijOn_exchange E, fun _ _ h => h.ambiguousAxes_eq,
    fun _ _ hk => ambiguousAxes_not_adjacent hk, card_completion E⟩

/-! ### Hidden symmetries of a single tick -/

private lemma ringTick_injective (E : Bits d) : Function.Injective (ringTick E) := by
  rintro ⟨p, n, u⟩ ⟨p', n', u'⟩ h
  simp only [ringTick, tick, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hu : u = u' := by
    funext k
    have h4 : ∀ m m' : Fin 4, rot m = rot m' → m = m' := by decide
    exact h4 _ _ (congrFun h3 k)
  subst h1 hu
  simpa using h2

private lemma ambiguousAt_tick {E : Bits d} {s : State d} {k : ZMod d} {a : ZMod 3}
    (h : AmbiguousAt E s k a) : AmbiguousAt E (ringTick E s) k (a - 1) := by
  have w : ∀ a t : ZMod 3, wave a (t + 1) = wave (a - 1) t := by decide
  have c : ∀ (a : ZMod 3) (m : Fin 4), m = 2 ∨ m = cyc a → rot m = 2 ∨ rot m = cyc (a - 1) := by
    decide
  refine ⟨fun t => ?_, fun t ht => ?_, c a _ h.code⟩
  · rw [← Function.iterate_succ_apply, h.next_eq, Nat.cast_succ, w]
  · rw [← Function.iterate_succ_apply]
    refine h.second_eq _ ?_
    rw [Nat.cast_succ, ht, sub_add_cancel]

private lemma ambiguousAxes_tick [NeZero d] (E : Bits d) (s : State d) :
    ambiguousAxes E (ringTick E s) = ambiguousAxes E s := by
  have sub : ∀ s, ambiguousAxes E s ⊆ ambiguousAxes E (ringTick E s) :=
    fun s k ⟨a, ha⟩ => ⟨a - 1, ambiguousAt_tick ha⟩
  refine Set.Subset.antisymm ?_ (sub s)
  obtain ⟨m, hm, hms⟩ := (ringTick_injective E).mem_periodicPts s
  have h : ∀ j, ambiguousAxes E (ringTick E s) ⊆ ambiguousAxes E ((ringTick E)^[j + 1] s) := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (sub _)
  have h1 := h (m - 1)
  rwa [Nat.sub_add_cancel hm, hms.eq] at h1

/-- **Hidden symmetries of a single tick.** For a constant flux `E` there is a map other than the
identity that preserves `(p, n)` and commutes with the tick exactly if two different states have the
same record. -/
theorem exists_commuting_iff [NeZero d] (E : Bits d) :
    (∃ α : State d → State d, α ≠ id ∧ (∀ s, output (α s) = output s) ∧
      ∀ s, α (ringTick E s) = ringTick E (α s)) ↔
    ∃ s s' : State d, s ≠ s' ∧ SameRecord E s s' := by
  constructor
  · rintro ⟨α, h1, h2, h3⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h1
    refine ⟨s, α s, Ne.symm hs, (sameRecord_iff_iterate E _ _).2 fun t => ?_⟩
    have h : ∀ t, (ringTick E)^[t] (α s) = α ((ringTick E)^[t] s) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h3]
    rw [h, h2]
  · rintro ⟨s, s', hs, h⟩
    refine ⟨fun s => exchange E s (ambiguousAxes E s), fun hid => ?_, fun _ => rfl, fun s => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := (bijOn_exchange E s).surjOn h
      have hne : B.Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        rintro rfl
        refine hs (Prod.ext rfl (Prod.ext rfl ?_))
        funext k
        exact (exchange_code_eq (Set.notMem_empty k)).symm
      obtain ⟨k, hk⟩ := hne
      refine exchange_code_ne (E := E) (s := s) (hB hk) ?_
      exact congrArg (fun x : State d => x.2.2 k) (congrFun hid s)
    · have h1 := sameRecord_exchange E s (subset_refl (ambiguousAxes E s))
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · exact (Prod.ext_iff.1 ((sameRecord_iff_iterate E _ _).1 h1 1)).2
      · funext k
        change (exchange E (ringTick E s) (ambiguousAxes E (ringTick E s))).2.2 k =
          rot ((exchange E s (ambiguousAxes E s)).2.2 k)
        rw [ambiguousAxes_tick]
        by_cases hk : k ∈ ambiguousAxes E s
        · obtain ⟨a, ha⟩ := id hk
          simp only [exchange, ite_eq_left hk, ha.phase_eq, (ambiguousAt_tick ha).phase_eq]
          have c1 : ∀ a : ZMod 3, cyc (a - 1) = rot (cyc a) := by decide
          have c2 : ∀ m : Fin 4, rot m = 2 ↔ m = 2 := by decide
          have c3 : (ringTick E s).2.2 k = rot (s.2.2 k) := rfl
          rw [c3]
          by_cases h2 : s.2.2 k = 2
          · rw [ite_eq_left h2, ite_eq_left ((c2 _).2 h2), c1]
          · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ((c2 _).1 h))]; rfl
        · rw [exchange_code_eq hk, exchange_code_eq hk]; rfl

end Constant

end D5.S3.ObserverMemory.FeistelCells.ConstantFlux
