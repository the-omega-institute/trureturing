/- GID: D5/S3/ObserverMemory/FeistelCells/Indistinguishability
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/Indistinguishability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Criterion for flux words to separate Feistel-cell states; the ring cell is minimal. -/

import D5.S3.ObserverMemory.Algorithms.ControlledDistinguishingDepth
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-!
# Distinguishability in Feistel cells and in the ring cell

A Feistel cell has states `(p, n, u)` with a public pair `(p, n)` in an abelian group `V` and a
private word `u : U`. The flux `E : V` is the input letter, the tick is
`(p, n, u) ↦ (n, p + f u n + E, r u)` and the readout is `(p, n)`. Two states are
indistinguishable when `controlledBehavior` gives them the same readout after every finite flux
word.

* `controlledBehavior_eq_iff`: two states are indistinguishable exactly if `(p, n)` agree,
  `f u n = f u' n`, and `f (r^t u) = f (r^t u')` as functions for every `t ≥ 1`.
* `injective_controlledBehavior_iff`: for injective `r` the cell is minimal exactly if
  `u ↦ (t ↦ f (r^t u))` is injective.
* `ringCell_observable`: the ring cell on `d` axes with the gates `0, 1, y, 1 + y z` separates every
  pair of distinct states by a flux word of length at most two, is minimal, and admits no self-map
  other than the identity that preserves `(p, n)` and commutes with the tick of every flux.
* `code_orbits`: the rotation fixes the code `2` and moves the three cyclic codes backwards in
  phase, every code is `2` or cyclic, and under a constant flux every private code of the ring cell
  follows its rotation orbit.
* `two_wave_iff`: two different codes of one axis give the same gate readings at all times of a set
  containing `0, 1, 2` exactly if they are `2` and a cyclic code, along a public pattern of period
  three.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.Indistinguishability

open D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open D5.S3.ObserverMemory.Algorithms.ControlledDistinguishingDepth

section Feistel

variable {V U : Type*} [AddCommGroup V]

/-- One tick of a Feistel cell with round function `f`, private update `r` and flux `E`. -/
def tick (f : U → V → V) (r : U → U) (E : V) (s : V × V × U) : V × V × U :=
  (s.2.1, s.1 + f s.2.2 s.2.1 + E, r s.2.2)

/-- The public part `(p, n)` of a state `(p, n, u)`. -/
def output (s : V × V × U) : V × V := (s.1, s.2.1)

/-- The state after `t` ticks under the flux sequence `E 0, E 1, …`. -/
private def run (f : U → V → V) (r : U → U) (E : ℕ → V) (s : V × V × U) : ℕ → V × V × U
  | 0 => s
  | t + 1 => tick f r (E t) (run f r E s t)

variable (f : U → V → V) (r : U → U)

private lemma runWord_append {X Y : Type*} (update : Y → X → X) (w w' : List Y) (x : X) :
    runWord update (w ++ w') x = runWord update w' (runWord update w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (update a x)

private lemma runWord_ofFn (E : ℕ → V) (s : V × V × U) (t : ℕ) :
    runWord (tick f r) (List.ofFn fun i : Fin t => E i) s = run f r E s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.ofFn_succ_last, runWord_append]
    simp only [Fin.val_castSucc]
    rw [ih]
    rfl

private lemma ofFn_getD (w : List V) :
    (List.ofFn fun i : Fin w.length => (fun t => w.getD t 0) (i : ℕ)) = w := by
  refine List.ext_get (by simp) fun i h1 h2 => ?_
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

private lemma behavior_eq_iff (s s' : V × V × U) :
    controlledBehavior (tick f r) output s = controlledBehavior (tick f r) output s' ↔
      ∀ (E : ℕ → V) (t : ℕ), output (run f r E s t) = output (run f r E s' t) := by
  constructor
  · intro h E t
    have h1 := congrFun h (List.ofFn fun i : Fin t => E i)
    simp only [controlledBehavior, runWord_ofFn] at h1
    exact h1
  · intro h
    funext w
    have h1 := h (fun t => w.getD t 0) w.length
    rw [← runWord_ofFn, ← runWord_ofFn, ofFn_getD] at h1
    exact h1

private lemma run_private (E : ℕ → V) (s : V × V × U) (t : ℕ) :
    (run f r E s t).2.2 = r^[t] s.2.2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

private lemma output_run_succ (E : ℕ → V) (s : V × V × U) (t : ℕ) :
    output (run f r E s (t + 1)) =
      ((output (run f r E s t)).2, (output (run f r E s t)).1 +
        f (r^[t] s.2.2) (output (run f r E s t)).2 + E t) := by
  rw [← run_private f r E s t]; rfl

/-- The flux word that is zero except for the letter at time `t`, which sends the position at
time `t + 1` to `x`. -/
private lemma exists_flux_position (s : V × V × U) (t : ℕ) (x : V) :
    ∃ E : ℕ → V, (output (run f r E s (t + 1))).2 = x := by
  classical
  let E₀ : ℕ → V := fun _ => 0
  let q := output (run f r E₀ s t)
  refine ⟨Function.update E₀ t (x - q.1 - f (r^[t] s.2.2) q.2), ?_⟩
  have hrun : ∀ j ≤ t, run f r (Function.update E₀ t (x - q.1 - f (r^[t] s.2.2) q.2)) s j =
      run f r E₀ s j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [run]
      rw [ih (by omega), Function.update_of_ne (by omega)]
  rw [output_run_succ, hrun t le_rfl, Function.update_self]
  change q.1 + f (r^[t] s.2.2) q.2 + (x - q.1 - f (r^[t] s.2.2) q.2) = x
  abel

private lemma run_iff (s s' : V × V × U) :
    (∀ (E : ℕ → V) (t : ℕ), output (run f r E s t) = output (run f r E s' t)) ↔
      output s = output s' ∧ f s.2.2 s.2.1 = f s'.2.2 s'.2.1 ∧
        ∀ t : ℕ, 1 ≤ t → f (r^[t] s.2.2) = f (r^[t] s'.2.2) := by
  constructor
  · intro h
    have h0 : output s = output s' := h (fun _ => 0) 0
    have hread : ∀ (E : ℕ → V) (t : ℕ),
        f (r^[t] s.2.2) (output (run f r E s t)).2 =
          f (r^[t] s'.2.2) (output (run f r E s t)).2 := by
      intro E t
      have h1 := h E (t + 1)
      rw [output_run_succ, output_run_succ, ← h E t] at h1
      have h2 := congrArg Prod.snd h1
      simpa using h2
    refine ⟨h0, ?_, ?_⟩
    · have h1 := hread (fun _ => 0) 0
      have h2 : s.2.1 = s'.2.1 := congrArg Prod.snd h0
      rw [← h2]
      exact h1
    · intro t ht
      obtain ⟨t, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      funext x
      obtain ⟨E, hE⟩ := exists_flux_position f r s t x
      have h1 := hread E (t + 1)
      rwa [hE] at h1
  · rintro ⟨h0, h1, h2⟩ E t
    induction t with
    | zero => exact h0
    | succ t ih =>
      rw [output_run_succ, output_run_succ, ← ih]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · have h3 : s.2.1 = s'.2.1 := congrArg Prod.snd h0
        have h4 : f s.2.2 s.2.1 = f s'.2.2 s.2.1 := by rw [h1, h3]
        change (s.2.1, s.1 + f s.2.2 s.2.1 + E 0) = (s.2.1, s.1 + f s'.2.2 s.2.1 + E 0)
        rw [h4]
      · rw [h2 t ht]

/-- **Indistinguishable states of a Feistel cell.** The flux words give `(p, n, u)` and
`(p', n', u')` the same readout after every finite word exactly if `(p, n) = (p', n')`, the round
functions `f u` and `f u'` agree at `n`, and `f (r^t u) = f (r^t u')` as functions for every
`t ≥ 1`. -/
theorem controlledBehavior_eq_iff (s s' : V × V × U) :
    controlledBehavior (tick f r) output s = controlledBehavior (tick f r) output s' ↔
      output s = output s' ∧ f s.2.2 s.2.1 = f s'.2.2 s'.2.1 ∧
        ∀ t : ℕ, 1 ≤ t → f (r^[t] s.2.2) = f (r^[t] s'.2.2) :=
  (behavior_eq_iff f r s s').trans (run_iff f r s s')

/-- **Minimal Feistel cells.** For an injective private update, distinct states have distinct
behaviours exactly if the sequence of round functions `f (r^t u)`, `t ≥ 0`, determines `u`. -/
theorem injective_controlledBehavior_iff (hr : Function.Injective r) :
    Function.Injective (controlledBehavior (tick f r) output) ↔
      Function.Injective fun (u : U) (t : ℕ) => f (r^[t] u) := by
  constructor
  · intro h u u' huu
    have h1 := h (a₁ := (0, 0, u)) (a₂ := (0, 0, u')) ((controlledBehavior_eq_iff f r _ _).2
      ⟨rfl, congrFun (congrFun huu 0) 0, fun t _ => congrFun huu t⟩)
    exact congrArg (fun s => s.2.2) h1
  · rintro h ⟨p, n, u⟩ ⟨p', n', u'⟩ hs
    obtain ⟨h0, -, h2⟩ := (controlledBehavior_eq_iff f r _ _).1 hs
    have hu : u = u' := hr (h (a₁ := r u) (a₂ := r u') (funext fun t => by
      simpa only [Function.iterate_succ_apply] using h2 (t + 1) (Nat.le_add_left 1 t)))
    have h1 : p = p' := congrArg Prod.fst h0
    have h3 : n = n' := congrArg Prod.snd h0
    rw [hu, h1, h3]

private lemma exists_separating_le_two (hf : Function.Injective f) (hr : Function.Injective r)
    {s s' : V × V × U} (hs : s ≠ s') :
    ∃ E : ℕ → V, ∃ t ≤ 2, output (run f r E s t) ≠ output (run f r E s' t) := by
  by_contra hcon
  push Not at hcon
  apply hs
  have h0 : output s = output s' := hcon (fun _ => 0) 0 (by omega)
  have hu : s.2.2 = s'.2.2 := by
    apply hr
    apply hf
    funext x
    obtain ⟨E, hE⟩ := exists_flux_position f r s 0 x
    have h1 := hcon E 2 le_rfl
    change (output (run f r E s 1)).2 = x at hE
    rw [output_run_succ f r E s 1, output_run_succ f r E s' 1, ← hcon E 1 (by omega), hE] at h1
    simpa using congrArg Prod.snd h1
  obtain ⟨p, n, u⟩ := s
  obtain ⟨p', n', u'⟩ := s'
  simp only [output, Prod.mk.injEq] at h0
  simp only at hu
  rw [h0.1, h0.2, hu]

private lemma eq_id_of_commutes (hmin : Function.Injective (controlledBehavior (tick f r) output))
    (α : V × V × U → V × V × U) (hout : ∀ s, output (α s) = output s)
    (hcomm : ∀ E s, α (tick f r E s) = tick f r E (α s)) : α = id := by
  funext s
  refine hmin ((behavior_eq_iff f r _ _).2 fun E t => ?_)
  have h : ∀ t, run f r E (α s) t = α (run f r E s t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [run]; rw [ih, hcomm]
  rw [h, hout]
  rfl

end Feistel

section Ring

/-- Public words: one bit on every axis `k ∈ ℤ/d`. -/
abbrev Bits (d : ℕ) := ZMod d → ZMod 2

/-- Private words: one code `0, 1, 2, 3` on every axis. -/
abbrev Word (d : ℕ) := ZMod d → Fin 4

/-- States `(p, n, u)` of the ring cell. For `d = 3` these are the 4096 states of 12 bits. -/
abbrev State (d : ℕ) := Bits d × Bits d × Word d

/-- The gate of a code, as a function of the bits `y`, `z` of the next two axes:
`0, 1, y, 1 + y z` for the codes `0, 1, 2, 3`. -/
def gate : Fin 4 → ZMod 2 → ZMod 2 → ZMod 2 :=
  ![fun _ _ => 0, fun _ _ => 1, fun y _ => y, fun y z => 1 + y * z]

/-- The rotation of codes `0 → 1 → 3 → 0`, `2 → 2`. -/
def rot : Fin 4 → Fin 4 := ![1, 3, 2, 0]

variable {d : ℕ}

/-- The round function `F (n, u)` of the ring cell: axis `k` applies the gate of `u k` to the bits
`n (k + 1)`, `n (k + 2)`. -/
def gates (u : Word d) (n : Bits d) : Bits d := fun k => gate (u k) (n (k + 1)) (n (k + 2))

/-- The private update of the ring cell: every code is rotated. -/
def turn (u : Word d) : Word d := fun k => rot (u k)

/-- The tick `(p, n, u) ↦ (n, p + F (n, u) + E, R u)` of the ring cell. -/
abbrev ringTick (E : Bits d) : State d → State d := tick gates turn E

private lemma gate_injective : ∀ m m' : Fin 4, (∀ y, gate m y y = gate m' y y) → m = m' := by
  decide

private lemma gates_injective : Function.Injective (gates (d := d)) := by
  intro u u' h
  funext k
  refine gate_injective _ _ fun y => ?_
  exact congrFun (congrFun h fun _ => y) k

private lemma turn_injective : Function.Injective (turn (d := d)) := by
  intro u u' h
  funext k
  have h1 : ∀ m m' : Fin 4, rot m = rot m' → m = m' := by decide
  exact h1 _ _ (congrFun h k)

/-- **The ring cell is observable**, for every number of axes `d`. Two distinct states are
separated by some flux word of length at most two, so distinct states have distinct behaviours,
and a self-map of the states, not assumed bijective, that preserves `(p, n)` and commutes with the
tick of every flux is the identity. -/
theorem ringCell_observable :
    (∀ s s' : State d, s ≠ s' →
      ∃ depth ≤ 2, distinguishesAtDepth (ringTick (d := d)) output (s, s') depth) ∧
    Function.Injective (controlledBehavior (ringTick (d := d)) output) ∧
    ∀ α : State d → State d, (∀ s, output (α s) = output s) →
      (∀ E s, α (ringTick E s) = ringTick E (α s)) → α = id := by
  have hsep : ∀ s s' : State d, s ≠ s' →
      ∃ depth ≤ 2, distinguishesAtDepth (ringTick (d := d)) output (s, s') depth := by
    intro s s' hs
    obtain ⟨E, t, ht, hne⟩ := exists_separating_le_two gates turn gates_injective turn_injective hs
    refine ⟨t, ht, List.ofFn fun i : Fin t => E i, List.length_ofFn, ?_⟩
    simp only [runWord_ofFn]
    exact hne
  have hinj : Function.Injective (controlledBehavior (ringTick (d := d)) output) := by
    intro s s' h
    by_contra hs
    obtain ⟨depth, -, w, -, hw⟩ := hsep s s' hs
    exact hw (congrFun h w)
  exact ⟨hsep, hinj, fun α hout hcomm => eq_id_of_commutes gates turn hinj α hout hcomm⟩

end Ring

section Waves

/-- The sequence of period three that is `0` at the times `t ≡ a (mod 3)` and `1` otherwise. -/
def wave (a t : ZMod 3) : ZMod 2 := if t = a then 0 else 1

/-- The code at time `0` of the cyclic orbit that is `0, 1, 3` at the times `a, a + 1, a + 2`. -/
def cyc : ZMod 3 → Fin 4 := ![0, 3, 1]

private lemma rot_iterate_two (t : ℕ) : rot^[t] 2 = 2 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma rot_iterate_cyc (a : ZMod 3) (t : ℕ) : rot^[t] (cyc a) = cyc (a - t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
    have h : ∀ b c : ZMod 3, rot (cyc (b - c)) = cyc (b - (c + 1)) := by decide
    exact h a t

private lemma code_cases : ∀ m : Fin 4, m = 2 ∨ ∃ a, m = cyc a := by decide

/-- **The orbits of the codes.** The rotation fixes the code `2` and moves the cyclic code backwards
in phase, `rot^t (cyc a) = cyc (a - t)`; every code is `2` or one of the three cyclic codes, which
differ from `2`; and under a constant flux every private code of the ring cell follows its rotation
orbit. -/
theorem code_orbits :
    (∀ t : ℕ, rot^[t] 2 = 2) ∧ (∀ (a : ZMod 3) (t : ℕ), rot^[t] (cyc a) = cyc (a - t)) ∧
    (∀ m : Fin 4, m = 2 ∨ ∃ a, m = cyc a) ∧ (∀ a : ZMod 3, cyc a ≠ 2) ∧
    ∀ (d : ℕ) (E : Bits d) (s : State d) (t : ℕ) (k : ZMod d),
      ((ringTick E)^[t] s).2.2 k = rot^[t] (s.2.2 k) := by
  refine ⟨rot_iterate_two, rot_iterate_cyc, code_cases, by decide, fun d E s t k => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

private lemma gate_cyc_iff : ∀ a τ : ZMod 3, ∀ y z : ZMod 2,
    y = gate (cyc (a - τ)) y z ↔ y = wave a τ ∧ (τ = a - 1 → z = 0) := by decide

private lemma gate_cyc_ne : ∀ a b : ZMod 3, a ≠ b → ∃ i : Fin 3, ∀ y z : ZMod 2,
    gate (cyc (a - (i.val : ZMod 3))) y z ≠ gate (cyc (b - (i.val : ZMod 3))) y z := by decide

/-- **Two codes with the same readings.** Let `W` be a set of times containing `0, 1, 2`, and let an
axis see the bits `y t`, `z t` of the next two axes. Two different codes at time `0` have the same
readings at all times of `W` exactly if they are `2` and the cyclic code `cyc a`, `y` is `wave a` on
`W`, and `z` vanishes at the times `t ≡ a - 1 (mod 3)` of `W`. -/
theorem two_wave_iff {W : Set ℕ} (hW : ∀ i : ℕ, i < 3 → i ∈ W) (y z : ℕ → ZMod 2) {m m' : Fin 4}
    (hm : m ≠ m') :
    (∀ t ∈ W, gate (rot^[t] m) (y t) (z t) = gate (rot^[t] m') (y t) (z t)) ↔
      ∃ a : ZMod 3, (∀ t ∈ W, y t = wave a t) ∧ (∀ t ∈ W, (t : ZMod 3) = a - 1 → z t = 0) ∧
        (m = 2 ∧ m' = cyc a ∨ m = cyc a ∧ m' = 2) := by
  have base : ∀ a : ZMod 3,
      (∀ t ∈ W, gate (rot^[t] 2) (y t) (z t) = gate (rot^[t] (cyc a)) (y t) (z t)) ↔
        (∀ t ∈ W, y t = wave a t) ∧ (∀ t ∈ W, (t : ZMod 3) = a - 1 → z t = 0) := by
    intro a
    rw [← forall₂_and]
    refine forall₂_congr fun t _ => ?_
    rw [rot_iterate_two, rot_iterate_cyc]
    exact gate_cyc_iff a t (y t) (z t)
  constructor
  · intro h
    rcases code_cases m with rfl | ⟨a, rfl⟩ <;> rcases code_cases m' with rfl | ⟨b, rfl⟩
    · exact absurd rfl hm
    · obtain ⟨h1, h2⟩ := (base b).1 h
      exact ⟨b, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨h1, h2⟩ := (base a).1 fun t ht => (h t ht).symm
      exact ⟨a, h1, h2, Or.inr ⟨rfl, rfl⟩⟩
    · obtain ⟨i, hi⟩ := gate_cyc_ne a b fun hab => hm (by rw [hab])
      have h1 := h i.val (hW _ i.isLt)
      rw [rot_iterate_cyc, rot_iterate_cyc] at h1
      exact absurd h1 (hi _ _)
  · rintro ⟨a, h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (base a).2 ⟨h1, h2⟩
    · exact fun t ht => ((base a).2 ⟨h1, h2⟩ t ht).symm

end Waves

end D5.S3.ObserverMemory.FeistelCells.Indistinguishability
