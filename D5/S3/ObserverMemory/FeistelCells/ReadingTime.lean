/- GID: D5/S3/ObserverMemory/FeistelCells/ReadingTime
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/ReadingTime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The private word takes 4 adaptive and at most 5 preset ticks, or 3 to 4 for d = 3. -/

import D5.S3.ObserverMemory.FeistelCells.Indistinguishability
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# How many ticks determine the private word of the ring cell

The observer knows `(p, n)`, the fluxes it plays and the public positions of the first `L` ticks. A
flux strategy chooses each flux from the public past; a preset word is a strategy that only looks at
the time. A strategy resolves `(p, n)` in `L` ticks when the public record of those ticks determines
the private word.

* `reading_upper_bounds`: on every ring, each preset word starting with `p, 0, n, 0` resolves in
  five ticks, and the strategy `feedback` resolves in four ticks.
* `readingTime_three`: for three axes the least number of ticks is `3` if `n = 000` and `4`
  otherwise, both for adaptive strategies and for preset words, with explicit preset words.
* `readingTime_of_four_le`: for `d ≥ 4` axes the least number of adaptive ticks is `4` for every
  `(p, n)`, and the least number of preset ticks is `4` or `5`.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.ReadingTime

open D5.S3.ObserverMemory.FeistelCells.Indistinguishability

section Play

variable {V U : Type*} [AddCommGroup V]

/-- A run in which the flux is chosen from the public past. The first component is the public
record, most recent entry first; it starts with `[n, p]`. The second component is the state. -/
def play (f : U → V → V) (r : U → U) (σ : List V → V) (s : V × V × U) : ℕ → List V × V × V × U
  | 0 => ([s.2.1, s.1], s)
  | t + 1 =>
    let q := play f r σ s t
    let s' := tick f r (σ q.1) q.2
    (s'.2.1 :: q.1, s')

/-- The strategy that plays the preset flux word `E 0, E 1, …`. -/
def preset (E : ℕ → V) : List V → V := fun h => E (h.length - 2)

/-- The strategy `σ` determines the private word from known `(p, n)` in `L` ticks. -/
def Resolves (f : U → V → V) (r : U → U) (σ : List V → V) (p n : V) (L : ℕ) : Prop :=
  Function.Injective fun u : U => (play f r σ (p, n, u) L).1

variable {f : U → V → V} {r : U → U}

private lemma play_length (σ : List V → V) (s : V × V × U) (t : ℕ) :
    (play f r σ s t).1.length = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [play, ih]

/-- `pos σ s 0 = p` and `pos σ s (t + 1) = n_t`. -/
private def pos (f : U → V → V) (r : U → U) (σ : List V → V) (s : V × V × U) : ℕ → V
  | 0 => s.1
  | t + 1 => (play f r σ s t).2.2.1

private lemma play_state (σ : List V → V) (s : V × V × U) (t : ℕ) :
    (play f r σ s t).2 = (pos f r σ s t, pos f r σ s (t + 1), r^[t] s.2.2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · rfl
    · change r (play f r σ s t).2.2.2 = _
      rw [ih, Function.iterate_succ_apply']

private lemma pos_succ (σ : List V → V) (s : V × V × U) (t : ℕ) :
    pos f r σ s (t + 2) = pos f r σ s t + f (r^[t] s.2.2) (pos f r σ s (t + 1)) +
      σ (play f r σ s t).1 := by
  change (play f r σ s t).2.1 + f (play f r σ s t).2.2.2 (play f r σ s t).2.2.1 + _ = _
  rw [play_state]

private lemma hist_succ (σ : List V → V) (s : V × V × U) (t : ℕ) :
    (play f r σ s (t + 1)).1 = pos f r σ s (t + 2) :: (play f r σ s t).1 := rfl

/-- Two private words have the same record exactly if they have the same readings along the run of
the first one. -/
private lemma record_eq_iff (σ : List V → V) (p n : V) (u u' : U) (L : ℕ) :
    (play f r σ (p, n, u) L).1 = (play f r σ (p, n, u') L).1 ↔
      ∀ t < L, f (r^[t] u) (pos f r σ (p, n, u) (t + 1)) =
        f (r^[t] u') (pos f r σ (p, n, u) (t + 1)) := by
  have key : ∀ L, ((play f r σ (p, n, u) L).1 = (play f r σ (p, n, u') L).1 ↔
      ∀ t < L, f (r^[t] u) (pos f r σ (p, n, u) (t + 1)) =
        f (r^[t] u') (pos f r σ (p, n, u) (t + 1))) ∧
      ((play f r σ (p, n, u) L).1 = (play f r σ (p, n, u') L).1 →
        pos f r σ (p, n, u) L = pos f r σ (p, n, u') L ∧
        pos f r σ (p, n, u) (L + 1) = pos f r σ (p, n, u') (L + 1)) := by
    intro L
    induction L with
    | zero => exact ⟨by simp [play], fun _ => ⟨rfl, rfl⟩⟩
    | succ L ih =>
      constructor
      · rw [hist_succ, hist_succ, List.cons.injEq]
        constructor
        · rintro ⟨h1, h2⟩ t ht
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
          · exact ih.1.1 h2 t ht
          · obtain ⟨h3, h4⟩ := ih.2 h2
            rw [pos_succ, pos_succ, ← h2, ← h3, ← h4] at h1
            simpa using h1
        · intro h
          have h2 := ih.1.2 fun t ht => h t (by omega)
          obtain ⟨h3, h4⟩ := ih.2 h2
          refine ⟨?_, h2⟩
          rw [pos_succ, pos_succ, ← h2, ← h3, ← h4]
          have := h L (by omega)
          simp only at this ⊢
          rw [this]
      · intro h
        rw [hist_succ, hist_succ, List.cons.injEq] at h
        exact ⟨(ih.2 h.2).2, h.1⟩
  exact (key L).1

private lemma Resolves.mono {σ : List V → V} {p n : V} {L L' : ℕ} (h : Resolves f r σ p n L)
    (hL : L ≤ L') : Resolves f r σ p n L' := by
  intro u u' huu
  apply h
  exact (record_eq_iff σ p n u u' L).2 fun t ht =>
    (record_eq_iff σ p n u u' L').1 huu t (by omega)

end Play

section Ring

variable {d : ℕ}

private lemma turn_iterate (u : Word d) (t : ℕ) (k : ZMod d) : turn^[t] u k = rot^[t] (u k) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- The recursion of one bit of the public run. -/
private lemma pos_bit (σ : List (Bits d) → Bits d) (s : State d) (t : ℕ) (k : ZMod d) :
    pos gates turn σ s (t + 2) k = pos gates turn σ s t k +
      gate (rot^[t] (s.2.2 k)) (pos gates turn σ s (t + 1) (k + 1))
        (pos gates turn σ s (t + 1) (k + 2)) + σ (play gates turn σ s t).1 k := by
  rw [pos_succ, ← turn_iterate]; rfl

/-- If a strategy of at least three ticks does not separate two private words, then on some axis the
public run follows the pattern of `two_wave_iff`. -/
private lemma exists_wave_of_record_eq {σ : List (Bits d) → Bits d} {p n : Bits d} {u u' : Word d}
    {L : ℕ} (hL : 3 ≤ L) (huu : u ≠ u')
    (h : (play gates turn σ (p, n, u) L).1 = (play gates turn σ (p, n, u') L).1) :
    ∃ (k : ZMod d) (a : ZMod 3),
      (∀ t : ℕ, t < L → pos gates turn σ (p, n, u) (t + 1) (k + 1) = wave a t) ∧
      (∀ t : ℕ, t < L → (t : ZMod 3) = a - 1 → pos gates turn σ (p, n, u) (t + 1) (k + 2) = 0) ∧
      (u k = 2 ∨ u k = cyc a) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 huu
  have h1 := (record_eq_iff σ p n u u' L).1 h
  obtain ⟨a, h2, h3, h4⟩ := (two_wave_iff (W := {t | t < L}) (fun i hi => lt_of_lt_of_le hi hL)
    (fun t => pos gates turn σ (p, n, u) (t + 1) (k + 1))
    (fun t => pos gates turn σ (p, n, u) (t + 1) (k + 2)) hk).1 (by
      intro t ht
      have h5 := congrFun (h1 t ht) k
      simp only [gates, turn_iterate] at h5
      exact h5)
  exact ⟨k, a, h2, h3, h4.imp And.left And.left⟩

/-- Conversely the pattern on three ticks hides the code `2`. -/
private lemma not_resolves_of_wave {σ : List (Bits d) → Bits d} {p n : Bits d} (u : Word d)
    (k : ZMod d) (a : ZMod 3) (hk : u k = 2)
    (hy : ∀ t : ℕ, t < 3 → pos gates turn σ (p, n, u) (t + 1) (k + 1) = wave a t)
    (hz : ∀ t : ℕ, t < 3 → (t : ZMod 3) = a - 1 → pos gates turn σ (p, n, u) (t + 1) (k + 2) = 0) :
    ¬ Resolves gates turn σ p n 3 := by
  intro h
  have hne : (2 : Fin 4) ≠ cyc a := (by decide : ∀ a, (2 : Fin 4) ≠ cyc a) a
  have huu : u = Function.update u k (cyc a) := by
    apply h
    refine (record_eq_iff σ p n _ _ 3).2 fun t ht => ?_
    funext j
    simp only [gates, turn_iterate]
    by_cases hj : j = k
    · subst hj
      rw [Function.update_self, hk]
      exact (two_wave_iff (W := {t | t < 3}) (fun i hi => hi)
        (fun t => pos gates turn σ (p, n, u) (t + 1) (j + 1))
        (fun t => pos gates turn σ (p, n, u) (t + 1) (j + 2)) hne).2
        ⟨a, hy, hz, Or.inl ⟨rfl, rfl⟩⟩ t ht
    · rw [Function.update_of_ne hj]
  have h1 := congrFun huu k
  rw [Function.update_self, hk] at h1
  exact hne h1

end Ring

section Bounds

variable {d : ℕ}

private lemma preset_hist (E : ℕ → Bits d) (s : State d) (t : ℕ) :
    preset E (play gates turn (preset E) s t).1 = E t := by
  rw [preset, play_length]; rfl

set_option synthInstance.maxHeartbeats 400000 in
-- The `Decidable` instance of this statement nests many quantifiers over codes and bits.
set_option synthInstance.maxSize 4000 in
private lemma five_ticks : ∀ (a : ZMod 3) (m : Fin 4) (z0 x0 : ZMod 2), (0 = a - 1 → z0 = 0) →
    wave a 1 = gate m z0 x0 → ∀ z1 x1 : ZMod 2, (1 = a - 1 → z1 = 0) →
    wave a 2 = wave a 0 + gate (rot m) z1 x1 → ∀ z2 x2 : ZMod 2, (2 = a - 1 → z2 = 0) →
    wave a 3 = wave a 1 + gate (rot (rot m)) z2 x2 + wave a 0 → ∀ z3 x3 : ZMod 2,
    (3 = a - 1 → z3 = 0) → wave a 4 = wave a 2 + gate (rot (rot (rot m))) z3 x3 → False := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
-- The `Decidable` instance of this statement nests many quantifiers over codes and bits.
set_option synthInstance.maxSize 4000 in
private lemma four_ticks_feedback : ∀ (a : ZMod 3) (m : Fin 4) (z0 x0 : ZMod 2),
    (0 = a - 1 → z0 = 0) → wave a 1 = gate m z0 x0 → ∀ z1 x1 : ZMod 2, (1 = a - 1 → z1 = 0) →
    wave a 2 = wave a 0 + gate (rot m) z1 x1 → ∀ z2 x2 : ZMod 2, (2 = a - 1 → z2 = 0) →
    wave a 3 = wave a 1 + gate (rot (rot m)) z2 x2 +
      (if wave a 0 = 0 then 0 else if wave a 1 = 0 then z2 else 1) → False := by
  decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
-- The `Decidable` instance of this statement nests many quantifiers over codes and bits.
set_option synthInstance.maxSize 4000 in
private lemma four_ticks_three : ∀ (a : ZMod 3) (m1 : Fin 4) (z0 x0 : ZMod 2),
    (0 = a - 1 → z0 = 0) → wave a 1 = gate m1 z0 x0 → ∀ m : Fin 4, (m = 2 ∨ m = cyc a) →
    ∀ (m2 : Fin 4) (z1 x1 : ZMod 2), (1 = a - 1 → z1 = 0) → z1 = gate m2 x0 (wave a 0) →
    x1 = gate m (wave a 0) z0 → wave a 2 = wave a 0 + gate (rot m1) z1 x1 →
    ∀ z2 x2 : ZMod 2, (2 = a - 1 → z2 = 0) → z2 = z0 + gate (rot m2) x1 (wave a 1) →
    wave a 3 = wave a 1 + gate (rot (rot m1)) z2 x2 + wave a 0 →
    ∀ z3 : ZMod 2, (3 = a - 1 → z3 = 0) → z3 = z1 + gate (rot (rot m2)) x2 (wave a 2) + z0 →
    False := by
  decide +kernel

private lemma three_ticks_zero : ∀ a : ZMod 3, wave a 0 = 0 → ∀ m : Fin 4, (m = 2 ∨ m = cyc a) →
    ∀ (m1 m2 : Fin 4) (z1 x1 : ZMod 2), wave a 1 = 1 + gate m1 0 0 → z1 = 1 + gate m2 0 0 →
    x1 = 1 + gate m 0 0 → wave a 2 = gate (rot m1) z1 x1 + 1 →
    ∀ z2 : ZMod 2, z2 = gate (rot m2) x1 (wave a 1) + 1 → (2 = a - 1 → z2 = 0) → False := by
  decide +kernel

private lemma cancel_two : ∀ a b : ZMod 2, a + b + a = b := by decide

private lemma cancel_two' : ∀ a b : ZMod 2, a + b + (a + 1) = 1 + b := by decide

/-- **Five preset ticks suffice.** For every number of axes and every `(p, n)`, each flux word that
starts with `p, 0, n, 0` determines the private word in five ticks. -/
private theorem resolves_five (p n : Bits d) (E : ℕ → Bits d) (h0 : E 0 = p) (h1 : E 1 = 0)
    (h2 : E 2 = n) (h3 : E 3 = 0) : Resolves gates turn (preset E) p n 5 := by
  intro u u' h
  by_contra huu
  obtain ⟨k, a, hy, hz, -⟩ := exists_wave_of_record_eq (by omega) huu h
  have e0 := pos_bit (preset E) (p, n, u) 0 (k + 1)
  have e1 := pos_bit (preset E) (p, n, u) 1 (k + 1)
  have e2 := pos_bit (preset E) (p, n, u) 2 (k + 1)
  have e3 := pos_bit (preset E) (p, n, u) 3 (k + 1)
  rw [preset_hist] at e0 e1 e2 e3
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  have a1 : k + 1 + 1 = k + 2 := by ring
  rw [a1] at e0 e1 e2 e3
  have y0 := hy 0 (by omega)
  have y1 := hy 1 (by omega)
  have y2 := hy 2 (by omega)
  have y3 := hy 3 (by omega)
  have y4 := hy 4 (by omega)
  have c0 : pos gates turn (preset E) (p, n, u) 0 (k + 1) = p (k + 1) := rfl
  have c1 : n (k + 1) = pos gates turn (preset E) (p, n, u) (0 + 1) (k + 1) := rfl
  rw [y1, c0, cancel_two] at e0
  rw [y2, y0, Pi.zero_apply, add_zero] at e1
  rw [y3, y1, c1, y0] at e2
  rw [y4, y2, Pi.zero_apply, add_zero] at e3
  exact five_ticks a _ _ _ (fun h => hz 0 (by omega) (by simpa using h)) (by simpa using e0) _ _
    (fun h => hz 1 (by omega) (by simpa using h)) (by simpa using e1) _ _
    (fun h => hz 2 (by omega) (by simpa using h)) (by simpa using e2) _ _
    (fun h => hz 3 (by omega) (by simpa using h)) (by simpa using e3)

/-- The strategy that plays `p`, then `0`, and at time `2` a flux computed from `n₀, n₁, n₂`. -/
def feedback : List (Bits d) → Bits d
  | [_, p] => p
  | [c, b, a, _] => fun j => if a j = 0 then 0 else if b j = 0 then c (j + 1) else 1
  | _ => 0

/-- **Four ticks with feedback suffice.** For every number of axes the strategy `feedback`
determines the private word in four ticks, for all `(p, n)`. -/
private theorem feedback_resolves_four (p n : Bits d) : Resolves gates turn feedback p n 4 := by
  intro u u' h
  by_contra huu
  obtain ⟨k, a, hy, hz, -⟩ := exists_wave_of_record_eq (by omega) huu h
  have e0 := pos_bit feedback (p, n, u) 0 (k + 1)
  have e1 := pos_bit feedback (p, n, u) 1 (k + 1)
  have e2 := pos_bit feedback (p, n, u) 2 (k + 1)
  have y0 := hy 0 (by omega)
  have y1 := hy 1 (by omega)
  have y2 := hy 2 (by omega)
  have y3 := hy 3 (by omega)
  have a1 : k + 1 + 1 = k + 2 := by ring
  have s0 : feedback (play gates turn feedback (p, n, u) 0).1 (k + 1) = p (k + 1) := rfl
  have s1 : feedback (play gates turn feedback (p, n, u) 1).1 (k + 1) = 0 := rfl
  have s2 : feedback (play gates turn feedback (p, n, u) 2).1 (k + 1) =
      if pos gates turn feedback (p, n, u) (0 + 1) (k + 1) = 0 then 0 else
        if pos gates turn feedback (p, n, u) (1 + 1) (k + 1) = 0 then
          pos gates turn feedback (p, n, u) (2 + 1) (k + 1 + 1) else 1 := rfl
  have c0 : pos gates turn feedback (p, n, u) 0 (k + 1) = p (k + 1) := rfl
  rw [a1] at e0 e1 e2 s2
  rw [y1, c0, s0, cancel_two] at e0
  rw [y2, y0, s1, add_zero] at e1
  rw [y3, y1, s2, y0, y1] at e2
  exact four_ticks_feedback a _ _ _ (fun h => hz 0 (by omega) (by simpa using h))
    (by simpa using e0) _ _ (fun h => hz 1 (by omega) (by simpa using h)) (by simpa using e1) _ _
    (fun h => hz 2 (by omega) (by simpa using h)) (by simpa using e2)

/-- **Four preset ticks suffice for three axes.** For `d = 3` each flux word that starts with
`p, 0, n` determines the private word in four ticks, for all `(p, n)`. -/
private theorem three_resolves_four (p n : Bits 3) (E : ℕ → Bits 3) (h0 : E 0 = p) (h1 : E 1 = 0)
    (h2 : E 2 = n) : Resolves gates turn (preset E) p n 4 := by
  intro u u' h
  by_contra huu
  obtain ⟨k, a, hy, hz, hk⟩ := exists_wave_of_record_eq (by omega) huu h
  have a1 : k + 1 + 1 = k + 2 := by ring
  have a2 : k + 1 + 2 = k := (by decide : ∀ k : ZMod 3, k + 1 + 2 = k) k
  have a3 : k + 2 + 1 = k := (by decide : ∀ k : ZMod 3, k + 2 + 1 = k) k
  have a4 : k + 2 + 2 = k + 1 :=
    (by decide : ∀ k : ZMod 3, k + 2 + 2 = k + 1) k
  have e0 := pos_bit (preset E) (p, n, u) 0 (k + 1)
  have e1 := pos_bit (preset E) (p, n, u) 1 (k + 1)
  have e2 := pos_bit (preset E) (p, n, u) 2 (k + 1)
  have f0 := pos_bit (preset E) (p, n, u) 0 (k + 2)
  have f1 := pos_bit (preset E) (p, n, u) 1 (k + 2)
  have f2 := pos_bit (preset E) (p, n, u) 2 (k + 2)
  have g0 := pos_bit (preset E) (p, n, u) 0 k
  rw [preset_hist, h0] at e0 f0 g0
  rw [preset_hist, h1] at e1 f1
  rw [preset_hist, h2] at e2 f2
  rw [a1, a2] at e0 e1 e2
  rw [a3, a4] at f0 f1 f2
  have y0 := hy 0 (by omega)
  have y1 := hy 1 (by omega)
  have y2 := hy 2 (by omega)
  have y3 := hy 3 (by omega)
  have c0 : ∀ j, pos gates turn (preset E) (p, n, u) 0 j = p j := fun _ => rfl
  have c1 : ∀ j, n j = pos gates turn (preset E) (p, n, u) (0 + 1) j := fun _ => rfl
  rw [y1, c0, cancel_two] at e0
  rw [c0, cancel_two, y0] at f0 g0
  rw [y2, y0, Pi.zero_apply, add_zero] at e1
  rw [y1, Pi.zero_apply, add_zero] at f1
  rw [y3, y1, c1, y0] at e2
  rw [y2, c1] at f2
  exact four_ticks_three a _ _ _ (fun h => hz 0 (by omega) (by simpa using h)) (by simpa using e0)
    _ hk _ _ _ (fun h => hz 1 (by omega) (by simpa using h)) (by simpa using f0) (by simpa using g0)
    (by simpa using e1) _ _ (fun h => hz 2 (by omega) (by simpa using h)) (by simpa using f1)
    (by simpa using e2) _ (fun h => hz 3 (by omega) (by simpa using h)) (by simpa using f2)

/-- **Three preset ticks suffice at `n = 000`.** For `d = 3` and `n = 0` each flux word that starts
with `p + 111, 111` determines the private word in three ticks. -/
private theorem three_resolves_three_of_zero (p : Bits 3) (E : ℕ → Bits 3) (h0 : E 0 = p + 1)
    (h1 : E 1 = 1) : Resolves gates turn (preset E) p 0 3 := by
  intro u u' h
  by_contra huu
  obtain ⟨k, a, hy, hz, hk⟩ := exists_wave_of_record_eq (by omega) huu h
  have a1 : k + 1 + 1 = k + 2 := by ring
  have a2 : k + 1 + 2 = k := (by decide : ∀ k : ZMod 3, k + 1 + 2 = k) k
  have a3 : k + 2 + 1 = k := (by decide : ∀ k : ZMod 3, k + 2 + 1 = k) k
  have a4 : k + 2 + 2 = k + 1 :=
    (by decide : ∀ k : ZMod 3, k + 2 + 2 = k + 1) k
  have e0 := pos_bit (preset E) (p, 0, u) 0 (k + 1)
  have e1 := pos_bit (preset E) (p, 0, u) 1 (k + 1)
  have f0 := pos_bit (preset E) (p, 0, u) 0 (k + 2)
  have f1 := pos_bit (preset E) (p, 0, u) 1 (k + 2)
  have g0 := pos_bit (preset E) (p, 0, u) 0 k
  rw [preset_hist, h0] at e0 f0 g0
  rw [preset_hist, h1] at e1 f1
  rw [a1, a2] at e0 e1
  rw [a3, a4] at f0 f1
  have y0 := hy 0 (by omega)
  have y1 := hy 1 (by omega)
  have y2 := hy 2 (by omega)
  have c0 : ∀ j, pos gates turn (preset E) (p, 0, u) 0 j = p j := fun _ => rfl
  have c1 : ∀ j, pos gates turn (preset E) (p, 0, u) (0 + 1) j = 0 := fun _ => rfl
  have c2 : ∀ j, pos gates turn (preset E) (p, 0, u) 1 j = 0 := fun _ => rfl
  rw [y1, c0, c1, c1, Pi.add_apply, Pi.one_apply, cancel_two'] at e0
  rw [c0, c1, c1, Pi.add_apply, Pi.one_apply, cancel_two'] at f0 g0
  rw [y2, c2, zero_add, Pi.one_apply] at e1
  rw [y1, c2, zero_add, Pi.one_apply] at f1
  rw [c1] at y0
  exact three_ticks_zero a (by simpa using y0.symm) _ hk _ _ _ _ (by simpa using e0)
    (by simpa using f0) (by simpa using g0) (by simpa using e1) _ (by simpa using f1)
    (fun h => hz 2 (by omega) (by simpa using h))

/-! ### Lower bounds -/

private def bitCode (b : ZMod 2) : Fin 4 := if b = 0 then 0 else 1

private def pickA (v w : ZMod 2) : Fin 4 :=
  if v = 0 then (if w = 0 then 2 else 0) else (if w = 0 then 3 else 1)

private def pickB (v w : ZMod 2) : Fin 4 :=
  if v = 0 then (if w = 0 then 3 else 0) else (if w = 0 then 2 else 1)

private lemma gate_bitCode : ∀ b y z : ZMod 2, gate (bitCode b) y z = b := by decide

private lemma gate_pickA : ∀ v w z : ZMod 2, gate (pickA v w) 0 z = v := by decide

private lemma gate_rot_pickA : ∀ v w z : ZMod 2, gate (rot (pickA v w)) 0 z = w := by decide

private lemma gate_pickB : ∀ v w : ZMod 2, gate (pickB v w) 1 1 = v := by decide

private lemma gate_rot_pickB : ∀ v w z : ZMod 2, gate (rot (pickB v w)) 0 z = w := by decide

private lemma solve_zero : ∀ a b : ZMod 2, a + (a + b) + b = 0 := by decide

private lemma solve_one : ∀ a b : ZMod 2, a + (1 + a + b) + b = 1 := by decide

/-- The data that hide a code `2` for three ticks from a given strategy. -/
private lemma not_resolves_three_aux {σ : List (Bits d) → Bits d} {p n : Bits d} (k : ZMod d)
    (a : ZMod 3) (u : Word d) (N : Bits d) (hk : u k = 2)
    (hN : ∀ j, p j + gate (u j) (n (j + 1)) (n (j + 2)) + σ [n, p] j = N j)
    (hy0 : n (k + 1) = wave a 0) (hy1 : N (k + 1) = wave a 1)
    (hy2 : n (k + 1) + gate (rot (u (k + 1))) (N (k + 2)) (N (k + 3)) + σ [N, n, p] (k + 1) =
      wave a 2)
    (hz0 : 0 = a - 1 → n (k + 2) = 0) (hz1 : 1 = a - 1 → N (k + 2) = 0)
    (hz2 : 2 = a - 1 → n (k + 2) + gate (rot (u (k + 2))) (N (k + 3)) (N (k + 4)) +
      σ [N, n, p] (k + 2) = 0) :
    ¬ Resolves gates turn σ p n 3 := by
  have x1 : pos gates turn σ (p, n, u) 1 = n := rfl
  have x2 : pos gates turn σ (p, n, u) 2 = N := by
    funext j
    rw [pos_bit]
    exact hN j
  have hist : (play gates turn σ (p, n, u) 1).1 = [N, n, p] := by rw [← x2]; rfl
  have x3 : ∀ j, pos gates turn σ (p, n, u) 3 j =
      n j + gate (rot (u j)) (N (j + 1)) (N (j + 2)) + σ [N, n, p] j := by
    intro j
    have h := pos_bit σ (p, n, u) 1 j
    rw [hist, x1, x2] at h
    exact h
  have a1 : k + 1 + 1 = k + 2 := by ring
  have a2 : k + 1 + 2 = k + 3 := by ring
  have a3 : k + 2 + 1 = k + 3 := by ring
  have a4 : k + 2 + 2 = k + 4 := by ring
  refine not_resolves_of_wave u k a hk ?_ ?_
  · intro t ht
    interval_cases t
    · simpa [x1] using hy0
    · simpa [x2] using hy1
    · have h := x3 (k + 1)
      rw [a1, a2, hy2] at h
      simpa using h
  · intro t ht hta
    interval_cases t
    · exact hz0 (by simpa using hta)
    · rw [x2]; exact hz1 (by simpa using hta)
    · have h := x3 (k + 2)
      rw [a3, a4, hz2 (by simpa using hta)] at h
      exact h

private lemma bit_ne_zero : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide

/-- A public word that is neither `0` nor `1` has a cyclic block `10`. -/
private lemma exists_drop [NeZero d] {n : Bits d} (h0 : n ≠ 0) (h1 : n ≠ 1) :
    ∃ k, n (k + 1) = 1 ∧ n (k + 2) = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  apply h1
  have key : ∀ i : ℕ, n (j + i) = 1 := by
    intro i
    induction i with
    | zero => simpa using bit_ne_zero _ hj
    | succ i ih =>
      have h2 := bit_ne_zero _ (hcon (j + i - 1) (by simpa using ih))
      rw [show j + (i : ZMod d) - 1 + 2 = j + ((i + 1 : ℕ) : ZMod d) by push_cast; ring] at h2
      exact h2
  funext l
  have h2 := key (l - j).val
  rw [ZMod.natCast_zmod_val] at h2
  simpa using h2

private lemma natCast_ne_zero {i : ℕ} (hi : 0 < i) (hid : i < d) : (i : ZMod d) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hi hid

private lemma not_resolves_three_of_drop (hd : 3 ≤ d) (σ : List (Bits d) → Bits d) (p : Bits d)
    {n : Bits d} {k : ZMod d} (h1 : n (k + 1) = 1) (h2 : n (k + 2) = 0) :
    ¬ Resolves gates turn σ p n 3 := by
  have c1 : (1 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 1) (by omega) (by omega)
  have c2 : (2 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 2) (by omega) (by omega)
  have k1 : k + 1 ≠ k := fun h => c1 (by linear_combination h)
  have k2 : k + 2 ≠ k := fun h => c2 (by linear_combination h)
  have k3 : k + 2 ≠ k + 1 := fun h => c1 (by linear_combination h)
  let e := σ [n, p]
  let N : Bits d := fun j => if j = k then p k + 1 + e k else
    if j = k + 1 then 0 else if j = k + 2 then 0 else p j + e j
  let e' := σ [N, n, p]
  let u : Word d := fun j => if j = k then 2 else
    if j = k + 1 then pickA (p (k + 1) + e (k + 1)) (e' (k + 1)) else
    if j = k + 2 then bitCode (p (k + 2) + e (k + 2)) else 0
  have u1 : u (k + 1) = pickA (p (k + 1) + e (k + 1)) (e' (k + 1)) := by simp [u, k1]
  have u2 : u (k + 2) = bitCode (p (k + 2) + e (k + 2)) := by simp [u, k2, k3]
  have N1 : N (k + 1) = 0 := by simp [N, k1]
  have N2 : N (k + 2) = 0 := by simp [N, k2, k3]
  have a1 : k + 1 + 1 = k + 2 := by ring
  refine not_resolves_three_aux k 1 u N (by simp [u]) ?_ (by rw [h1]; decide) (by rw [N1]; decide)
    ?_ (fun _ => h2) (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
  · intro j
    by_cases j0 : j = k
    · subst j0
      have : u j = 2 := by simp [u]
      rw [this, h1]
      simp [N, gate, e]
    by_cases j1 : j = k + 1
    · subst j1
      rw [u1, N1, a1, h2, gate_pickA]
      exact solve_zero _ _
    by_cases j2 : j = k + 2
    · subst j2
      rw [u2, N2, gate_bitCode]
      exact solve_zero _ _
    · have : u j = 0 := by simp [u, j0, j1, j2]
      rw [this]
      simp [N, j0, j1, j2, gate, e]
  · rw [u1, N2, gate_rot_pickA, h1]
    have : ∀ b : ZMod 2, 1 + b + b = wave 1 2 := by decide
    exact this _

private lemma not_resolves_three_of_one (hd : 3 ≤ d) (σ : List (Bits d) → Bits d) (p : Bits d) :
    ¬ Resolves gates turn σ p 1 3 := by
  have c1 : (1 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 1) (by omega) (by omega)
  have c2 : (2 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 2) (by omega) (by omega)
  have c3 : (2 : ZMod d) ≠ 1 := fun h => c1 (by linear_combination h)
  let e := σ [1, p]
  let N : Bits d := fun j => if j = 0 then p 0 + 1 + e 0 else
    if j = 1 then 1 else if j = 2 then 0 else p j + e j
  let e' := σ [N, 1, p]
  let u : Word d := fun j => if j = 0 then 2 else
    if j = 1 then pickB (1 + p 1 + e 1) (1 + e' 1) else
    if j = 2 then bitCode (p 2 + e 2) else 0
  have u1 : u 1 = pickB (1 + p 1 + e 1) (1 + e' 1) := by simp [u, c1]
  have u2 : u 2 = bitCode (p 2 + e 2) := by simp [u, c2, c3]
  have N1 : N 1 = 1 := by simp [N, c1]
  have N2 : N 2 = 0 := by simp [N, c2, c3]
  refine not_resolves_three_aux 0 2 u N (by simp [u]) ?_ (by rw [Pi.one_apply]; decide)
    (by rw [zero_add, N1]; decide) ?_ (fun h => absurd h (by decide))
    (fun _ => by rw [zero_add, N2]) (fun h => absurd h (by decide))
  · intro j
    rw [Pi.one_apply, Pi.one_apply]
    by_cases j0 : j = 0
    · subst j0
      have : u 0 = 2 := by simp [u]
      rw [this]
      simp [N, gate, e]
    by_cases j1 : j = 1
    · subst j1
      rw [u1, N1, gate_pickB]
      exact solve_one _ _
    by_cases j2 : j = 2
    · subst j2
      rw [u2, N2, gate_bitCode]
      exact solve_zero _ _
    · have : u j = 0 := by simp [u, j0, j1, j2]
      rw [this]
      simp [N, j0, j1, j2, gate, e]
  · rw [zero_add, zero_add, u1, N2, gate_rot_pickB, Pi.one_apply]
    have : ∀ b : ZMod 2, 1 + (1 + b) + b = wave 2 2 := by decide
    exact this _

private lemma not_resolves_three_of_zero (hd : 4 ≤ d) (σ : List (Bits d) → Bits d) (p : Bits d) :
    ¬ Resolves gates turn σ p 0 3 := by
  have c1 : (1 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 1) (by omega) (by omega)
  have c2 : (2 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 2) (by omega) (by omega)
  have c3 : (3 : ZMod d) ≠ 0 := by
    simpa using natCast_ne_zero (d := d) (i := 3) (by omega) (by omega)
  have c21 : (2 : ZMod d) ≠ 1 := fun h => c1 (by linear_combination h)
  have c31 : (3 : ZMod d) ≠ 1 := fun h => c2 (by linear_combination h)
  have c32 : (3 : ZMod d) ≠ 2 := fun h => c1 (by linear_combination h)
  let e := σ [0, p]
  let N : Bits d := fun j => if j = 0 then p 0 + e 0 else
    if j = 1 then 1 else if j = 2 then 0 else if j = 3 then 0 else p j + e j
  let e' := σ [N, 0, p]
  let u : Word d := fun j => if j = 0 then 2 else
    if j = 1 then pickA (1 + p 1 + e 1) (1 + e' 1) else
    if j = 2 then pickA (p 2 + e 2) (e' 2) else
    if j = 3 then bitCode (p 3 + e 3) else 0
  have u1 : u 1 = pickA (1 + p 1 + e 1) (1 + e' 1) := by simp [u, c1]
  have u2 : u 2 = pickA (p 2 + e 2) (e' 2) := by simp [u, c2, c21]
  have u3 : u 3 = bitCode (p 3 + e 3) := by simp [u, c3, c31, c32]
  have N1 : N 1 = 1 := by simp [N, c1]
  have N2 : N 2 = 0 := by simp [N, c2, c21]
  have N3 : N 3 = 0 := by simp [N, c3, c31, c32]
  refine not_resolves_three_aux 0 0 u N (by simp [u]) ?_ (by rw [Pi.zero_apply]; decide)
    (by rw [zero_add, N1]; decide) ?_ (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun _ => ?_)
  · intro j
    rw [Pi.zero_apply, Pi.zero_apply]
    by_cases j0 : j = 0
    · subst j0
      have : u 0 = 2 := by simp [u]
      rw [this]
      simp [N, gate, e]
    by_cases j1 : j = 1
    · subst j1
      rw [u1, N1, gate_pickA]
      exact solve_one _ _
    by_cases j2 : j = 2
    · subst j2
      rw [u2, N2, gate_pickA]
      exact solve_zero _ _
    by_cases j3 : j = 3
    · subst j3
      rw [u3, N3, gate_bitCode]
      exact solve_zero _ _
    · have : u j = 0 := by simp [u, j0, j1, j2, j3]
      rw [this]
      simp [N, j0, j1, j2, j3, gate, e]
  · rw [zero_add, zero_add, u1, N2, gate_rot_pickA, Pi.zero_apply]
    have : ∀ b : ZMod 2, 0 + (1 + b) + b = wave 0 2 := by decide
    exact this _
  · rw [zero_add, zero_add, u2, N3, gate_rot_pickA, Pi.zero_apply]
    have : ∀ b : ZMod 2, 0 + b + b = 0 := by decide
    exact this _

/-- **Three ticks never suffice, even with feedback**, for `d ≥ 3` axes and `n ≠ 0`, and for `d ≥ 4`
axes and every `n`. -/
private theorem not_resolves_three (σ : List (Bits d) → Bits d) (p n : Bits d)
    (hd : 3 ≤ d ∧ n ≠ 0 ∨ 4 ≤ d) : ¬ Resolves gates turn σ p n 3 := by
  have hd3 : 3 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  by_cases h0 : n = 0
  · subst h0
    exact not_resolves_three_of_zero (hd.resolve_left fun h => h.2 rfl) σ p
  by_cases h1 : n = 1
  · subst h1
    exact not_resolves_three_of_one hd3 σ p
  · obtain ⟨k, hk1, hk2⟩ := exists_drop h0 h1
    exact not_resolves_three_of_drop hd3 σ p hk1 hk2

private lemma not_resolves_two (σ : List (Bits 3) → Bits 3) (p : Bits 3) :
    ¬ Resolves gates turn σ p 0 2 := by
  intro h
  let u : Word 3 := fun j => if j = 1 then bitCode (1 + p 1 + σ [0, p] 1) else 0
  have huu : u = Function.update u 0 2 := by
    apply h
    refine (record_eq_iff σ p 0 _ _ 2).2 fun t ht => ?_
    funext j
    simp only [gates, turn_iterate]
    by_cases hj : j = 0
    · subst hj
      rw [Function.update_self]
      have u0 : u 0 = 0 := rfl
      rw [u0]
      interval_cases t
      · rfl
      · have h1 := pos_bit σ (p, 0, u) 0 (0 + 1)
        have u1 : ((p, 0, u) : State 3).2.2 (0 + 1) = bitCode (1 + p 1 + σ [0, p] 1) := rfl
        rw [Function.iterate_zero_apply, u1, gate_bitCode] at h1
        have h2 : pos gates turn σ (p, 0, u) (1 + 1) (0 + 1) = 1 := h1.trans (solve_one _ _)
        rw [h2]
        rfl
    · rw [Function.update_of_ne hj]
  have h1 := congrFun huu 0
  rw [Function.update_self] at h1
  exact absurd h1 (by change (0 : Fin 4) ≠ 2; decide)

/-- **The exact number of ticks with feedback for `d ≥ 4` axes is four**, for every `(p, n)`. -/
private theorem isLeast_adaptive_of_four_le (hd : 4 ≤ d) (p n : Bits d) :
    IsLeast {L | ∃ σ, Resolves gates turn σ p n L} 4 := by
  refine ⟨⟨feedback, feedback_resolves_four p n⟩, ?_⟩
  rintro L ⟨σ, h⟩
  by_contra hL
  exact not_resolves_three σ p n (Or.inr hd) (h.mono (by omega))

/-- **The exact number of ticks with feedback for three axes**: `3` if `n = 000`, else `4`. -/
private theorem isLeast_adaptive_three (p n : Bits 3) :
    IsLeast {L | ∃ σ, Resolves gates turn σ p n L} (if n = 0 then 3 else 4) := by
  split_ifs with h0
  · subst h0
    refine ⟨⟨_, three_resolves_three_of_zero p (fun t => if t = 0 then p + 1 else 1) rfl rfl⟩, ?_⟩
    rintro L ⟨σ, h⟩
    by_contra hL
    exact not_resolves_two σ p (h.mono (by omega))
  · refine ⟨⟨feedback, feedback_resolves_four p n⟩, ?_⟩
    rintro L ⟨σ, h⟩
    by_contra hL
    exact not_resolves_three σ p n (Or.inl ⟨le_rfl, h0⟩) (h.mono (by omega))

/-- **The exact number of preset ticks for three axes**: `3` if `n = 000`, else `4`. Feedback does
not help. -/
private theorem isLeast_preset_three (p n : Bits 3) :
    IsLeast {L | ∃ E : ℕ → Bits 3, Resolves gates turn (preset E) p n L}
      (if n = 0 then 3 else 4) := by
  refine ⟨?_, fun L ⟨E, h⟩ => (isLeast_adaptive_three p n).2 ⟨_, h⟩⟩
  split_ifs with h0
  · subst h0
    exact ⟨_, three_resolves_three_of_zero p (fun t => if t = 0 then p + 1 else 1) rfl rfl⟩
  · exact ⟨_, three_resolves_four p n (fun t => if t = 0 then p else if t = 1 then 0 else n)
      rfl rfl rfl⟩

/-- **The preset number for `d ≥ 4` axes is four or five**, for every `(p, n)`. -/
private theorem isLeast_preset_of_four_le (hd : 4 ≤ d) (p n : Bits d) :
    IsLeast {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L} 4 ∨
      IsLeast {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L} 5 := by
  have low : ∀ L ∈ {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L}, 4 ≤ L :=
    fun L ⟨E, h⟩ => (isLeast_adaptive_of_four_le hd p n).2 ⟨_, h⟩
  by_cases h4 : ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n 4
  · exact Or.inl ⟨h4, low⟩
  · refine Or.inr ⟨⟨_, resolves_five p n (fun t => if t = 0 then p else if t = 2 then n else 0)
      rfl rfl rfl rfl⟩, ?_⟩
    rintro L ⟨E, h⟩
    by_contra hL
    exact h4 ⟨E, h.mono (by omega)⟩

/-- **Upper bounds on every ring.** For every number of axes and every `(p, n)`, each preset flux
word that starts with `p, 0, n, 0` determines the private word in five ticks, and the strategy
`feedback`, which plays `p`, then `0`, then a flux computed from the first three public positions,
determines it in four ticks. -/
theorem reading_upper_bounds (p n : Bits d) :
    (∀ E : ℕ → Bits d, E 0 = p → E 1 = 0 → E 2 = n → E 3 = 0 →
      Resolves gates turn (preset E) p n 5) ∧ Resolves gates turn feedback p n 4 :=
  ⟨fun E h0 h1 h2 h3 => resolves_five p n E h0 h1 h2 h3, feedback_resolves_four p n⟩

/-- **The reading time for three axes.** For `d = 3` each preset word starting with `p, 0, n`
resolves `(p, n)` in four ticks; if `n = 000`, each preset word starting with `p + 111, 111`
resolves it in three ticks. The least number of ticks is `3` if `n = 000` and `4` otherwise, both
over all adaptive strategies and over preset words. -/
theorem readingTime_three (p n : Bits 3) :
    (∀ E : ℕ → Bits 3, E 0 = p → E 1 = 0 → E 2 = n → Resolves gates turn (preset E) p n 4) ∧
    (n = 0 → ∀ E : ℕ → Bits 3, E 0 = p + 1 → E 1 = 1 → Resolves gates turn (preset E) p n 3) ∧
    IsLeast {L | ∃ σ, Resolves gates turn σ p n L} (if n = 0 then 3 else 4) ∧
    IsLeast {L | ∃ E : ℕ → Bits 3, Resolves gates turn (preset E) p n L}
      (if n = 0 then 3 else 4) :=
  ⟨fun E h0 h1 h2 => three_resolves_four p n E h0 h1 h2,
    fun hn E h0 h1 => hn ▸ three_resolves_three_of_zero p E h0 h1,
    isLeast_adaptive_three p n, isLeast_preset_three p n⟩

/-- **The reading time for `d ≥ 4` axes.** For every `(p, n)` the least number of ticks over all
adaptive strategies is `4`, and the least number of ticks over preset words is `4` or `5`. -/
theorem readingTime_of_four_le (hd : 4 ≤ d) (p n : Bits d) :
    IsLeast {L | ∃ σ, Resolves gates turn σ p n L} 4 ∧
    (IsLeast {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L} 4 ∨
      IsLeast {L | ∃ E : ℕ → Bits d, Resolves gates turn (preset E) p n L} 5) :=
  ⟨isLeast_adaptive_of_four_le hd p n, isLeast_preset_of_four_le hd p n⟩

end Bounds

end D5.S3.ObserverMemory.FeistelCells.ReadingTime
