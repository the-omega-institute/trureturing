/- GID: D5/S3/ObserverMemory/FeistelCells/FluxOne
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/FeistelCells/FluxOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A constant flux makes the ring cell observable exactly when it is the all-ones word. -/

import D5.S3.ObserverMemory.FeistelCells.ConstantFlux
import Mathlib.Data.Nat.Periodic

/-!
# Constant flux: only the flux `1` shows every state

* `ambiguousAxes_one`: under the constant flux `1 = 1^d` no axis of any state is ambiguous.
* `constantFlux_observable_iff`: for `d ≥ 2` axes the single-letter system of a constant flux `E`
  has injective behaviour exactly if `E = 1`, and a map other than the identity that preserves
  `(p, n)` and commutes with the tick of `E` exists exactly if `E ≠ 1`.

For a flux `E ≠ 1` an explicit orbit of period three hides the code of one axis. For the flux `1`
one follows an ambiguous axis once around the ring. The filter `K s t = s t + s (t + 2) + s (t + 4)`
satisfies `K ∘ (1 + T²) = 1 + T⁶` for the time shift `T`, so that it turns the recursion of an axis
into a statement about one residue class of times modulo three. The property `Good` passes from each
axis to the previous one, and it fails for the axis two places after an ambiguous one.
-/

set_option autoImplicit false

namespace D5.S3.ObserverMemory.FeistelCells.FluxOne

open D5.S3.ObserverMemory.Prediction.ControlledBehaviorUniversality
open D5.S3.ObserverMemory.FeistelCells.Indistinguishability
open D5.S3.ObserverMemory.FeistelCells.ConstantFlux

section Filter

/-- The filter `K s t = s t + s (t + 2) + s (t + 4)` on bit sequences. -/
private def K : (ℕ → ZMod 2) →+ (ℕ → ZMod 2) where
  toFun s := fun t => s t + s (t + 2) + s (t + 4)
  map_zero' := by funext t; simp
  map_add' s s' := by funext t; simp only [Pi.add_apply]; ring

private lemma K_apply (s : ℕ → ZMod 2) (t : ℕ) : K s t = s t + s (t + 2) + s (t + 4) := rfl

private lemma K_shift (s : ℕ → ZMod 2) (p r t : ℕ) :
    (⇑K)^[r] (fun t => s (t + p)) t = (⇑K)^[r] s (t + p) := by
  induction r generalizing s t with
  | zero => rfl
  | succ r ih =>
    have h : K (fun t => s (t + p)) = fun t => K s (t + p) := by
      funext t
      simp only [K_apply]
      rw [add_right_comm t 2 p, add_right_comm t 4 p]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, ih]

private lemma K_const (v : ZMod 2) (r : ℕ) : (⇑K)^[r] (fun _ => v) = fun _ => v := by
  have h : K (fun _ => v) = fun _ => v := by
    funext t
    have h1 : ∀ v : ZMod 2, v + v + v = v := by decide
    exact h1 v
  exact Function.iterate_fixed h r

private lemma K_periodic {s : ℕ → ZMod 2} {p : ℕ} (hs : Function.Periodic s p) (r : ℕ) :
    Function.Periodic ((⇑K)^[r] s) p := by
  intro t
  rw [← K_shift, show (fun t => s (t + p)) = s from funext hs]

private lemma K_wave (a : ZMod 3) : K (fun t : ℕ => wave a (t : ZMod 3)) = 0 := by
  funext t
  simp only [K_apply, Pi.zero_apply]
  push_cast
  have h : ∀ a τ : ZMod 3, wave a τ + wave a (τ + 2) + wave a (τ + 4) = 0 := by decide
  exact h a t

private lemma cast_add_period (t m : ℕ) : ((t + 3 * 2 ^ m : ℕ) : ZMod 3) = t := by
  have h : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
  rw [Nat.cast_add, Nat.cast_mul, h, zero_mul, add_zero]

/-- A sequence of period `3 * 2 ^ m` that lives on one residue class modulo three vanishes if a
positive power of the filter kills it on some residue class. -/
private lemma eq_zero_of_K_eq_zero (e c : ZMod 3) (r m : ℕ) : ∀ u : ℕ → ZMod 2,
    Function.Periodic u (3 * 2 ^ m) → (∀ t : ℕ, (t : ZMod 3) ≠ e → u t = 0) →
    (∀ t : ℕ, (t : ZMod 3) = c → (⇑K)^[r + 1] u t = 0) → ∀ t, u t = 0 := by
  induction m with
  | zero =>
    intro u hp hs hK
    have hu : ∀ t : ℕ, u t = if (t : ZMod 3) = e then u e.val else 0 := by
      intro t
      split_ifs with h
      · have h1 : u (t % 3) = u t := Function.Periodic.map_mod_nat (by simpa using hp) t
        rw [← h, ZMod.val_natCast, h1]
      · exact hs t h
    have hK1 : K u = fun _ => u e.val := by
      funext t
      rw [K_apply, hu t, hu (t + 2), hu (t + 4)]
      push_cast
      have key : ∀ (τ e : ZMod 3) (v : ZMod 2), (if τ = e then v else 0) +
          (if τ + 2 = e then v else 0) + (if τ + 4 = e then v else 0) = v := by decide
      exact key t e _
    have h0 : u e.val = 0 := by
      have h := hK c.val (ZMod.natCast_zmod_val c)
      rw [Function.iterate_succ_apply, hK1, K_const] at h
      exact h
    intro t
    rw [hu t, h0, ite_self]
  | succ m ih =>
    intro u hp hs hK
    have h1 := ih (fun t => u (t + 3 * 2 ^ m) + u t) ?_ ?_ ?_
    · exact ih u (fun t => CharTwo.add_eq_zero.1 (h1 t)) hs hK
    · intro t
      have h2 : u (t + 3 * 2 ^ m + 3 * 2 ^ m) = u t := by
        rw [← hp t]
        congr 1
        ring
      simp only [h2]
      exact add_comm _ _
    · intro t ht
      rw [hs t ht, hs _ (by rwa [cast_add_period]), add_zero]
    · intro t ht
      have h3 : (fun t => u (t + 3 * 2 ^ m) + u t) = (fun t => u (t + 3 * 2 ^ m)) + u := rfl
      rw [h3, iterate_map_add, Pi.add_apply, K_shift, hK t ht,
        hK _ (by rwa [cast_add_period]), add_zero]

/-- Sequences of period `3 * 2 ^ (m + 1)` such that no power of the filter makes them constant on a
residue class modulo three. -/
private structure Good (s : ℕ → ZMod 2) : Prop where
  per : ∃ m, Function.Periodic s (3 * 2 ^ (m + 1))
  ne_const : ∀ (r : ℕ) (c : ZMod 3) (v : ZMod 2),
    ¬ ∀ t : ℕ, (t : ZMod 3) = c → (⇑K)^[r] s t = v

private lemma good_of_recursion {x g : ℕ → ZMod 2} {m : ℕ}
    (hg : Function.Periodic g (3 * 2 ^ (m + 1)))
    (hx : ∀ t, x (t + 2) = x t + g (t + 1) + 1)
    (hK : ∀ (r : ℕ) (c : ZMod 3), ¬ ∀ t : ℕ, (t : ZMod 3) = c → (⇑K)^[r + 1] g t = 1) :
    Good x := by
  have char : ∀ a b c : ZMod 2, a + b + c + (a + b + c) = 0 := by decide
  constructor
  · refine ⟨m + 1, fun t => ?_⟩
    have h2 : ∀ t, x (t + 2 + 3 * 2 ^ (m + 1)) + x (t + 2) = x (t + 3 * 2 ^ (m + 1)) + x t := by
      intro t
      have h3 := hx (t + 3 * 2 ^ (m + 1))
      have h4 : g (t + 3 * 2 ^ (m + 1) + 1) = g (t + 1) := by
        rw [add_right_comm]; exact hg (t + 1)
      rw [h4, add_right_comm] at h3
      rw [h3, hx t]
      have h5 : ∀ a b g : ZMod 2, a + g + 1 + (b + g + 1) = a + b := by decide
      exact h5 _ _ _
    have h6 : ∀ i t, x (t + 2 * i + 3 * 2 ^ (m + 1)) + x (t + 2 * i) =
        x (t + 3 * 2 ^ (m + 1)) + x t := by
      intro i
      induction i with
      | zero => intro t; simp
      | succ i ih =>
        intro t
        rw [← ih t, ← h2 (t + 2 * i)]
        rfl
    have h7 := h6 (3 * 2 ^ m) t
    have h8 : 2 * (3 * 2 ^ m) = 3 * 2 ^ (m + 1) := by ring
    rw [h8] at h7
    have h9 : t + 3 * 2 ^ (m + 1 + 1) = t + 3 * 2 ^ (m + 1) + 3 * 2 ^ (m + 1) := by ring
    rw [h9]
    have h10 : ∀ a b c : ZMod 2, a + b = b + c → a = c := by decide
    exact h10 _ _ _ h7
  · intro r c v hv
    have h1 : ∀ t, x (t + 6) + x t = K (fun t => g (t + 1)) t + 1 := by
      intro t
      rw [K_apply, show t + 6 = t + 4 + 2 from rfl, hx, show t + 4 = t + 2 + 2 from rfl, hx, hx]
      have h2 : ∀ a b c d : ZMod 2, a + b + 1 + c + 1 + d + 1 + a = b + c + d + 1 := by decide
      exact h2 _ _ _ _
    have h3 : ∀ t : ℕ, (t : ZMod 3) = c → (⇑K)^[r + 1] g (t + 1) = 1 := by
      intro t ht
      have h4 : (fun t => x (t + 6)) + x = K (fun t => g (t + 1)) + fun _ => 1 := funext h1
      have h5 := congrFun (congrArg (⇑K)^[r] h4) t
      rw [iterate_map_add, iterate_map_add, Pi.add_apply, Pi.add_apply, K_shift, K_const,
        hv t ht, hv (t + 6) (by
          rw [← ht, Nat.cast_add]
          have h6 : ((6 : ℕ) : ZMod 3) = 0 := by decide
          rw [h6, add_zero]), ← Function.iterate_succ_apply, K_shift] at h5
      have h7 : ∀ v b : ZMod 2, v + v = b + 1 → b = 1 := by decide
      exact h7 _ _ h5
    refine hK r (c + 1) fun t ht => ?_
    rcases t with _ | t
    · have h8 := K_periodic hg (r + 1) 0
      rw [← h8, zero_add]
      have h9 : 3 * 2 ^ (m + 1) - 1 + 1 = 3 * 2 ^ (m + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num)))
      rw [← h9]
      refine h3 _ ?_
      have h10 := cast_add_period 0 (m + 1)
      rw [zero_add, ← h9, Nat.cast_succ] at h10
      exact add_right_cancel (h10.trans ht)
    · refine h3 t ?_
      rw [Nat.cast_succ] at ht
      exact add_right_cancel ht

private lemma good_wave_recursion {x : ℕ → ZMod 2} (a : ZMod 3)
    (hx : ∀ t : ℕ, x (t + 2) = x t + wave a ((t + 1 : ℕ) : ZMod 3) + 1) : Good x := by
  refine good_of_recursion (g := fun t : ℕ => wave a (t : ZMod 3)) (m := 0) ?_ hx fun r c h => ?_
  · intro t
    simp only
    rw [cast_add_period]
  · have h1 := h c.val (ZMod.natCast_zmod_val c)
    rw [Function.iterate_succ_apply, K_wave, iterate_map_zero] at h1
    exact absurd (show (0 : ZMod 2) = 1 from h1) (by decide)

/-- One step around the ring: if the next axis is good and the one after it has a period
`3 * 2 ^ (m + 1)`, then the axis itself is good. -/
private lemma good_step {x y z : ℕ → ZMod 2} (m : Fin 4) (hy : Good y)
    (hz : ∃ m, Function.Periodic z (3 * 2 ^ (m + 1)))
    (hx : ∀ t, x (t + 2) = x t + gate (rot^[t + 1] m) (y (t + 1)) (z (t + 1)) + 1) : Good x := by
  obtain ⟨m₁, h1⟩ := hy.per
  obtain ⟨m₂, h2⟩ := hz
  have hy' : Function.Periodic y (3 * 2 ^ (m₁ + m₂ + 1)) := by
    have h3 := h1.nsmul (2 ^ m₂)
    rwa [smul_eq_mul, show (2 ^ m₂ : ℕ) * (3 * 2 ^ (m₁ + 1)) = 3 * 2 ^ (m₁ + m₂ + 1) by ring] at h3
  have hz' : Function.Periodic z (3 * 2 ^ (m₁ + m₂ + 1)) := by
    have h3 := h2.nsmul (2 ^ m₁)
    rwa [smul_eq_mul, show (2 ^ m₁ : ℕ) * (3 * 2 ^ (m₂ + 1)) = 3 * 2 ^ (m₁ + m₂ + 1) by ring] at h3
  rcases code_orbits.2.2.1 m with rfl | ⟨e, rfl⟩
  · refine good_of_recursion (g := y) hy' (fun t => ?_) fun r c => hy.ne_const (r + 1) c 1
    rw [hx, code_orbits.1,
      show ∀ y z : ZMod 2, gate 2 y z = y from fun _ _ => rfl]
  · let g : ℕ → ZMod 2 := fun t => gate (cyc (e - (t : ZMod 3))) (y t) (z t)
    have hg : Function.Periodic g (3 * 2 ^ (m₁ + m₂ + 1)) := by
      intro t
      simp only [g]
      rw [cast_add_period, hy' t, hz' t]
    refine good_of_recursion (g := g) hg (fun t => ?_) fun r c hc => ?_
    · rw [hx, code_orbits.2.1]
    have c3 : ((3 : ℕ) : ZMod 3) = 0 := ZMod.natCast_self 3
    have hp : ∀ t, g (t + 3) = g t := by
      intro t
      have h3 := eq_zero_of_K_eq_zero (e + 2) c r (m₁ + m₂ + 1) (fun t => g (t + 3) + g t)
        ?_ ?_ ?_ t
      · exact CharTwo.add_eq_zero.1 h3
      · intro t
        simp only
        rw [add_right_comm t _ 3, hg, hg]
      · intro t ht
        simp only [g]
        rw [Nat.cast_add, c3, add_zero]
        have key : ∀ e τ : ZMod 3, τ ≠ e + 2 → ∀ y z y' z' : ZMod 2,
            gate (cyc (e - τ)) y z + gate (cyc (e - τ)) y' z' = 0 := by decide
        exact key e t ht _ _ _ _
      · intro t ht
        have h4 : (fun t => g (t + 3) + g t) = (fun t => g (t + 3)) + g := rfl
        rw [h4, iterate_map_add, Pi.add_apply, K_shift, hc t ht,
          hc _ (by rw [Nat.cast_add, c3, add_zero, ht])]
        decide
    have hval : ∀ t : ℕ, (t : ZMod 3) = e + 2 → g t = 1 + y t * z t := by
      intro t ht
      simp only [g, ht]
      have key : ∀ e : ZMod 3, ∀ y z, gate (cyc (e - (e + 2))) y z = 1 + y * z := by decide
      exact key e _ _
    have hconst : ∀ t : ℕ, (t : ZMod 3) = e + 2 → g t = g (e + 2).val := by
      intro t ht
      have h5 : g (t % 3) = g t := Function.Periodic.map_mod_nat hp t
      rw [← h5, ← ZMod.val_natCast, ht]
    have h6 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    rcases h6 (g (e + 2).val) with h7 | h7
    · refine hy.ne_const 0 (e + 2) 1 fun t ht => ?_
      have h8 := hval t ht
      rw [hconst t ht, h7] at h8
      have key : ∀ y z : ZMod 2, 0 = 1 + y * z → y = 1 := by decide
      exact key _ _ h8
    · have h9 : g = fun t : ℕ => wave e (t : ZMod 3) := by
        funext t
        by_cases ht : (t : ZMod 3) = e + 2
        · rw [hconst t ht, h7, ht]
          exact (by decide : ∀ e : ZMod 3, (1 : ZMod 2) = wave e (e + 2)) e
        · simp only [g]
          have key : ∀ e τ : ZMod 3, τ ≠ e + 2 → ∀ y z : ZMod 2,
              gate (cyc (e - τ)) y z = wave e τ := by decide
          exact key e t ht _ _
      have h10 := hc c.val (ZMod.natCast_zmod_val c)
      rw [h9, Function.iterate_succ_apply, K_wave, iterate_map_zero] at h10
      exact absurd (show (0 : ZMod 2) = 1 from h10) (by decide)

end Filter

section FluxOne

variable {d : ℕ}

private lemma iter_previous (E : Bits d) (s : State d) (t : ℕ) :
    ((ringTick E)^[t + 1] s).1 = ((ringTick E)^[t] s).2.1 := by
  rw [Function.iterate_succ_apply']; rfl

private lemma iter_position (E : Bits d) (s : State d) (t : ℕ) (k : ZMod d) :
    ((ringTick E)^[t + 1] s).2.1 k = ((ringTick E)^[t] s).1 k +
      gate (rot^[t] (s.2.2 k)) (((ringTick E)^[t] s).2.1 (k + 1))
        (((ringTick E)^[t] s).2.1 (k + 2)) + E k := by
  rw [Function.iterate_succ_apply', ← code_orbits.2.2.2.2 d E s t k]; rfl

private lemma one_ne_zero_axis (hd : 2 ≤ d) : (1 : ZMod d) ≠ 0 := by
  have h : ((1 : ℕ) : ZMod d) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt one_pos (by omega)
  simpa using h

/-- A flux other than `1` hides a code. For `d ≥ 2` axes and every constant flux `E ≠ 1` two
different states have the same record. -/
private theorem exists_ne_sameRecord (hd : 2 ≤ d) {E : Bits d} (hE : E ≠ 1) :
    ∃ s s' : State d, s ≠ s' ∧ SameRecord E s s' := by
  have c1 := one_ne_zero_axis hd
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hE
  have bit : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
  have hk0 : E k = 0 := bit _ hk
  let x : ZMod 3 → Bits d := fun τ j => if j = k + 1 then wave 0 τ else 1 + wave 0 τ
  let c : ZMod 3 → Word d := fun τ j => if j = k ∨ E j = 1 then 2 else cyc (0 - τ)
  let S : ZMod 3 → State d := fun τ => (x (τ - 1), x τ, c τ)
  have k1 : k + 1 ≠ k := fun h => c1 (by linear_combination h)
  have k2 : k + 2 ≠ k + 1 := fun h => c1 (by linear_combination h)
  have step : ∀ τ, ringTick E (S τ) = S (τ + 1) := by
    intro τ
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x τ = x (τ + 1 - 1)
      rw [add_sub_cancel_right]
    · funext j
      change x (τ - 1) j + gate (c τ j) (x τ (j + 1)) (x τ (j + 2)) + E j = x (τ + 1) j
      by_cases h0 : j = k
      · subst h0
        have e1 : ∀ τ : ZMod 3, ∀ z, 1 + wave 0 (τ - 1) + gate 2 (wave 0 τ) z + 0 =
            1 + wave 0 (τ + 1) := by decide
        have e2 : c τ j = 2 := by simp [c]
        simp only [x, e2, hk0, ite_eq_right (Ne.symm k1), ite_eq_left]
        exact e1 τ _
      · have h1 : j + 1 ≠ k + 1 := fun h => h0 (by linear_combination h)
        have h2 : x τ (j + 1) = 1 + wave 0 τ := by simp [x, h1]
        have e1 : ∀ τ : ZMod 3, ∀ z b, wave 0 (τ - 1) + b + gate 2 (1 + wave 0 τ) z + 1 =
            wave 0 (τ + 1) + b := by decide
        have e2 : ∀ τ : ZMod 3, ∀ z b, wave 0 (τ - 1) + b +
            gate (cyc (0 - τ)) (1 + wave 0 τ) z + 0 = wave 0 (τ + 1) + b := by decide
        have h3 : ∀ τ, x τ j = wave 0 τ + (if j = k + 1 then 0 else 1) := by
          intro τ
          simp only [x]
          split_ifs
          · rw [add_zero]
          · rw [add_comm]
        rw [h2, h3, h3]
        by_cases h4 : E j = 1
        · have h5 : c τ j = 2 := by simp [c, h4]
          rw [h4, h5]
          exact e1 τ _ _
        · have h5 : c τ j = cyc (0 - τ) := by simp [c, h4, h0]
          rw [bit _ h4, h5]
          exact e2 τ _ _
    · funext j
      change rot (c τ j) = c (τ + 1) j
      have e1 : ∀ τ : ZMod 3, rot (cyc (0 - τ)) = cyc (0 - (τ + 1)) := by decide
      simp only [c]
      split_ifs
      · rfl
      · exact e1 τ
  have iter : ∀ t : ℕ, (ringTick E)^[t] (S 0) = S t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, step, Nat.cast_succ]
  have hamb : k ∈ ambiguousAxes E (S 0) := by
    refine ⟨0, fun t => ?_, fun t ht => ?_, Or.inl (by simp [S, c])⟩
    · rw [iter]
      simp [S, x]
    · rw [iter]
      change x t (k + 2) = 0
      simp only [x, ite_eq_right k2, ht]
      decide
  refine ⟨S 0, exchange E (S 0) {k}, fun h => ?_,
    ((sameRecord_classes E).1 (S 0)).mapsTo (Set.singleton_subset_iff.2 hamb)⟩
  have h2 : (S 0).2.2 k = 2 := by simp [S, c]
  have h3 := congrArg (fun x : State d => x.2.2 k) h
  simp only [exchange, Set.mem_singleton_iff, h2, ↓reduceIte] at h3
  exact code_orbits.2.2.2.1 _ h3.symm

/-- **Under the constant flux `1` nothing is ambiguous**, for every state on every ring. -/
theorem ambiguousAxes_one [NeZero d] (s : State d) : ambiguousAxes 1 s = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro k ⟨a, ha⟩
  let x : ℕ → ℕ → ZMod 2 := fun j t => ((ringTick 1)^[t] s).2.1 (k + j)
  have hx1 : x 1 = fun t : ℕ => wave a (t : ZMod 3) := by
    funext t
    simp only [x, Nat.cast_one]
    exact ha.next_eq t
  have hx2 : ∀ t : ℕ, (t : ZMod 3) = a - 1 → x 2 t = 0 := by
    intro t ht
    simp only [x, Nat.cast_ofNat]
    exact ha.second_eq t ht
  have hcode := ((ambiguousAt_iff 1 s k a).1 ha).2.2
  have hx0 : Good (x 0) := by
    refine good_wave_recursion a fun t => ?_
    have h1 := hcode (t + 1)
    rw [iter_previous] at h1
    simp only [x, Nat.cast_zero, add_zero]
    have h2 : ∀ a b c : ZMod 2, a + b = c + 1 → a = b + c + 1 := by decide
    exact h2 _ _ _ h1
  have hrec : ∀ j t, x j (t + 2) = x j t +
      gate (rot^[t + 1] (s.2.2 (k + j))) (x (j + 1) (t + 1)) (x (j + 2) (t + 1)) + 1 := by
    intro j t
    simp only [x]
    rw [iter_position, iter_previous, Pi.one_apply, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, ← add_assoc, ← add_assoc]
  have hd : 0 < d := NeZero.pos d
  have hcyc : ∀ j, x (d + j) = x j := by
    intro j
    simp only [x, Nat.cast_add, ZMod.natCast_self, zero_add]
  have hall : ∀ i j, j + i = d → 2 ≤ j →
      Good (x j) ∧ ∃ m, Function.Periodic (x (j + 1)) (3 * 2 ^ (m + 1)) := by
    intro i
    induction i with
    | zero =>
      intro j hj _
      rw [add_zero] at hj
      subst hj
      have h1 := hcyc 0
      rw [add_zero] at h1
      rw [h1, hcyc 1, hx1]
      refine ⟨hx0, 0, fun t => ?_⟩
      simp only
      rw [cast_add_period]
    | succ i ih =>
      intro j hj hj2
      obtain ⟨h1, h2⟩ := ih (j + 1) (by omega) (by omega)
      exact ⟨good_step _ h1 h2 (hrec j), h1.per⟩
  rcases Nat.lt_or_ge d 2 with h1 | h1
  · have hd1 : d = 1 := by omega
    have h2 : x 2 = x 1 := by
      subst hd1
      exact hcyc 1
    have h3 := hx2 (a - 1).val (ZMod.natCast_zmod_val _)
    rw [h2, hx1] at h3
    simp only [ZMod.natCast_zmod_val] at h3
    have h4 : ∀ b : ZMod 3, wave b (b - 1) ≠ 0 := by decide
    exact h4 a h3
  · obtain ⟨h2, -⟩ := hall (d - 2) 2 (by omega) le_rfl
    exact h2.ne_const 0 (a - 1) 0 hx2

private theorem records_separate_iff (hd : 2 ≤ d) (E : Bits d) :
    Function.Injective (controlledBehavior (fun (_ : Unit) => ringTick E) output) ↔ E = 1 := by
  constructor
  · intro h
    by_contra hE
    obtain ⟨s, s', hs, hss⟩ := exists_ne_sameRecord hd hE
    exact hs (h hss)
  · rintro rfl s s' h
    have : NeZero d := ⟨by omega⟩
    obtain ⟨h0, h1⟩ := (sameRecord_iff 1 s s').1 h
    refine Prod.ext ((Prod.ext_iff.1 h0).1) (Prod.ext ((Prod.ext_iff.1 h0).2) ?_)
    funext k
    refine ((h1 k).resolve_right ?_).symm
    rintro ⟨a, ha, -⟩
    have h2 : k ∈ ambiguousAxes 1 s := ⟨a, ha⟩
    rw [ambiguousAxes_one] at h2
    exact h2

/-- **Observability under a constant flux.** On a ring of `d ≥ 2` axes the controlled system with
the single letter `E` has injective behaviour, so that its records separate all states, exactly if
`E = 1`; and a map other than the identity that preserves `(p, n)` and commutes with the tick of `E`
exists exactly if `E ≠ 1`. -/
theorem constantFlux_observable_iff (hd : 2 ≤ d) (E : Bits d) :
    (Function.Injective (controlledBehavior (fun (_ : Unit) => ringTick E) output) ↔ E = 1) ∧
    ((∃ α : State d → State d, α ≠ id ∧ (∀ s, output (α s) = output s) ∧
      ∀ s, α (ringTick E s) = ringTick E (α s)) ↔ E ≠ 1) := by
  refine ⟨records_separate_iff hd E, ?_⟩
  have : NeZero d := ⟨by omega⟩
  rw [exists_commuting_iff, Ne, ← records_separate_iff hd, Function.not_injective_iff]
  exact exists_congr fun s => exists_congr fun s' => and_comm

end FluxOne

end D5.S3.ObserverMemory.FeistelCells.FluxOne
