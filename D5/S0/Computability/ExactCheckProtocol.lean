/- GID: D5/S0/Computability/ExactCheckProtocol
   generality: I
   mirror-B: D5/B/S0/Computability/ExactCheckProtocol
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compatible rows characterize valid blocks and give ten labels in three rounds. -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Exact local checks in fixed-action half-duplex blocks

Three rounds in the application mean three rounds before the two directed
pass-bit transmissions. The equivalence below works for any block length.
See Dektiarev, arXiv:2612.14026v1, §§2–5, and Requests #4272. This is the
fixed-action, exact-receipt model only.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.ExactCheckProtocol

/-- A listen action carries the expected bit. -/
inductive Action where
  | send (bit : Bool)
  | listen (expected : Bool)
  deriving DecidableEq

/-- Local actions may depend only on the party's own label and the round. -/
structure Protocol (ι : Type) (d : ℕ) where
  alice : ι → Fin d → Action
  bob : ι → Fin d → Action

/-- Independent arbitrary bits for the two listeners at each round. -/
abbrev Noise (d : ℕ) := Fin d → Bool × Bool

/-- A sender has no receipt to check, even on a collision. A listener
checks the actual message if there is one, and its own noise bit otherwise. -/
def receipt : Action → Action → Bool → Bool
  | .send _, _, _ => true
  | .listen b, .send a, _ => b == a
  | .listen b, .listen _, z => b == z

variable {ι : Type} {d : ℕ}

/-- Each party ANDs its own verdict with the other verdict received in
the two noiseless directed rounds, Alice to Bob and then Bob to Alice. -/
def exchange (a b : Bool) : Bool × Bool := (a && b, b && a)

def outputs (p : Protocol ι d) (i j : ι) (z : Noise d) : Bool × Bool :=
  exchange
    (decide (∀ t, receipt (p.alice i t) (p.bob j t) (z t).1 = true))
    (decide (∀ t, receipt (p.bob j t) (p.alice i t) (z t).2 = true))

/-- A well-defined bit on every ordered input pair, diagonal acceptance,
and a rejecting direction for every off-diagonal unordered pair. -/
def Valid (p : Protocol ι d) : Prop :=
  (∀ i j z z', outputs p i j z = outputs p i j z') ∧
  (∀ i z, outputs p i i z = (true, true)) ∧
  ∀ i j, i ≠ j →
    (∀ z, outputs p i j z = (false, false)) ∨
    (∀ z, outputs p j i z = (false, false))

def bothListen : Action → Action → Bool
  | .listen _, .listen _ => true
  | _, _ => false

def wrongBit : Action → Action → Bool
  | .send a, .listen b => a != b
  | .listen a, .send b => a != b
  | _, _ => false

private def localOK (a b : Action) (z : Bool × Bool) : Prop :=
  receipt a b z.1 = true ∧ receipt b a z.2 = true

private def want : Action → Bool
  | .send b => b
  | .listen b => b

private theorem local_possible (a b : Action) :
    localOK a b (want a, want b) ↔ wrongBit a b ≠ true := by
  unfold localOK
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> decide

private theorem local_necessary (a b : Action) (z : Bool × Bool) :
    localOK a b z → wrongBit a b ≠ true := by
  unfold localOK
  rcases z with ⟨r, s⟩
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> cases r <;> cases s <;> decide

private theorem silence_fails (a b : Action) :
    localOK a b (!(want a), want b) → bothListen a b ≠ true := by
  unfold localOK
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> decide

private theorem local_forced (a b : Action) (z : Bool × Bool) :
    wrongBit a b ≠ true → bothListen a b ≠ true → localOK a b z := by
  unfold localOK
  rcases z with ⟨r, s⟩
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> cases r <;> cases s <;> decide

private theorem exchange_pass (a b : Bool) :
    exchange a b = (true, true) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem exchange_reject (a b : Bool) :
    exchange a b = (false, false) ↔ exchange a b ≠ (true, true) := by
  cases a <;> cases b <;> decide

private theorem passes (p : Protocol ι d) (i j : ι) (z : Noise d) :
    outputs p i j z = (true, true) ↔
    ∀ t, localOK (p.alice i t) (p.bob j t) (z t) := by
  unfold outputs
  rw [exchange_pass, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h t => ⟨h.1 t, h.2 t⟩, fun h => ⟨fun t => (h t).1, fun t => (h t).2⟩⟩

private def bad (p : Protocol ι d) (i j : ι) : Prop :=
  ∃ t, wrongBit (p.alice i t) (p.bob j t) = true

private def quiet (p : Protocol ι d) (i j : ι) : Prop :=
  ∃ t, bothListen (p.alice i t) (p.bob j t) = true

/-- In the absence of a mismatch the adversary can pass all checks. -/
private theorem possible (p : Protocol ι d) (i j : ι) :
    (∃ z, outputs p i j z = (true, true)) ↔ ¬ bad p i j := by
  constructor
  · rintro ⟨z, hz⟩ ⟨t, ht⟩
    exact local_necessary _ _ _ ((passes p i j z).mp hz t) ht
  · intro h
    refine ⟨fun t => (want (p.alice i t), want (p.bob j t)), ?_⟩
    apply (passes p i j _).mpr
    exact fun t => (local_possible _ _).mpr (fun ht => h ⟨t, ht⟩)

private theorem always_yes (p : Protocol ι d) (i j : ι) :
    (∀ z, outputs p i j z = (true, true)) ↔ ¬ bad p i j ∧ ¬ quiet p i j := by
  constructor
  · intro h
    refine ⟨(possible p i j).mp ⟨fun _ => (false, false), h _⟩, ?_⟩
    rintro ⟨t, ht⟩
    let z : Noise d := fun u => (!(want (p.alice i u)), want (p.bob j u))
    exact silence_fails _ _ ((passes p i j z).mp (h z) t) ht
  · rintro ⟨hb, hq⟩ z
    exact (passes p i j z).mpr fun t =>
      local_forced _ _ _ (fun ht => hb ⟨t, ht⟩) (fun ht => hq ⟨t, ht⟩)

private theorem rejects (p : Protocol ι d) (i j : ι) (z : Noise d) :
    outputs p i j z = (false, false) ↔ outputs p i j z ≠ (true, true) := by
  unfold outputs
  exact exchange_reject _ _

private theorem always_no (p : Protocol ι d) (i j : ι) :
    (∀ z, outputs p i j z = (false, false)) ↔ bad p i j := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨z, hz⟩ := (possible p i j).mpr hn
    exact (rejects p i j z).mp (h z) hz
  · intro h z
    apply (rejects p i j z).mpr
    exact fun hz => (possible p i j).mp ⟨z, hz⟩ h

private theorem deterministic (p : Protocol ι d) (i j : ι) :
    (∀ z z', outputs p i j z = outputs p i j z') ↔ (quiet p i j → bad p i j) := by
  constructor
  · intro h hq
    by_contra hn
    obtain ⟨z, hz⟩ := (possible p i j).mpr hn
    exact ((always_yes p i j).mp (fun w => (h w z).trans hz)).2 hq
  · intro h z z'
    by_cases hb : bad p i j
    · have hn := (always_no p i j).mpr hb
      exact (hn z).trans (hn z').symm
    · have hy := (always_yes p i j).mpr ⟨hb, fun hq => hb (h hq)⟩
      exact (hy z).trans (hy z').symm

/-- Diagonal symbols in order S00, S01, S10, S11, A0, A1, B0, B1. -/
def symbol (i : Fin 8) : Action × Action :=
  match i.val with
  | 0 => (.send false, .send false)
  | 1 => (.send false, .send true)
  | 2 => (.send true, .send false)
  | 3 => (.send true, .send true)
  | 4 => (.send false, .listen false)
  | 5 => (.send true, .listen true)
  | 6 => (.listen false, .send false)
  | _ => (.listen true, .send true)

def silent (a b : Fin 8) : Bool := bothListen (symbol a).1 (symbol b).2

def mismatch (a b : Fin 8) : Bool := wrongBit (symbol a).1 (symbol b).2

abbrev Row (d : ℕ) := Fin d → Fin 8

def Silent (u v : Row d) : Prop := ∃ i, silent (u i) (v i) = true

def Mismatch (u v : Row d) : Prop := ∃ i, mismatch (u i) (v i) = true

def Compatible (u v : Row d) : Prop :=
  (Silent u v → Mismatch u v) ∧ (Silent v u → Mismatch v u) ∧
  (Mismatch u v ∨ Mismatch v u)

instance (u v : Row d) : Decidable (Silent u v) := by unfold Silent; infer_instance

instance (u v : Row d) : Decidable (Mismatch u v) := by unfold Mismatch; infer_instance

instance (u v : Row d) : Decidable (Compatible u v) := by unfold Compatible; infer_instance

def Family (w : ι → Row d) : Prop := ∀ i j, i ≠ j → Compatible (w i) (w j)

private theorem diagonal_symbol (a : Fin 8) :
    mismatch a a ≠ true ∧ silent a a ≠ true := by
  fin_cases a <;> decide

private theorem diagonal_row (u : Row d) : ¬ Mismatch u u ∧ ¬ Silent u u := by
  constructor
  · rintro ⟨t, ht⟩
    exact (diagonal_symbol (u t)).1 ht
  · rintro ⟨t, ht⟩
    exact (diagonal_symbol (u t)).2 ht

private theorem compatible_ne {u v : Row d} (h : Compatible u v) : u ≠ v := by
  intro he
  subst v
  exact h.2.2.elim (diagonal_row u).1 (diagonal_row u).1

/-- Decode each side of each column separately, without accessing the
other party's private input. -/
def decoded (w : ι → Row d) : Protocol ι d where
  alice i t := (symbol (w i t)).1
  bob j t := (symbol (w j t)).2

private theorem decoded_valid_iff (w : ι → Row d) : Valid (decoded w) ↔ Family w := by
  constructor
  · rintro ⟨hd, _, hf⟩ i j hij
    exact ⟨(deterministic (decoded w) i j).mp (hd i j),
      (deterministic (decoded w) j i).mp (hd j i),
      (hf i j hij).imp (always_no (decoded w) i j).mp (always_no (decoded w) j i).mp⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      apply (deterministic (decoded w) i j).mpr
      by_cases hij : i = j
      · subst j
        exact fun hq => False.elim ((diagonal_row (w i)).2 hq)
      · exact (h i j hij).1
    · intro i
      exact (always_yes (decoded w) i i).mpr (diagonal_row (w i))
    · intro i j hij
      exact (h i j hij).2.2.imp (always_no (decoded w) i j).mpr
        (always_no (decoded w) j i).mpr

private def indexOf : Action → Action → Fin 8
  | .send false, .send false => 0
  | .send false, .send true => 1
  | .send true, .send false => 2
  | .send true, .send true => 3
  | .send false, .listen _ => 4
  | .send true, .listen _ => 5
  | .listen false, _ => 6
  | .listen true, _ => 7

private theorem recover (a b : Action) :
    wrongBit a b ≠ true → bothListen a b ≠ true → symbol (indexOf a b) = (a, b) := by
  cases a with
  | send x | listen x =>
    cases b with
    | send y | listen y => cases x <;> cases y <;> decide

/-- Validity forces each diagonal action pair into the eight-symbol
alphabet. Decoding the resulting rows recovers the entire protocol. -/
theorem valid_iff_compatible_rows (p : Protocol ι d) :
    Valid p ↔
    ∃ w : ι → Row d, decoded w = p ∧ Function.Injective w ∧ Family w := by
  refine ⟨fun h => ?_, ?_⟩
  · let w : ι → Row d := fun i t => indexOf (p.alice i t) (p.bob i t)
    have he : ∀ i t, symbol (w i t) = (p.alice i t, p.bob i t) := by
      intro i t
      obtain ⟨hb, hq⟩ := (always_yes p i i).mp (h.2.1 i)
      exact recover _ _ (fun ht => hb ⟨t, ht⟩) (fun ht => hq ⟨t, ht⟩)
    have hp : decoded w = p := by
      have ha : (decoded w).alice = p.alice := by
        funext i t
        exact congrArg Prod.fst (he i t)
      have hb : (decoded w).bob = p.bob := by
        funext i t
        exact congrArg Prod.snd (he i t)
      change (⟨(decoded w).alice, (decoded w).bob⟩ : Protocol ι d) = p
      rw [ha, hb]
    have hf := (decoded_valid_iff w).mp (by rw [hp]; exact h)
    refine ⟨w, hp, ?_, hf⟩
    intro i j heq
    by_contra hij
    exact compatible_ne (hf i j hij) heq
  · rintro ⟨w, rfl, _, hf⟩
    exact (decoded_valid_iff w).mpr hf

/-- Each of the five two-round histories is followed by either directed bit. -/
def tenRows (i : Fin 10) (j : Fin 3) : Fin 8 :=
  if j.val = 2 then if i.val < 5 then 4 else 5
  else
    let pair : Fin 8 × Fin 8 :=
      match i.val % 5 with
      | 0 => (0,4)
      | 1 => (2,5)
      | 2 => (4,2)
      | 3 => (5,0)
      | _ => (7,7)
    if j.val = 0 then pair.1 else pair.2

set_option maxHeartbeats 2000000 in
/-- The ten-label protocol is valid on every ordered input pair for all noise. -/
theorem ten_labels_valid : Valid (decoded tenRows) := by
  apply (decoded_valid_iff tenRows).mpr
  unfold Family
  decide +kernel

end D5.S0.Computability.ExactCheckProtocol
