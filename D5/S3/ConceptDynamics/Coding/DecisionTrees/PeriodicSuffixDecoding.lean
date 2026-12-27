/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/PeriodicSuffixDecoding
   mirror-E: none(waiver:symbolic-trailing-window-threshold)
   anchors: []
   utility: none
   digest: Exact suffix length for decoding a stopped word with a periodic prefix. -/

import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.ModEq

/-! Recovery of a next symbol or stop from an unlabelled trailing window. -/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding

open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

variable {A : Type*}

/-- A trailing window ends at position i, begins no earlier than position one,
and retains its actual length when fewer than k symbols have arrived. -/
def window (z : ℕ → A) (k i : ℕ) : List A :=
  List.ofFn fun j : Fin (min k i) => z (i - min k i + 1 + j.val)

/-- The next symbol, with a separate end-of-word answer at t. -/
def next (z : ℕ → A) (t i : ℕ) : Option A :=
  if i < t then some (z (i + 1)) else none

/-- Value at a position of the cyclic reference word. -/
def phase {p : ℕ} (cycle : Fin p → A) (hp : 0 < p) (i : ℕ) : A :=
  cycle ⟨i % p, Nat.mod_lt _ hp⟩

private theorem phase_same {p : ℕ} {cycle : Fin p → A} {hp : 0 < p} {a b : ℕ}
    (h : a ≡ b [MOD p]) : phase cycle hp a = phase cycle hp b :=
  congrArg cycle (Fin.ext h)

private theorem phase_reflect {p : ℕ} {cycle : Fin p → A} {hp : 0 < p} {a b : ℕ}
    (hc : Function.Injective cycle) (h : phase cycle hp a = phase cycle hp b) :
    a ≡ b [MOD p] :=
  congrArg Fin.val (hc h)

private theorem equal_window_at {z : ℕ → A} {k i j d : ℕ}
    (h : window z k i = window z k j) (hi : d < min k i) (hj : d < min k j) :
    z (i - min k i + 1 + d) = z (j - min k j + 1 + d) := by
  have he := congrArg (fun w : List A => w[d]?) h
  simpa [window, hi, hj] using he

private theorem long_separates {z : ℕ → A} {p r t k : ℕ}
    {cycle : Fin p → A} (hp : 0 < p) (hc : Function.Injective cycle)
    (hpr : p + 2 ≤ r) (ht : t ≤ 2 * r - p)
    (hprefix : ∀ a, 0 < a → a ≤ r → z a = phase cycle hp a)
    (hdeviate : r < t → z (r + 1) ≠ phase cycle hp (r + 1))
    (hk : r - p + 1 ≤ k) {i j : ℕ} (hi : 2 ≤ i) (hj : j ≤ t) (hij : i < j) :
    window z k i ≠ window z k j := by
  intro eq
  have hl : min k i = min k j := by
    simpa [window] using congrArg List.length eq
  have hki : k ≤ i := by omega
  have hkj : k ≤ j := by omega
  have kpos : 0 < k := by omega
  let a := i - k + 1
  let b := j - k + 1
  have ha : 0 < a := by omega
  have hab : a < b := by dsimp [a,b]; omega
  have hb : b ≤ r := by dsimp [b]; omega
  have hfirst : z a = z b := by
    have h := equal_window_at (d := 0) eq (by omega) (by omega)
    simpa [a,b,min_eq_left hki,min_eq_left hkj] using h
  have hphase : a ≡ b [MOD p] :=
    phase_reflect hc ((hprefix a ha (hab.le.trans hb)).symm.trans
      (hfirst.trans (hprefix b (ha.trans hab) hb)))
  have hgap : p ≤ b - a := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' hab.le).mp hphase)
  have hreach : r < j := by dsimp [a,b] at hgap; omega
  let d := r + 1 - b
  have hd : d < k := by dsimp [d,b]; omega
  have he : z (a+d) = z (r+1) := by
    have hr : b + d = r + 1 := by dsimp [d]; omega
    simpa only [min_eq_left hki,min_eq_left hkj, show i - k + 1 = a by rfl,
      show j - k + 1 = b by rfl, hr] using equal_window_at eq
        (show d < min k i by omega) (show d < min k j by omega)
  have hmod := hphase.add_right d
  have hright : b+d = r+1 := by dsimp [d]; omega
  rw [hright] at hmod
  apply hdeviate (hreach.trans_le hj)
  rw [← he, hprefix (a+d) (by omega) (by omega)]
  exact phase_same hmod

private theorem short_collision {z : ℕ → A} {p r t k : ℕ}
    {cycle : Fin p → A} (hp : 0 < p) (hpr : p + 2 ≤ r) (hrt : r ≤ t)
    (hprefix : ∀ a, 0 < a → a ≤ r → z a = phase cycle hp a)
    (hdeviate : r < t → z (r + 1) ≠ phase cycle hp (r + 1))
    (hk : k ≤ r - p) :
    window z k (r-p) = window z k r ∧ next z t (r-p) ≠ next z t r := by
  constructor
  · simp only [window, min_eq_left hk, min_eq_left (hk.trans (Nat.sub_le ..))]
    congr 1
    funext j
    let a := r - p - k + 1 + j.val
    let b := r - k + 1 + j.val
    have hphase : a ≡ b [MOD p] := by
      have h : b = a + p := by dsimp [a,b]; omega
      rw [h]
      simp [Nat.ModEq]
    change z a = z b
    rw [hprefix a (by dsimp [a]; omega) (by dsimp [a]; omega),
      hprefix b (by dsimp [b]; omega) (by dsimp [b]; omega)]
    exact phase_same hphase
  · have hsmall : r-p < t := by omega
    rcases hrt.eq_or_lt with he | hlt
    · subst t
      simp [next, hsmall]
    · have hphase : r-p+1 ≡ r+1 [MOD p] := by
        have h : r+1 = r-p+1+p := by omega
        rw [h]
        simp [Nat.ModEq]
      rw [next, next, ite_eq_left hsmall, ite_eq_left hlt]
      intro he
      have hz := Option.some.inj he
      apply hdeviate hlt
      rw [← hz, hprefix (r-p+1) (by omega) (by omega)]
      exact phase_same hphase

/-- The exact threshold for a single decoder on positions two through the end. -/
theorem exact_window (z : ℕ → A) (p r t k : ℕ) (cycle : Fin p → A)
    (hp : 0 < p) (hc : Function.Injective cycle) (hpr : p + 2 ≤ r)
    (hrt : r ≤ t) (ht : t ≤ 2 * r - p)
    (hprefix : ∀ a, 0 < a → a ≤ r → z a = phase cycle hp a)
    (hdeviate : r < t → z (r + 1) ≠ phase cycle hp (r + 1)) :
    (∃ decode : List A → Option A, ∀ i, 2 ≤ i → i ≤ t →
      decode (window z k i) = next z t i) ↔ r - p + 1 ≤ k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨decode, h⟩
    by_contra! hk
    obtain ⟨he, hn⟩ := short_collision hp hpr hrt hprefix hdeviate (by omega : k ≤ r-p)
    exact hn ((h (r-p) (by omega) (by omega)).symm.trans
      ((congrArg decode he).trans (h r (by omega) hrt)))
  · intro hk
    let D := {i : ℕ // 2 ≤ i ∧ i ≤ t}
    let : Nonempty D := ⟨⟨2, by omega, by omega⟩⟩
    have hi : Function.Injective (fun i : D => window z k i.val) := by
      intro i j he
      have hi := i.property
      have hj := j.property
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact (long_separates hp hc hpr ht hprefix hdeviate hk hi.1 hj.2 h he).elim
      · exact h
      · exact (long_separates hp hc hpr ht hprefix hdeviate hk hj.1 hi.2 h he.symm).elim
    obtain ⟨rec, hrec⟩ := (target_recovery_criterion (fun i : D => window z k i.val)
      (fun i : D => next z t i.val)).1.mpr (fun {x y} h => congrArg (fun d : D => next z t d.val) (hi h))
    exact ⟨rec, fun i hlo hhi => (congrFun hrec (⟨i,hlo,hhi⟩ : D)).symm⟩

end D5.S3.ConceptDynamics.Coding.DecisionTrees.PeriodicSuffixDecoding
