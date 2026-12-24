/- GID: D5/S1/Dynamics/Symbolic/DetectorCompression
   generality: I
   mirror-B: D5/B/S1/Dynamics/Symbolic/DetectorCompression
   mirror-E: none(waiver:finite-monoid-detector-compression)
   anchors: []
   utility: none
   digest: Stabilization of powers characterizes exact recovery from repeated detector covers. -/

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Pairwise

/-! Contributions at a fixed observation of a monoid cellular automaton
commute when they come from distinct initial sites. The detector argument
of trureturing-research #269 gives a compression law. Testing a repeated
single letter also gives the converse. -/

set_option autoImplicit false

namespace D5.S1.Dynamics.Symbolic.DetectorCompression

variable {M : Type} [Monoid M] [DecidableEq M]

/-- Number of occurrences that change the probe when multiplied on its right. -/
def hits (v : M) (l : List M) : ℕ :=
  (l.filter fun x => decide (v * x ≠ v)).length

omit [DecidableEq M] in
private theorem stabilize {x c w : M} {N : ℕ}
    (ha : x ^ N = x ^ (N + 1))
    (hw : c = x * c * w) : x * c = c := by
  have aux : ∀ n : ℕ, ∃ t : M, c = x ^ n * c * t := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨w * t, ?_⟩
      calc
        c = x ^ n * c * t := ht
        _ = x ^ n * (x * c * w) * t := by rw [← hw]
        _ = x ^ (n + 1) * c * (w * t) := by
          simp only [pow_succ, mul_assoc]
  obtain ⟨t, ht⟩ := aux N
  calc
    x * c = x * (x ^ N * c * t) := congrArg (x * ·) ht
    _ = x ^ (N + 1) * c * t := by
      simp only [pow_succ', mul_assoc]
    _ = c := by rw [← ha, ← ht]

private theorem bound {N : ℕ}
    (ha : ∀ x : M, x ^ N = x ^ (N + 1))
    (P y : M) (hy : P * y ≠ P) (l : List M) (c : M) (s : Finset M)
    (hp : c * l.prod = P)
    (hc : ∀ x ∈ l, Commute c x)
    (hl : l.Pairwise Commute)
    (hs : ∀ w : M, c * w ∈ s) :
    hits P l + 1 < s.card := by
  induction l generalizing c s with
  | nil =>
    have hm : c ∈ s := by simpa using hs 1
    have he : c = P := by simpa using hp
    subst c
    simpa [hits] using (Finset.one_lt_card.mpr ⟨P * y, hs y, P, hm, hy⟩)
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
    have hp' : c * x * xs.prod = P := by
      simpa only [List.prod_cons, mul_assoc] using hp
    have hc' : ∀ y ∈ xs, Commute (c * x) y :=
      fun y hy => (hc y (by simp [hy])).mul_left (hx y hy)
    have hs' : ∀ w : M, c * x * w ∈ s := by
      intro w
      rw [mul_assoc]
      exact hs _
    by_cases h : P * x = P
    · simpa [hits, h] using ih (c * x) s hp' hc' hxs hs'
    · have hd : ∀ w : M, c * x * w ∈ s.erase c := by
        intro w
        refine Finset.mem_erase.mpr ⟨?_, hs' w⟩
        intro he
        have he' : c = x * c * w := by
          rw [← (hc x (by simp)).eq]
          exact he.symm
        have e : c * x = c :=
          (hc x (by simp)).eq.trans (stabilize (ha x) he')
        have ep : P = c * xs.prod := by rw [← hp', e]
        apply h
        rw [ep, mul_assoc, ← (Commute.list_prod_right xs x hx).eq,
          ← mul_assoc, e]
      have hi := ih (c * x) (s.erase c) hp' hc' hxs hd
      have hm : c ∈ s := by simpa using hs 1
      have he := Finset.card_erase_add_one hm
      have hh : hits P (x :: xs) = hits P xs + 1 := by
        simp [hits, h]
      omega

private theorem compress [Fintype M] {N : ℕ}
    (ha : ∀ x : M, x ^ N = x ^ (N + 1))
    (keep dropped : List M)
    (hc : keep.Pairwise Commute)
    (cover : ∀ v : M, ∀ x ∈ dropped, v * x ≠ v →
      Fintype.card M - 1 ≤ hits v keep) :
    (keep ++ dropped).prod = keep.prod := by
  have fix : ∀ x ∈ dropped, keep.prod * x = keep.prod := by
    intro x hx
    by_contra hn
    have hb : hits keep.prod keep + 1 < Fintype.card M := by
      simpa using bound ha keep.prod x hn keep 1 Finset.univ
        (one_mul _) (fun x _ => Commute.one_left x) hc (fun _ => Finset.mem_univ _)
    have := cover _ x hx hn
    omega
  rw [List.prod_append]
  clear cover
  induction dropped with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, ← mul_assoc, fix x (by simp)]
    exact ih fun y hy => fix y (by simp [hy])

/-- A finite monoid is aperiodic exactly when the following rule is sound.
Keep commuting contributions. A dropped contribution detected by a probe must
have at least |M| − 1 retained hits of the same probe, counting multiplicity.
Then dropping the entire suffix preserves the product. -/
theorem result (M : Type) [Monoid M] [Fintype M] [DecidableEq M] :
    let count : M → List M → ℕ := hits
    (∃ N : ℕ, ∀ x : M, x ^ N = x ^ (N + 1)) ↔
    ∀ keep dropped : List M, keep.Pairwise Commute →
      (∀ v : M, ∀ x ∈ dropped, v * x ≠ v → Fintype.card M - 1 ≤ count v keep) →
      (keep ++ dropped).prod = keep.prod := by
  constructor
  · rintro ⟨_, ha⟩
    exact compress ha
  · intro h
    refine ⟨Fintype.card M - 1, fun x => ?_⟩
    have hc : (List.replicate (Fintype.card M - 1) x).Pairwise Commute :=
      List.pairwise_replicate.mpr (Or.inr (Commute.refl x))
    have ht := h _ [x] hc (by
      intro v y hy hv
      obtain rfl := List.mem_singleton.mp hy
      simp [hits, hv])
    simpa [List.prod_replicate, pow_succ] using ht.symm

end D5.S1.Dynamics.Symbolic.DetectorCompression
