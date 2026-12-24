/- GID: D5/S3/ObserverMemory/Prediction/IterateCoincidence
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Prediction/IterateCoincidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coincidence and count of the iterate operations on all self-maps of a finite type. -/
import D5.S3.ObserverMemory.Prediction.FiniteOrbitPeriodBound
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace D5.S3.ObserverMemory.Prediction.IterateCoincidence

open D5.S3.ObserverMemory.Prediction.FiniteOrbitPeriodBound

/-- Two exponents that agree on every self-map of a nonempty finite type agree at `0` on every
self-map of `ℕ` that preserves the initial segment of the same size. -/
private theorem iterate_zero_eq {α : Type*} [Fintype α] {a b : ℕ}
    (h : ∀ f : α → α, f^[a] = f^[b]) (hpos : 0 < Fintype.card α)
    (g : ℕ → ℕ) (hg : ∀ i < Fintype.card α, g i < Fintype.card α) : g^[a] 0 = g^[b] 0 := by
  let e := Fintype.equivFin α
  let f : α → α := fun x => e.symm ⟨g (e x), hg _ (e x).isLt⟩
  have hsemi : Function.Semiconj (fun x => (e x : ℕ)) f g := fun x => by simp [f]
  have hzero : (e (e.symm ⟨0, hpos⟩) : ℕ) = 0 := by simp
  have key (s : ℕ) : (e (f^[s] (e.symm ⟨0, hpos⟩)) : ℕ) = g^[s] 0 := by
    simpa only [hzero] using hsemi.iterate_right s (e.symm ⟨0, hpos⟩)
  rw [← key a, ← key b, h f]

/-- The path `i ↦ min (i + 1) m` is at `min s m` after `s` steps from `0`. -/
private theorem path_iterate (m s : ℕ) : (fun i => min (i + 1) m)^[s] 0 = min s m := by
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', ih]; omega

/-- The `l`-cycle on `0, …, l - 1`, extended by fixed points, is at `s % l` after `s` steps
from `0`. -/
private theorem cycle_iterate {l : ℕ} (hl : 0 < l) (s : ℕ) :
    (fun i => if i < l then (i + 1) % l else i)^[s] 0 = s % l := by
  induction s with
  | zero => simp
  | succ s ih => simp [Function.iterate_succ_apply', ih, Nat.mod_lt s hl]

/-- For `a ≤ b`, exponents at least `card α - 1` that are congruent modulo
`lcm (1, …, card α)` give the same iterate of every self-map. -/
private theorem iterate_eq_of_modEq {α : Type*} [Fintype α] {a b : ℕ} (hab : a ≤ b)
    (ha : Fintype.card α - 1 ≤ a)
    (hmod : a ≡ b [MOD (Finset.Icc 1 (Fintype.card α)).lcm id]) (f : α → α) :
    f^[a] = f^[b] := by
  funext x
  obtain ⟨mu, p, hp, hcard, hper⟩ := finite_orbit_and_readout_eventually_periodic f id x
  have hdvd : p ∣ b - a :=
    (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hp, by omega⟩)).trans
      ((Nat.modEq_iff_dvd' hab).mp hmod)
  obtain ⟨k, hk⟩ := hdvd
  have hshift (j : ℕ) : f^[a + p * j] x = f^[a] x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, (hper (a + p * j) (by omega)).1, ih]
  rw [← hshift k, ← hk, Nat.add_sub_cancel' hab]

/-- Two iterates agree on every self-map of a finite type with `n` elements exactly when the
exponents are equal, or both are at least `n - 1` and congruent modulo `lcm (1, …, n)`. -/
theorem forall_iterate_eq_iff {α : Type*} [Fintype α] (a b : ℕ) :
    (∀ f : α → α, f^[a] = f^[b]) ↔
      a = b ∨ (Fintype.card α - 1 ≤ a ∧ Fintype.card α - 1 ≤ b ∧
        a ≡ b [MOD (Finset.Icc 1 (Fintype.card α)).lcm id]) := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hne => ?_
    have hthreshold : Fintype.card α - 1 ≤ a ∧ Fintype.card α - 1 ≤ b := by
      rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
      · omega
      · have hpath := iterate_zero_eq h hpos
          (fun i => min (i + 1) (Fintype.card α - 1)) (fun i _ => by omega)
        rw [path_iterate, path_iterate] at hpath
        omega
    refine ⟨hthreshold.1, hthreshold.2, ?_⟩
    rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
    refine Finset.lcm_dvd fun l hl => ?_
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hcycle := iterate_zero_eq h (by omega)
      (fun i => if i < l then (i + 1) % l else i) (fun i hi => by
        split_ifs
        · exact (Nat.mod_lt _ hl1).trans_le hln
        · exact hi)
    rw [cycle_iterate hl1, cycle_iterate hl1] at hcycle
    exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp hcycle)
  · rintro (rfl | ⟨ha, hb, hmod⟩) f
    · rfl
    · rcases le_total a b with hab | hba
      · exact iterate_eq_of_modEq hab ha hmod f
      · exact (iterate_eq_of_modEq hba hb hmod.symm f).symm

/-- On a finite type with `n` elements the operations `f ↦ f^[a]`, `a ∈ ℕ`, form a set of
exactly `n - 1 + lcm (1, …, n)` elements. -/
theorem ncard_range_iterate {α : Type*} [Fintype α] :
    (Set.range fun (a : ℕ) (f : α → α) => f^[a]).ncard =
      Fintype.card α - 1 + (Finset.Icc 1 (Fintype.card α)).lcm id := by
  have hcoin (a b : ℕ) : (fun f : α → α => f^[a]) = (fun f => f^[b]) ↔ _ :=
    funext_iff.trans (forall_iterate_eq_iff a b)
  set N := Fintype.card α - 1
  set L := (Finset.Icc 1 (Fintype.card α)).lcm id
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨l, hl, hl0⟩ := Finset.lcm_eq_zero_iff.mp h0
    simp_all
  have himage : (Set.range fun (a : ℕ) (f : α → α) => f^[a]) =
      (fun (a : ℕ) (f : α → α) => f^[a]) '' (Finset.range (N + L) : Set ℕ) := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_range _ _)
    rintro _ ⟨a, rfl⟩
    rcases lt_or_ge a N with ha | ha
    · exact ⟨a, by simp; omega, rfl⟩
    · have hlt := Nat.mod_lt (a - N) hL
      refine ⟨N + (a - N) % L, by simpa using hlt, (hcoin _ _).mpr (Or.inr ⟨by omega, ha, ?_⟩)⟩
      simpa [Nat.add_sub_cancel' ha] using (Nat.mod_modEq (a - N) L).add_left N
  rw [himage, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  rcases (hcoin a b).mp hab with h | ⟨ha', hb', hmod⟩
  · exact h
  · have h1 : N + (a - N) ≡ N + (b - N) [MOD L] := by
      rwa [Nat.add_sub_cancel' ha', Nat.add_sub_cancel' hb']
    have h2 := (Nat.ModEq.add_left_cancel' N h1).eq_of_lt_of_lt (by omega) (by omega)
    omega

end D5.S3.ObserverMemory.Prediction.IterateCoincidence
