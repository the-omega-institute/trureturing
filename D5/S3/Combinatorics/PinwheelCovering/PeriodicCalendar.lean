/- GID: D5/S3/Combinatorics/PinwheelCovering/PeriodicCalendar
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/PeriodicCalendar
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: Lift a finite cyclic calendar with equally spaced residual slots. -/

import D5.S3.Combinatorics.PinwheelCovering.TeamDensity

/-! A finite cyclic gap check suffices for a periodic calendar with regularly spaced free slots. -/

namespace D5.S3.Combinatorics.PinwheelCovering

private theorem residue_val {m : ℕ} (hm : 0 < m) (t : ℤ) :
    ((roundRobin hm t).val : ℤ) = t % (m : ℤ) := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne'))

private theorem residue_shift {m : ℕ} (hm : 0 < m) {s t : ℤ} (hst : s ≤ t) :
    ⟨((roundRobin hm s).val + (t - s).toNat) % m, Nat.mod_lt _ hm⟩ = roundRobin hm t := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  change (((roundRobin hm s).val + (t - s).toNat) % m : ℕ) =
    ((roundRobin hm t).val : ℤ)
  rw [Int.natCast_mod, Int.natCast_add, residue_val, residue_val,
    Int.toNat_of_nonneg (sub_nonneg.mpr hst), Int.emod_add_emod]
  congr 1
  omega

/-- Repeat a finite cyclic word whose free slots form a single residue class modulo
a divisor of the cycle length. A finite gap check verifies the assigned agents, and
the free slots use a schedule with periods divided by their spacing and rounded up. -/
theorem cover_residue_word {α β : Type*} {m step bound : ℕ}
    (hm : 0 < m) (hstep : 0 < step) (hdvd : step ∣ m)
    (word : Fin m → Option α) (hole : Fin step) (p : α → ℕ) (q : β → ℕ)
    (hperiod : ∀ i, p i ≤ bound)
    (hhole : ∀ r, word r = none ↔ r.val % step = hole.val)
    (hword : ∀ (r : Fin m) (gap : Fin bound) (i : α), 0 < gap.val →
      word r = some i → word ⟨(r.val + gap.val) % m, Nat.mod_lt _ hm⟩ = some i → p i ≤ gap.val)
    (hq : Schedulable (fun i => q i ⌈/⌉ step)) :
    Schedulable (Sum.elim p q) := by
  have hr (t : ℤ) (h : word (roundRobin hm t) = none) :
      t = (step : ℤ) * (t / step) + (hole.val : ℤ) := by
    have hv := congrArg (fun n : ℕ => (n : ℤ)) ((hhole _).1 h)
    rw [Int.natCast_mod, residue_val, Int.emod_emod_of_dvd _ (by exact_mod_cast hdvd)] at hv
    simpa only [hv] using (Int.mul_ediv_add_emod t (step : ℤ)).symm
  have hdiff (s t : ℤ) (hs : word (roundRobin hm s) = none)
      (ht : word (roundRobin hm t) = none) :
      t - s = (step : ℤ) * (t / step - s / step) := by
    calc
      t - s = ((step : ℤ) * (t / step) + hole.val) - ((step : ℤ) * (s / step) + hole.val) :=
        congrArg₂ (· - ·) (hr t ht) (hr s hs)
      _ = _ := by ring
  apply splice (calendar := word ∘ roundRobin hm) (rank := fun t => t / (step : ℤ)) ?_ ?_ ?_ hq
  · intro s t i hst hs ht
    change word (roundRobin hm s) = some i at hs
    change word (roundRobin hm t) = some i at ht
    by_contra! hshort
    let gap : Fin bound := ⟨(t - s).toNat, by have := hperiod i; omega⟩
    have hg : 0 < gap.val := by dsimp [gap]; omega
    have hshift : (⟨((roundRobin hm s).val + gap.val) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        roundRobin hm t :=
      residue_shift hm hst.le
    have h := hword (roundRobin hm s) gap i hg hs (hshift ▸ ht)
    dsimp [gap] at h
    omega
  · intro s t hst hs ht
    have hstepZ : (0 : ℤ) < step := by exact_mod_cast hstep
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hstepZ).mp (hdiff s t hs ht ▸ sub_pos.mpr hst))
  · intro s t _ hs ht i hgap
    have hmul : (q i : ℤ) ≤ (step : ℤ) * (q i ⌈/⌉ step : ℕ) := by
      exact_mod_cast (le_smul_ceilDiv (b := q i) hstep)
    rw [hdiff s t hs ht]
    exact hmul.trans (mul_le_mul_of_nonneg_left hgap (Int.natCast_nonneg step))

end D5.S3.Combinatorics.PinwheelCovering
