/- GID: D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviNineteenCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviNineteenShiftMaximum.result_nineteen; instance=D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.strictNineteenCheck
   digest: Checked transverse occupancy inequalities for the nineteen-shift deficit. -/

import D5.S0.FiniteGeometry.JohnsonRaviEighteenCertificate

/-! Finite terminal certificate for transverse nineteen-shift cases. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.NineteenCertificate

open scoped BigOperators
open Finset
open EighteenCertificate (Profile Profile.shiftCount selectProfile M M_sum_le profile_of_shiftCount
  tripleHorizontal)
open SeventeenCertificate (tripleResidue)

/-- The target deficit at each residue modulo 27 for nineteen shifts. -/
def nineteenDeficit (r : ZMod 27) : ℕ :=
  19 * r.val + 8 * omittedMin r.val - r.val ^ 2

private def strictNineteenCheck (p : Profile) (r : ZMod 27) (q f : ℕ) : Bool :=
  let h := M p r f
  decide (selectProfile (p.shiftCount) q = p → q + 1 ≤ min (cyclicDistance r) 9 →
    f ≤ q → h ≤ (p.shiftCount - 1) * q →
    nineteenDeficit r ≤ h + (19 - p.shiftCount) * q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem strict_nineteen_checked (p : Profile) :
    ((List.range 27).all fun r => (List.range 9).all fun q =>
      (List.range 9).all (strictNineteenCheck p r q)) = true := by
  cases p <;> decide +kernel

private theorem strict_nineteen_case (p : Profile) (r : ZMod 27) (q f : ℕ)
    (hp : selectProfile p.shiftCount q = p)
    (hq : q + 1 ≤ min (cyclicDistance r) 9) (hf : f ≤ q)
    (hh : M p r f ≤ (p.shiftCount - 1) * q)
    (hstrict : M p r f + (19 - p.shiftCount) * q < nineteenDeficit r) : False := by
  have hr := List.all_eq_true.mp (strict_nineteen_checked p) r.val (List.mem_range.mpr (ZMod.val_lt r))
  have hq' := List.all_eq_true.mp hr q (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp hq' f (List.mem_range.mpr (by omega))
  simp only [strictNineteenCheck, ZMod.natCast_zmod_val, decide_eq_true_eq] at h
  exact (not_lt_of_ge (h hp hq hf hh)) hstrict

/-- The local bounds and aggregate spread cap rule out a strict nineteen-shift deficit. -/
theorem strict_nineteen_deficit_impossible {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h : ℕ) (r : ZMod 27)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ q)
    (hq : q + 1 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ (s - 1) * q)
    (hstrict : h + (19 - s) * q < nineteenDeficit r) : False := by
  let f := ∑ i ∈ I, spread (a i).val (b i).val (c i).val
  have hf8 : f ≤ 8 := by change f ≤ q at hf; omega
  obtain ⟨p, hps, hp, hlocal⟩ := profile_of_shiftCount s q hs
  have hM := M_sum_le I a b c p hf8
  simp only [hr, hlocal] at hM
  have hBudget : M p r f ≤ h := hM.trans hh
  subst s
  exact strict_nineteen_case p r q f hp hq hf (hBudget.trans hhq)
    ((Nat.add_le_add_right hBudget _).trans_lt hstrict)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.NineteenCertificate
