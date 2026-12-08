/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotGuardedVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotGuardedVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The guarded witness places two-slot families with cubic frame and window bounds in VNP over the rationals. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotOrbit
import D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness

namespace D5.S3.Geometry.AngularReadouts.TwoSlotGuardedVNP
open FreeSlotPolynomial GuardedPaletteWitness FreeSlotBooleanWitness IntervalTape MvPolynomial
set_option autoImplicit false

noncomputable def family (a b : Name) (m : ℕ → ℕ) (ws : ℕ → List Window) : Statement.Family ℚ where
  vars k := Fin (3*m k) × Bool
  poly k := aeval (TwoSlotOrbit.labels a b X) (unrestricted (3*m k) (SlotVisibleFrame.compile (m k) (ws k)))

private def slots (a b : Name) (s : Name) : Option Bool :=
  if s=a then some false else if s=b then some true else none

theorem member (a b : Name) (distinct : a≠b) (m : ℕ → ℕ) (ws : ℕ → List Window)
    (lim : ∀ k, 80000*(3*m k+(SlotVisibleFrame.compile (m k) (ws k)).length+1) ≤ 10^9*(k+1)^3) :
    family a b m ws ∈ Statement.VNP ℚ := by
  let N := fun k => 3*m k
  let W := fun k => SlotVisibleFrame.compile (m k) (ws k)
  let w := fun k => witness (slots a b) (N k) (W k)
  refine ⟨fun k => Fintype.card (Bits (N k)),w,⟨10^10,?_⟩,?_⟩
  · intro k
    have sz := size (slots a b) (N k) (W k)
    have bound : 80000*(N k+(W k).length+1) ≤ 10^9*(k+1)^3 := lim k
    have maxSize : 4*(17466*N k+1021*(W k).length+63)+1 ≤ 10^9*(k+1)^3 := by
      omega
    have deg : 13*N k+8*(W k).length+4 ≤ 10^9*(k+1)^3 := by
      omega
    have vars : N k*2+(N k+1)*4 ≤ 10^9*(k+1)^3 := by
      omega
    refine ⟨?_,sz.2.trans (deg.trans (cubic_bound k)),sz.1.mono (maxSize.trans (cubic_bound k))⟩
    change Fintype.card (Vars (N k) Bool) ≤ _
    simpa only [Vars,Bits,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
      vars.trans (cubic_bound k)
  · intro k
    have same (p : Fin (N k) × Name) :
        TwoSlotOrbit.labels a b (X (R:=ℚ)) p=select (slots a b) p := by
      by_cases h : p.2=a
      · simp [TwoSlotOrbit.labels,select,slots,h,distinct]
      · by_cases g : p.2=b <;> simp [TwoSlotOrbit.labels,select,slots,h,g,Ne.symm distinct]
    change aeval (TwoSlotOrbit.labels a b X) _=_
    rw [funext same]
    exact sum_fin (slots a b) (m k) (ws k)

end D5.S3.Geometry.AngularReadouts.TwoSlotGuardedVNP
