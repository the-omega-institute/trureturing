/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotRookVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotRookVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every distinct pair of retained slots in the cubic rook window family has a polynomial-size division-free Boolean-sum witness over the rationals. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotRookPermanent
import D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness

namespace D5.S3.Geometry.AngularReadouts.TwoSlotRookVNP
open FreeSlotPolynomial GuardedPaletteWitness FreeSlotBooleanWitness FreeSlotPermanent TwoSlotRookPermanent MvPolynomial
set_option autoImplicit false

noncomputable def family (a b : Name) : Statement.Family ℚ where
  vars k := Fin (frames k) × Bool
  poly := polynomial a b

private def slots (a b : Name) (s : Name) : Option Bool :=
  if s=a then some false else if s=b then some true else none

theorem member (a b : Name) (distinct : a≠b) : family a b ∈ Statement.VNP ℚ := by
  let w := fun k => witness (slots a b) (frames k) (windows k)
  refine ⟨fun k => Fintype.card (Bits (frames k)),w,⟨10^10,?_⟩,?_⟩
  · intro k
    have sz := size (slots a b) (frames k) (windows k)
    obtain ⟨n,l⟩ := resources k
    have maxSize : 4*(17466*frames k+1021*(windows k).length+63)+1 ≤ 10^9*(k+1)^3 := by
      rw [n,l]; ring_nf; omega
    have deg : 13*frames k+8*(windows k).length+4 ≤ 10^9*(k+1)^3 := by
      rw [n,l]; ring_nf; omega
    have vars : frames k*2+(frames k+1)*4 ≤ 10^9*(k+1)^3 := by
      rw [n]; ring_nf; omega
    refine ⟨?_,sz.2.trans (deg.trans (cubic_bound k)),sz.1.mono (maxSize.trans (cubic_bound k))⟩
    change Fintype.card (Vars (frames k) Bool) ≤ _
    simpa only [Vars,Bits,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
      vars.trans (cubic_bound k)
  · intro k
    have same (p : Fin (frames k) × Name) :
        TwoSlotOrbit.labels a b (X (R:=ℚ)) p=select (slots a b) p := by
      by_cases h : p.2=a
      · simp [TwoSlotOrbit.labels,select,slots,h,distinct]
      · by_cases g : p.2=b <;> simp [TwoSlotOrbit.labels,select,slots,h,g,Ne.symm distinct]
    change aeval (TwoSlotOrbit.labels a b X) _=_
    rw [funext same]
    exact sum_fin (slots a b) (steps k) _

end D5.S3.Geometry.AngularReadouts.TwoSlotRookVNP
