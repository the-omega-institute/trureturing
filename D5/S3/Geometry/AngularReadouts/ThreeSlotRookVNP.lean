/- GID: D5/S3/Geometry/AngularReadouts/ThreeSlotRookVNP
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeSlotRookVNP
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The same three-slot rook polynomials admitting the ordinary permanent projection have a polynomial-size division-free Boolean-sum witness over the rationals. -/
import D5.S3.Geometry.AngularReadouts.ThreeSlotRookPermanent
import D5.S3.Geometry.AngularReadouts.GuardedPaletteWitness

namespace D5.S3.Geometry.AngularReadouts.ThreeSlotRookVNP
open ThreeSlotRookPermanent FreeSlotBooleanWitness FreeSlotPolynomial MvPolynomial
set_option autoImplicit false

noncomputable def family : Statement.Family ℚ where
  vars k := Fin (frames k) × Fin 3
  poly := ThreeSlotRookPermanent.polynomial

private def slots (s : Name) : Option (Fin 3) :=
  if ThreeSlotColoring.keep s then some (ThreeSlotWeights.slotIndex s) else none

private noncomputable def witness (k : ℕ) :=
  GuardedPaletteWitness.witness slots (frames k) (windows k)

private theorem sum_fin (k : ℕ) :
    (family.poly k) = ∑ e : Fin (Fintype.card (Bits (frames k))) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (witness k) := by
  have same (p : Fin (frames k) × Name) : restrictSlots p=GuardedPaletteWitness.select slots p := by
    by_cases h : ThreeSlotColoring.keep p.2=true <;>
      simp [restrictSlots,GuardedPaletteWitness.select,slots,h]
  change aeval restrictSlots _=_
  rw [funext same]
  exact GuardedPaletteWitness.sum_fin slots _ _

theorem witness_size (k : ℕ) :
    Nc.CSize (witness k) (4*(17466*frames k+1021*(windows k).length+63)+1)
      (13*frames k+8*(windows k).length+4) := GuardedPaletteWitness.size _ _ _

private theorem poly_bound (k : ℕ) : 80000*(frames k+1) ≤ k^(10^10)+10^10 := by
  have f := (resources k).1
  have small : 80000*(frames k+1) ≤ 10^9*(k+1)^3 := by
    calc
      _ ≤ 80000*(288*(4+8*(k*k)+7*k+2*k^3)+1) := by omega
      _ ≤ _ := by ring_nf; omega
  exact small.trans (GuardedPaletteWitness.cubic_bound k)

theorem member : family ∈ Statement.VNP ℚ := by
  refine ⟨fun k => Fintype.card (Bits (frames k)),witness,⟨10^10,?_⟩,sum_fin⟩
  intro k
  have h := witness_size k
  rw [(resources k).2] at h
  have lim := poly_bound k
  have bounds (n K : ℕ) (le : 80000*(n+1) ≤ K) :
      13*n+8*(n+1)+4 ≤ K ∧ 4*(17466*n+1021*(n+1)+63)+1 ≤ K ∧ n*3+(n+1)*4 ≤ K := by omega
  obtain ⟨deg,size,varBound⟩ := bounds _ _ lim
  refine ⟨?_,h.2.trans deg,h.1.mono size⟩
  change Fintype.card (GuardedPaletteWitness.Vars (frames k) (Fin 3)) ≤ _
  simp only [GuardedPaletteWitness.Vars,Bits,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  exact varBound

end D5.S3.Geometry.AngularReadouts.ThreeSlotRookVNP
