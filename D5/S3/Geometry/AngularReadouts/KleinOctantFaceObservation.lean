/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFaceObservation
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFaceObservation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two feasible one-block arrays have the same denominator, root, terminal value, signed lift and zero coordinates. A positive singleton clause accepts exactly one, so those observations cannot determine this clause. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClauseWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFaceObservation
set_option autoImplicit false

open KleinOctantClauseReduction KleinOctantClauseBits KleinOctantMaskReader KleinOctantMaskChain
open KleinOctantClauseFiber KleinOctantFoldedChain KleinOctantThirdsLink KleinOctantEndpointLifts

private def test : Clauses 0 2 := fun _ j => decide (j=0)
private def yes : Fin 1 → Bool := fun _ => true
private def digit : Bits 2 := fun j => if j=0 then 1 else 0
private def chain (y : ℕ) : Chain 0 := fun _ => block 128 5 y 0 0
private def array (y : ℕ) : Fin 1 → Array107 ℚ := fun i j => (chain y i j).1

private theorem feasible (y : ℕ) (small : y<5) : fits (chain y) ∧ onGrid 384 (chain y) := by
  have h := realize (m:=0) (p:=128) (w:=5) (fun _ => y) (fun _ => 0)
    (fun i => by fin_cases i; decide) (fun i => by fin_cases i; exact small)
  unfold chain
  simpa [offset,Fin.eq_zero,iter] using h

private theorem read_zero (y : ℕ) (small : y<5) (j : Fin 107) :
    array y 0 j=0 ↔ j∈zeroCoords := by
  change (data 128 5 y 0 j:ℚ)/(3*128)=0 ↔ _
  rw [div_eq_zero_iff,or_iff_left (by norm_num),Int.cast_eq_zero]
  exact data_zero_iff (by decide) (by exact_mod_cast small) (Int.natCast_nonneg _) (by decide) j

private theorem distinguishes : keeps test yes (array 1) ∧ ¬keeps test yes (array 0) := by
  constructor
  · apply (bijection test yes (fun i => by fin_cases i; decide) _).2
    refine ⟨digit,⟨?_,?_⟩,?_⟩
    · intro i; exact ⟨0,rfl,rfl⟩
    · funext i j; fin_cases i; rfl
    · intro x hx
      have eq : encode test yes digit=encode test yes x := by
        rw [←hx.2]; funext i j; fin_cases i; rfl
      exact (KleinOctantClauseWeights.injective test yes eq).symm
  · rintro ⟨f,_,_,ha,_,h⟩
    have red := (h 0).2.2.2.2
    change 3*(128:ℚ)*(f 0 (coord 3 0)).1<128 at red
    rw [ha] at red
    exact (by decide +kernel : ¬3*(128:ℚ)*array 0 0 (coord 3 0)<128) red

/-- Even retaining the exact root, the terminal value and the whole chosen signed lift
alongside the rational zero mask does not recover this bit observation. -/
theorem same_observations :
    ∃ (s : Clauses 0 2) (pos : Fin 1 → Bool) (f g : Chain 0),
      fits f ∧ fits g ∧ onGrid 384 f ∧ onGrid 384 g ∧
      f 0 (coord 4 0)=g 0 (coord 4 0) ∧ tip (f 0)=tip (g 0) ∧
      (∀ j, (f 0 j).2=(g 0 j).2) ∧ (∀ j, (f 0 j).1=0 ↔ (g 0 j).1=0) ∧
      keeps s pos (fun i j => (f i j).1) ∧ ¬keeps s pos (fun i j => (g i j).1) := by
  exact ⟨test,yes,chain 1,chain 0,(feasible 1 (by decide)).1,(feasible 0 (by decide)).1,
    (feasible 1 (by decide)).2,(feasible 0 (by decide)).2,by decide +kernel,by decide +kernel,fun _ => rfl,
    fun j => (read_zero 1 (by decide) j).trans (read_zero 0 (by decide) j).symm,distinguishes⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantFaceObservation
