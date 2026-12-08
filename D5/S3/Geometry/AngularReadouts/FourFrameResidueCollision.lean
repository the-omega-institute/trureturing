/- GID: D5/S3/Geometry/AngularReadouts/FourFrameResidueCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FourFrameResidueCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every fixed placement of the standard four-frame encoding admits an exponent outside the permutation support whenever windows retain all prescribed representatives and the box is complete. -/
import D5.S3.Geometry.AngularReadouts.FourFramePacking
import D5.S3.Geometry.AngularReadouts.SaturatedWindowObstruction

namespace D5.S3.Geometry.AngularReadouts.FourFrameResidueCollision
open FourFramePacking IntervalSlotReader IntervalTape SharedSlotPermanentBarrier
open SaturatedSlotMultiplicity
set_option autoImplicit false

private def cell (s : Fin 3 × Fin 5) : Cell 5 :=
  (s.2,⟨s.1.val+2,by have := s.1.isLt; omega⟩)

private theorem cell_injective : Function.Injective cell := by decide

private theorem occurs (s : Fin 3 × Fin 5) :
    ∃ (π : Equiv.Perm (Fin 5)) (i : Fin 4), encode π i=.inr s := by
  obtain ⟨j,v⟩ := s
  fin_cases j
  · exact ⟨Equiv.swap 2 v,1,by simp [encode]⟩
  · exact ⟨Equiv.swap 3 v,2,by simp [encode]⟩
  · exact ⟨Equiv.swap 4 v,3,by simp [encode]⟩

def tape (place : Label → Gate) (a : Fin 4 → Label) := List.ofFn (place ∘ a)

/-- A retained spurious tape already has a nonmatching exponent. This is an
    obstruction to exact record selection; signed coefficients can cancel. -/
theorem collision (place : Label → Gate) (ws : List Window)
    (keep : ∀ π, SlotCompletion.tests (tape place (encode π)) ws) :
    ∃ b : Fin 4 → Label, SlotCompletion.tests (tape place b) ws ∧
      ∀ σ : Equiv.Perm (Fin 5), (∑ j, exponent (b j))≠matching σ := by
  classical
  obtain ⟨u,v,ne,res⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin 3 × Fin 5 => modNine (place (.inr s))) (by decide)
  obtain ⟨π,i,source⟩ := occurs u
  let a := encode π
  let b := Function.update a i (.inr v)
  have same (j : Fin 4) (h : j≠i) : b j=a j := Function.update_of_ne h ..
  have diff : b i=.inr v := Function.update_self ..
  have orig : a i=.inr u := source
  have trace : (tape place a).map modNine=(tape place b).map modNine := by
    simp only [tape,List.map_ofFn]
    congr 1
    funext j
    by_cases h : j=i
    · subst j; simpa only [Function.comp_apply,orig,diff] using res
    · simp only [Function.comp_apply,same j h]
  refine ⟨b,(UnrestrictedSlotWindows.same_tests trace ws).mp (keep π),?_⟩
  intro σ equal
  let tail := ∑ j ∈ Finset.univ.erase i, exponent (a j)
  have old : Finsupp.single (cell u) 1+tail=matching π := by
    rw [represents]
    simpa only [orig,exponent,cell,tail] using
      Finset.add_sum_erase Finset.univ (fun j => exponent (a j)) (Finset.mem_univ i)
  have away : tail=∑ j ∈ Finset.univ.erase i, exponent (b j) :=
    Finset.sum_congr rfl fun j hj => congrArg exponent (same j (Finset.ne_of_mem_erase hj)).symm
  have newCell : Finsupp.single (cell v) 1+tail=matching σ := by
    rw [←equal,away]
    simpa only [diff,exponent,cell] using
      Finset.add_sum_erase Finset.univ (fun j => exponent (b j)) (Finset.mem_univ i)
  exact ne (cell_injective (SaturatedWindowObstruction.same_cell _ _ tail π σ old newCell))

end D5.S3.Geometry.AngularReadouts.FourFrameResidueCollision
