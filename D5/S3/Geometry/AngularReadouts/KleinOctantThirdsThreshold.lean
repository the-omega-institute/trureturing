/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsThreshold
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The reduction uses three distinct variables in each output clause. One explicit 250-clause instance admits paired thirds certificates at every candidate but no Boolean solution or support-compatible half-integral solution at all. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsProjection
import D5.S3.Geometry.AngularReadouts.ExactOneSupportParity

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsThreshold
open ExactOneRookBlocks KleinOctantOccurrenceCopy KleinOctantThirdsLink KleinOctantThirdsSupport
open KleinOctantIntegralLink (linear small)
open KleinOctantIntegralSupport (pinned)
set_option autoImplicit false

private theorem port_injective {v m : ℕ} (F : Formula v m) (o : Occ m) :
    Function.Injective (port (k:=106) F o) := by
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [port]

theorem distinct {v m : ℕ} (F : Formula v m) (c : Fin (m+(m*3)*83)) : Function.Injective (expanded F c) := by
  have localDistinct : ∀ e, Function.Injective (rows e) := by unfold Function.Injective; decide +kernel
  obtain ⟨i|⟨o,e⟩,rfl⟩ := index.surjective c
  · intro s t h
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl] at h
    change index (.inr ((i,s),(20 : Fin 106)))=index (.inr ((i,t),20)) at h
    simpa using index.injective h
  · intro s t h
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr] at h
    exact localDistinct e (port_injective F o h)

def seed : Formula 1 1 := fun _ _ => 0
abbrev instanceFormula := expanded seed

theorem unsat : ¬∃ b, Satisfies instanceFormula b := by
  rintro ⟨b,h⟩
  have bad := (read_ok seed copier h).1
  have none : ¬∃ b, Satisfies seed b := by unfold Satisfies ExistsUnique; decide +kernel
  exact none ⟨_,bad⟩

theorem no_half (a : Fin 319 → ℚ) (z : Fin 319 → ℤ) (ha : linear instanceFormula a)
    (grid : ∀ x, a x=0 ∨ a x=1/2 ∨ a x=1) (hz : linear instanceFormula z)
    (zero : ∀ x, a x=0 → z x=0) : False := by
  obtain ⟨b,h,_⟩ := (ExactOneSupportParity.half_iff instanceFormula ha grid).mp ⟨z,hz,zero⟩
  exact unsat ⟨b,h⟩

theorem all_thirds (c : Fin 250) (j : Fin 3) : ∃ (a : Fin 319 → ℚ) (z : Fin 319 → ℤ),
    (∀ x, a x=0 ∨ a x=1/3 ∨ a x=2/3 ∨ a x=1) ∧ small z ∧ linear instanceFormula a ∧ linear instanceFormula z ∧
    pinned instanceFormula a c j ∧ pinned instanceFormula z c j ∧ ∀ x, (a x=0 → z x=0) ∧ (a x=1 → z x=1) :=
  simultaneous seed c j

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsThreshold
