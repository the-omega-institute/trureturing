/- GID: D5/S3/Geometry/AngularReadouts/ExactOneSupportParity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneSupportParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parity turns an integer witness into a Boolean solution on any face missing one slot per triple. Half-integral solutions always span such faces. A pinned connected instance on the thirds grid shows the denominator threshold is sharp. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralSupport

namespace D5.S3.Geometry.AngularReadouts.ExactOneSupportParity
open KleinOctantIntegralLink (linear bit small)
open KleinOctantIntegralSupport (pinned)
open ExactOneRookBlocks
set_option autoImplicit false

variable {v m : ℕ} (F : Formula v m)
def oddBit (i : ℤ) : Bool := decide (i%2=1)

private theorem unique_odd (g : Fin 3 → ℤ) (eq : g 0+g 1+g 2=1)
    (zero : ∃ t, g t=0) : ∃! t, oddBit (g t)=true := by
  have unique : ∀ f : Fin 3 → Bool, (∃! i, f i=true) ↔
      (f 0=true ∧ f 1=false ∧ f 2=false) ∨ (f 0=false ∧ f 1=true ∧ f 2=false) ∨
      (f 0=false ∧ f 1=false ∧ f 2=true) := by unfold ExistsUnique; decide +kernel
  rw [unique]
  simp only [oddBit,decide_eq_true_eq,decide_eq_false_iff_not]
  obtain ⟨t,h⟩ := zero
  fin_cases t <;> dsimp at h <;> omega

/-- Only the locations of the zeros matter once every triple has one. -/
theorem decode {a : Fin v → ℚ} {z : Fin v → ℤ} (eq : linear F z)
    (face : ∀ c, ∃ t, a (F c t)=0) (share : ∀ x, a x=0 → z x=0) :
    Satisfies F (oddBit ∘ z) := by
  intro c
  obtain ⟨t,h⟩ := face c
  exact unique_odd (z ∘ F c) (eq c) ⟨t,share _ h⟩

theorem half_face {a : Fin v → ℚ} (eq : linear F a) (grid : ∀ x, a x=0 ∨ a x=1/2 ∨ a x=1) :
    ∀ c, ∃ t, a (F c t)=0 := by
  intro c
  by_contra! hn
  have lower (t : Fin 3) : 1/2≤a (F c t) := by
    rcases grid (F c t) with h|h|h
    · exact False.elim (hn t h)
    · rw [h]
    · rw [h]; norm_num
  linarith only [eq c,lower 0,lower 1,lower 2]

/-- For a specified half-integral solution, feasibility on its support has an exact Boolean meaning. -/
theorem half_iff {a : Fin v → ℚ} (eq : linear F a) (grid : ∀ x, a x=0 ∨ a x=1/2 ∨ a x=1) :
    (∃ z : Fin v → ℤ, linear F z ∧ ∀ x, a x=0 → z x=0) ↔
      ∃ b : Fin v → Bool, Satisfies F b ∧ ∀ x, a x=0 → b x=false := by
  constructor
  · rintro ⟨z,h,share⟩
    exact ⟨_,decode F h (half_face F eq grid) share,fun x zero => by simp [oddBit,share x zero]⟩
  · rintro ⟨b,h,share⟩
    have sum : ∀ f : Fin 3 → Bool, (∃! t, f t=true) →
        (bit (f 0) : ℤ)+bit (f 1)+bit (f 2)=1 := by unfold ExistsUnique; decide +kernel
    exact ⟨fun x => bit (b x),fun c => sum (b ∘ F c) (h c),fun x zero => by simp [bit,share x zero]⟩

/-- One designated winner already exhibits failure on the thirds grid. -/
def exampleFormula : Formula 6 4 := ![![0,0,1],![0,2,2],![0,3,4],![3,3,5]]

theorem thirds_counterexample :
    (¬∃ b, Satisfies exampleFormula b) ∧
    (∃ a : Fin 6 → ℚ, ∃ z : Fin 6 → ℤ, (∀ x, a x=0 ∨ a x=1/3 ∨ a x=2/3 ∨ a x=1) ∧
      small z ∧ linear exampleFormula a ∧ linear exampleFormula z ∧
      pinned exampleFormula a 3 2 ∧ pinned exampleFormula z 3 2 ∧ ∀ x, a x=0 → z x=0) := by
  constructor
  · unfold Satisfies ExistsUnique; decide +kernel
  · refine ⟨![1/3,1/3,1/3,0,2/3,1],![1,-1,0,0,0,1],?_⟩
    unfold small linear pinned
    decide +kernel

end D5.S3.Geometry.AngularReadouts.ExactOneSupportParity
