/- GID: D5/S3/Geometry/AngularReadouts/CapStripWallChoices
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CapStripWallChoices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On a chain of bright OR/AND caps the odd interior leg labels are independent when all even legs are true. -/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace D5.S3.Geometry.AngularReadouts.CapStripWallChoices
open scoped BigOperators
set_option autoImplicit false

abbrev Legs (b : ℕ) := Fin (2*b+1) → Bool

def oddLeg {b : ℕ} (i : Fin b) : Fin (2*b+1) := ⟨2*i.val+1, by omega⟩

/-- Each boundary hypotenuse is the AND of its two consecutive legs, so its
    label is uniquely determined. All even legs, including both ends, are pinned. -/
def Layout (b : ℕ) := {l : Legs b // ∀ j, j.val%2=0 → l j = true}

def fill {b : ℕ} (x : Fin b → Bool) : Layout b :=
  ⟨fun j => if h : j.val%2=0 then true else x ⟨j.val/2, by omega⟩,
    by intro j hj; simp [hj]⟩

def free {b : ℕ} (l : Layout b) (i : Fin b) := l.val (oddLeg i)

def choices (b : ℕ) : (Fin b → Bool) ≃ Layout b where
  toFun := fill
  invFun := free
  left_inv x := by
    funext i
    simp [free,fill,oddLeg]
    congr 1
    apply Fin.ext
    dsimp
    omega
  right_inv l := by
    apply Subtype.ext
    funext j
    by_cases h : j.val%2=0
    · simp [fill,h,l.property j h]
    · simp [fill,h,free]
      apply congrArg l.val
      apply Fin.ext
      change 2*(j.val/2)+1 = j.val
      omega

theorem bright {b : ℕ} (l : Layout b) (j : Fin (2*b)) :
    (l.val j.castSucc || l.val j.succ) = true := by
  by_cases h : j.val%2=0
  · simp [l.property j.castSucc h]
  · have next : j.succ.val%2=0 := by change (j.val+1)%2=0; omega
    simp [l.property j.succ next]

/-- Any test and weights depending on the designated interior walls may be
    combined inside f, counting each strip labelling just once. -/
theorem sum_choices {R : Type*} [AddCommMonoid R] (b : ℕ) (f : (Fin b → Bool) → R) :
    letI := Fintype.ofEquiv (Fin b → Bool) (choices b)
    ∑ l : Layout b, f (free l) = ∑ x : Fin b → Bool, f x := by
  let _ := Fintype.ofEquiv (Fin b → Bool) (choices b)
  exact (choices b).symm.sum_comp f

end D5.S3.Geometry.AngularReadouts.CapStripWallChoices
