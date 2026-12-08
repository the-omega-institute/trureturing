/- GID: D5/S3/Geometry/AngularReadouts/SixFrameResidueLifts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SixFrameResidueLifts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed center and leaf residues identify accepted paths through a physical six-frame edge block with admissible middle increments, with multiplicative counts for blocks sharing that center. -/
import D5.S3.Geometry.AngularReadouts.TwoStepLiftMultiplicity

namespace D5.S3.Geometry.AngularReadouts.SixFrameResidueLifts
open TwoStepLiftMultiplicity GapStarEdges PartialSlotFeasibility FreeSlotPolynomial
set_option autoImplicit false

/-- Frames 2, 3, 5 and 6 are the scheduled center, left leaf, right leaf and center. -/
def Chunk (s : Names) (h x y : Z) := {p : Fin 7 → Z //
  p 0=h ∧ p 2=h ∧ p 3=h+x ∧ p 5=h+y ∧ p 6=h ∧
    ∀ j : Fin 6, step (tape (fun _ => s) j.val) (p j.succ - p j.castSucc)}

private theorem steps (s : Names) (p : Fin 7 → Z) :
    (∀ j : Fin 6, step (tape (fun _ => s) j.val) (p j.succ - p j.castSucc)) ↔
    p 1=p 0 ∧ p 2=p 1 ∧ step s.1 (p 4-p 3) ∧ step s.2 (p 5-p 4) := by
  have flat : ∀ x y : Z, step (some StarCutWords.zero) (y-x) ↔ y=x := by unfold step; decide
  constructor
  · intro a
    exact ⟨(flat ..).mp (a 0),(flat ..).mp (a 1),a 3,a 4⟩
  · rintro ⟨a,b,c,d⟩ j
    fin_cases j
    · exact (flat ..).mpr a
    · exact (flat ..).mpr b
    · trivial
    · exact c
    · exact d
    · trivial

abbrev Middle (s : Names) (z : Z) := ↥(middles (s.1.map delta) (s.2.map delta) z)

private theorem middle_mem (s : Names) (z u : Z) :
    u ∈ middles (s.1.map delta) (s.2.map delta) z ↔ step s.1 u ∧ step s.2 (z-u) := by
  simp [middles,accepts_name]

def middleEquiv (s : Names) (h x y : Z) : Chunk s h x y ≃ Middle s (y-x) where
  toFun p := ⟨p.val 4 - (h+x), (middle_mem ..).mpr (by
    obtain ⟨_,_,atX,atY,_,ok⟩ := p.property
    obtain ⟨_,_,a,b⟩ := (steps ..).mp ok
    rw [atX] at a
    rw [atY] at b
    exact ⟨a,by rwa [show y-x-(p.val 4-(h+x))=h+y-p.val 4 by abel]⟩)⟩
  invFun u := ⟨![h,h,h,h+x,h+x+u.val,h+y,h],rfl,rfl,rfl,rfl,rfl,(steps ..).mpr (by
    obtain ⟨a,b⟩ := (middle_mem ..).mp u.property
    refine ⟨rfl,rfl,?_,?_⟩
    · change step s.1 (h+x+u.val-(h+x))
      simpa using a
    · change step s.2 (h+y-(h+x+u.val))
      rwa [show h+y-(h+x+u.val)=y-x-u.val by abel])⟩
  left_inv p := by
    obtain ⟨p0,p2,p3,p5,p6,ok⟩ := p.property
    have p1 := ((steps ..).mp ok).1.trans p0
    apply Subtype.ext
    funext i
    fin_cases i
    · exact p0.symm
    · exact p1.symm
    · exact p2.symm
    · exact p3.symm
    · change h+x+(p.val 4-(h+x))=p.val 4
      abel
    · exact p5.symm
    · exact p6.symm
  right_inv u := Subtype.ext (by change h+x+u.val-(h+x)=u.val; abel)

/-- Adjacent blocks both equal h at their common boundary. Each private middle can be chosen independently. -/
theorem board_count {I : Type} [Fintype I] (s : I → Names) (h : Z) (x y : I → Z) :
    Nat.card ((i : I) → Chunk (s i) h (x i) (y i)) =
      ∏ i, if MixedStarGaps.allows (.two (s i).1 (s i).2) (y i-x i) then
        lifts ((s i).1.map delta) ((s i).2.map delta) (y i-x i) else 0 := by
  classical
  rw [Nat.card_congr (Equiv.piCongrRight (fun i => middleEquiv (s i) h (x i) (y i))),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [Middle,Fintype.card_coe,counts]

end D5.S3.Geometry.AngularReadouts.SixFrameResidueLifts
