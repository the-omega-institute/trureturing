/- GID: D5/S3/Geometry/AngularReadouts/TwoStepLiftMultiplicity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoStepLiftMultiplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact fiber sizes of two-step residue paths distinguish uniform masks from repeated nonzero sign orbits, for which zero difference doubles the number of middle residues. -/
import D5.S3.Geometry.AngularReadouts.GapStarEdges

namespace D5.S3.Geometry.AngularReadouts.TwoStepLiftMultiplicity
open GapStarEdges PartialSlotFeasibility FreeSlotPolynomial
set_option autoImplicit false
abbrev Z := Fin 9

/-- A blank permits every increment. A named gate permits one sign orbit. -/
def accepts : Option Z → Z → Bool
  | none, _ => true
  | some a, u => decide (u=a ∨ u= -a)

theorem accepts_name (s : Option Name) (u : Z) :
    accepts (s.map delta) u=true ↔ step s u := by
  cases s <;> simp [accepts,step]

def middles (a b : Option Z) (z : Z) :=
  Finset.univ.filter (fun u : Z => accepts a u && accepts b (z-u))

def width : Option Z → ℕ
  | none => 9
  | some a => if a=0 then 1 else 2

def repeated : Option Z → Option Z → Bool
  | some a, some b => decide (a≠0 ∧ (b=a ∨ b= -a))
  | _, _ => false

/-- Width on an allowed endpoint difference. -/
def lifts (a b : Option Z) (z : Z) : ℕ :=
  if a.isNone then width b else if b.isNone then width a else
    if repeated a b && z=0 then 2 else 1

private theorem finite_table : ∀ (a b : Option Z) (z : Z),
    (middles a b z).card = if (middles a b z).Nonempty then lifts a b z else 0 := by
  decide +kernel

theorem counts (s : Names) (z : Z) :
    (middles (s.1.map delta) (s.2.map delta) z).card =
      if MixedStarGaps.allows (.two s.1 s.2) z then lifts (s.1.map delta) (s.2.map delta) z else 0 := by
  have same : (middles (s.1.map delta) (s.2.map delta) z).Nonempty ↔ MixedStarGaps.allows (.two s.1 s.2) z := by
    simp [middles, Finset.Nonempty, MixedStarGaps.allows, accepts_name]
  rw [finite_table, if_congr same rfl rfl]

/-- Equal multiplicity on all admitted endpoint differences has exactly one obstruction. -/
theorem uniform : ∀ a b : Option Z,
    (∀ x y : Z, (middles a b x).Nonempty → (middles a b y).Nonempty →
      (middles a b x).card = (middles a b y).card) ↔ repeated a b=false := by
  decide +kernel

theorem unit_counterexample :
    (middles (some 1) (some 1) 0).card=2 ∧ (middles (some 1) (some 1) 2).card=1 := by decide

end D5.S3.Geometry.AngularReadouts.TwoStepLiftMultiplicity
