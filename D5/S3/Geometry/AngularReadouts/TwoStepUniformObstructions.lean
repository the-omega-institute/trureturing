/- GID: D5/S3/Geometry/AngularReadouts/TwoStepUniformObstructions
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoStepUniformObstructions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Parallel uniform two-step constraints on the same endpoints cannot realize the three-net-displacement relation. Independent rational weights on the four signed increments cannot flatten its three nonzero target entries. -/
import D5.S3.Geometry.AngularReadouts.TwoStepLiftMultiplicity

namespace D5.S3.Geometry.AngularReadouts.TwoStepUniformObstructions
open TwoStepLiftMultiplicity
set_option autoImplicit false

private theorem zero_and_other : ∀ (a b : Option Z) (z : Z), repeated a b=false →
    z≠0 → (middles a b 0).Nonempty → (middles a b z).Nonempty → ∀ y : Z, (middles a b y).Nonempty := by
  decide +kernel

def admits (rows : List (Option Z × Option Z)) (z : Z) :=
  ∀ r ∈ rows, (middles r.1 r.2 z).Nonempty

/-- A conjunction uses the same two endpoints and a private intermediate for each row. -/
theorem parallel_universal (rows : List (Option Z × Option Z))
    (flat : ∀ r ∈ rows, repeated r.1 r.2=false) {z : Z} (hz : z≠0)
    (atZero : admits rows 0) (other : admits rows z) (y : Z) : admits rows y := by
  exact fun r hr => zero_and_other r.1 r.2 z (flat r hr) hz (atZero r hr) (other r hr) y

theorem no_parallel (rows : List (Option Z × Option Z)) (a : Z) (ha : a≠0)
    (flat : ∀ r ∈ rows, repeated r.1 r.2=false) :
    ¬ ∀ z, admits rows z ↔ (middles (some a) (some a) z).Nonempty := by
  have witness : ∀ a : Z, a≠0 → ∃ x y : Z, (x≠0 ∧ (middles (some a) (some a) 0).Nonempty) ∧
      (middles (some a) (some a) x).Nonempty ∧ ¬ (middles (some a) (some a) y).Nonempty := by decide +kernel
  obtain ⟨x,y,⟨hx,zero⟩,yes,no⟩ := witness a ha
  intro eq
  exact no ((eq y).mp (parallel_universal rows flat hx ((eq 0).mpr zero) ((eq x).mpr yes) y))

/-- Weighted paths use independent scalars p,q at the first step and r,s at the second. -/
theorem discriminant (p q r s : ℚ) :
    (p*s+q*r)^2-4*(p*r)*(q*s)=(p*s-q*r)^2 := by ring

theorem no_rational_flattening (p q r s K : ℚ) (nonzero : K≠0)
    (plus : p*r=K) (minus : q*s=K) : p*s+q*r ≠ K := by
  intro middle
  have disc := discriminant p q r s
  rw [plus,minus,middle] at disc
  nlinarith [sq_pos_of_ne_zero nonzero,sq_nonneg (p*s-q*r)]

end D5.S3.Geometry.AngularReadouts.TwoStepUniformObstructions
