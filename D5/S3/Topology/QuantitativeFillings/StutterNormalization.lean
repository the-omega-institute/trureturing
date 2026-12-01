/- GID: D5/S3/Topology/QuantitativeFillings/StutterNormalization
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/StutterNormalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: Removing repeated consecutive vertices preserves path endpoints at zero triangle cost. -/

module
public import D5.S3.Topology.QuantitativeFillings.CountedDeformation
import Lean.Elab.Tactic.Omega

/-! Stutter removal leaves duplicate member indices distinct and removes only
consecutive repetitions of the same index. -/
@[expose] public section
namespace D5.S3.Topology.QuantitativeFillings
open BarycentricGraphDistance (Vertex)
open Quiver
set_option autoImplicit false
noncomputable section
local instance stutterNormalizationDecidableEq (V : Type*) : DecidableEq V := Classical.decEq V
variable {V : Type*} {K : PreAbstractSimplicialComplex V}

/-- No edge of the path has equal endpoints. -/
def NoStutters : {x y : Vertex K} → FacePath K x y → Prop
  | _, _, .nil => True
  | _, _, @Path.cons _ _ _ y z p _ => NoStutters p ∧ y ≠ z

/-- Remove equal consecutive vertices, retaining both prescribed endpoints. -/
def eraseStutters {x : Vertex K} : ∀ {y : Vertex K}, FacePath K x y → FacePath K x y
  | _, .nil => .nil
  | _, @Path.cons _ _ _ y z p e =>
    if h : y = z then h ▸ eraseStutters p else (eraseStutters p).cons e

theorem eraseStutters_length {x y : Vertex K} (p : FacePath K x y) :
    (eraseStutters p).length ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl _
  | @cons y z p e ih =>
    by_cases h : y = z
    · subst z
      simpa [eraseStutters] using ih.trans (Nat.le_succ p.length)
    · simpa [eraseStutters, h] using Nat.add_le_add_right ih 1

theorem eraseStutters_noStutters {x y : Vertex K} (p : FacePath K x y) :
    NoStutters (eraseStutters p) := by
  induction p with
  | nil => simp [eraseStutters, NoStutters]
  | @cons y z p e ih =>
    by_cases h : y = z
    · subst z
      simpa [eraseStutters] using ih
    · simp only [eraseStutters, dite_eq_right h, NoStutters]
      exact ⟨ih, h⟩

/-- The normalization has an actual free certificate, not just an equality
of endpoints or an equality in an ungraded quotient. -/
theorem eraseStutters_deformation {x y : Vertex K} (p : FacePath K x y) :
    Deformation p (eraseStutters p) 0 := by
  induction p with
  | nil => exact .refl _
  | @cons y z p e ih =>
    have ih' : Deformation (p.cons e) ((eraseStutters p).cons e) 0 := by
      simpa only [Path.comp_toPath_eq_cons] using ih.append_right e.toPath
    by_cases h : y = z
    · subst z
      have he : e = stay y := by cases e; rfl
      have hs : Deformation ((eraseStutters p).cons e) (eraseStutters p) 0 := by
        rw [he]
        simpa only [Path.comp_toPath_eq_cons, Path.comp_nil] using
          (Deformation.stutter y).append_left (eraseStutters p)
      simpa [eraseStutters] using ih'.trans hs
    · simpa [eraseStutters, h] using ih'

#print axioms eraseStutters_deformation
end
end D5.S3.Topology.QuantitativeFillings
