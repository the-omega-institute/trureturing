/- GID: D5/S3/Geometry/AngularReadouts/ExactArrivalCircuitClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactArrivalCircuitClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The single final-depth unit-slab polynomial family has a native VNP certificate, projects onto the permanent, and inherits the ported rational arithmetic circuit lower bound. -/
import D5.S3.Geometry.AngularReadouts.ExactArrivalVNP
import D5.S3.Geometry.AngularReadouts.UnitSlabCircuitClasses

namespace D5.S3.Geometry.AngularReadouts.ExactArrivalCircuitClasses
open UnitSlabVisibleProjection IntervalDifferenceCompiler
open UnitSlabCircuitClasses (frames)
set_option autoImplicit false

noncomputable def family : Statement.Family ℚ :=
  ExactArrivalVNP.family frames (fun k => 3*frames k) (fun _ => ∅) (fun k => compile (bans k))
    (fun _ => 0) (fun k => UnitSlabRecords.box (frames k))

theorem member : family ∈ Statement.VNP ℚ :=
  ExactArrivalVNP.member _ _ _ _ _ _ UnitSlabCircuitClasses.observation_bound

theorem size_transfer (k s : ℕ) (h : Statement.Computes (family.poly k) s) :
    Statement.Computes (Statement.perm ℚ k) s :=
  computes_of_labels _ ExactArrivalProjection.permanent h

/-- The lower bound is supplied by the formal permanent port, independently of the
    native Boolean tableau used for membership. -/
theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := by
  refine ⟨member,?_⟩
  rintro ⟨d,hd⟩
  obtain ⟨k₀,bound⟩ := OmegaMatching.rationalPermanentFixed
  obtain ⟨k,hk,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) k₀ d
  exact small (bound k hk _ (size_transfer k _ (hd k).2.2))

end D5.S3.Geometry.AngularReadouts.ExactArrivalCircuitClasses
