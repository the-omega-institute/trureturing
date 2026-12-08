/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabCircuitClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabCircuitClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unpinned unit-slab family has a native rectangular VNP witness and inherits the imported rational permanent circuit lower bound. -/
import D5.S3.Geometry.AngularReadouts.RectangularRayVNP
import D5.S3.Geometry.AngularReadouts.UnitSlabVisibleProjection

namespace D5.S3.Geometry.AngularReadouts.UnitSlabCircuitClasses
open UnitSlabVisibleProjection IntervalDifferenceCompiler SparseSlotOrientations
set_option autoImplicit false

def frames (k : ℕ) := length (bans k)+1

noncomputable def family : Statement.Family ℚ :=
  RectangularRayVNP.family frames (fun _ => ∅) (fun k => compile (bans k)) (fun _ => 0)
    (fun k => UnitSlabRecords.box (frames k))

theorem observation_bound : ∃ a : ℕ, ∀ k, frames k+(compile (bans k)).length+0≤k^a+a := by
  refine ⟨max (8*(1+5)) ((1+5)^8),fun k => ?_⟩
  obtain ⟨f,w⟩ := resources k
  rw [frames,f,w]
  have h := SharedSlotBoxVP.power_envelope 8 1 k (k+4) (by simp)
  apply le_trans _ h
  ring_nf
  omega

theorem member : family ∈ Statement.VNP ℚ := RectangularRayVNP.member _ _ _ _ _ observation_bound

/-- Apply the lower bound already transferred by the ordinary permanent projection. -/
theorem not_vp : family ∉ Statement.VP ℚ := by
  rintro ⟨d,hd⟩
  obtain ⟨k₀,h⟩ := inherited_bound
  obtain ⟨k,hk,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) k₀ d
  exact small (h k hk _ (hd k).2.2)

theorem classification : family ∈ Statement.VNP ℚ ∧ family ∉ Statement.VP ℚ := ⟨member,not_vp⟩

end D5.S3.Geometry.AngularReadouts.UnitSlabCircuitClasses
