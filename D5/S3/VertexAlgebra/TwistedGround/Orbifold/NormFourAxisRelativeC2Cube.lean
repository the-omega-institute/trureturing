/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cube
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Vanishing of the cube of the minus-two axis action modulo relative C2. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2Product

/-! Relative C₂ of the actual fixed norm-four axis acting on the negative twisted sector.
The fixed-source integer mode law comes from `OriginalOrbifoldField.fixedParitySlice_borcherds`.
The mode reductions follow Dong–Li–Mason, arXiv:q-alg/9703016v2, §12. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open LatticeInvolution (FixedCarrier fixedMode)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open HalfFock.NormFourFirstGradeSpectrum (normFourFixedSource)
open Lattice.NormFourVacuumIrreducible (vacuumDescendants)

open private vector_mem
  from D5.S3.VertexAlgebra.Lattice.NormFourVacuumVertexAlgebra
open private product associative_mod_c2 from D5.S3.VertexAlgebra.Lattice.NormFourVacuumC2Algebra
open private cube_mem_c2 from D5.S3.VertexAlgebra.Lattice.NormFourVacuumC2

variable {D : LatticeData} {hu : IsUnit D.G.det} {a : Charge D} {s : ℂ}

open private fixedInclusion from D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

local notation "C" => relativeC2 D hu a s
local notation "π" => Submodule.mkQ (relativeC2 D hu a s)

private def axis (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) : Axis D a s :=
  ⟨Lattice.NormFourVirasoroVector.vector D a s, vector_mem D a ha s hs⟩

/-- Actual Virasoro modes of the fixed axis on the odd sector. -/
abbrev axisMode (D : LatticeData) (hu : IsUnit D.G.det) (a : Charge D) (s : ℂ) (n : ℤ) :
    Module.End ℂ (Odd D hu) :=
  ρ (normFourFixedSource D a s) (n + 1)

local notation "L" => axisMode D hu a s

private theorem fixedInclusion_axis (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) :
    fixedInclusion (axis ha hs) = normFourFixedSource D a s := Subtype.ext rfl

private def evaluatedMode (n : ℤ) (m : Odd D hu) : FixedCarrier D →ₗ[ℂ] Odd D hu where
  toFun u := ρ u n m
  map_add' u v := by
    apply Subtype.ext
    change (LatticeHalfFockCorrectedField.correctedField D hu (u.val + v.val)).coeff
      (2 * (-n-1)) m.val =
        (LatticeHalfFockCorrectedField.correctedField D hu u.val).coeff (2 * (-n-1)) m.val +
        (LatticeHalfFockCorrectedField.correctedField D hu v.val).coeff (2 * (-n-1)) m.val
    simp [map_add]
  map_smul' z u := by
    apply Subtype.ext
    change (LatticeHalfFockCorrectedField.correctedField D hu (z • u.val)).coeff
      (2 * (-n-1)) m.val =
        z • (LatticeHalfFockCorrectedField.correctedField D hu u.val).coeff (2 * (-n-1)) m.val
    simp [map_smul]

theorem vacuum_c2_acts_trivially (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u : Axis D a s) (h : u.val ∈ Lattice.NormFourVacuumC2.C2 D a s) (m : Odd D hu) :
    ρ (fixedInclusion u) (-1) m ∈ C := by
  let P := (C).comap (evaluatedMode (-1) m)
  have contain : Lattice.NormFourVacuumC2.C2 D a s ≤ P.map (LatticeInvolution.fixedSpace D).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, w, hv, hw, rfl⟩
    let v' : Axis D a s := ⟨v, hv⟩
    let w' : Axis D a s := ⟨w, hw⟩
    refine Submodule.mem_map.mpr ⟨fixedMode D (fixedInclusion v') (-2) (fixedInclusion w'), ?_, rfl⟩
    exact minus_two_iterate_mem ha hs v' w' m
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp (contain h)
  have hw' : w = fixedInclusion u := Subtype.ext he
  exact hw' ▸ hw

private theorem source_cube_mem (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) :
    let e := axis ha hs
    let e2 := product D a ha s hs e e
    (product D a ha s hs e2 e).val ∈ Lattice.NormFourVacuumC2.C2 D a s := by
  let v := Lattice.NormFourVirasoroVector.vector D a s
  let V := vacuumDescendants D a s
  let P := Lattice.NormFourVacuumC2.C2 D a s
  let Z := LatticeAllStateField.vacuum D
  let m := LatticeAllStateReconstruction.mu D
  have hv : v ∈ V := vector_mem D a ha s hs
  have creation : m v (-1) Z = v := LatticeAllStateField.stateField_creation D v
  let twice := fun w => m v (-1) (m v (-1) w)
  have hR : twice v ∈ P := by
    have hc : twice (m v (-1) Z) ∈ P := cube_mem_c2 D a ha s hs
    have hcast : twice (m v (-1) Z) = twice v := congrArg twice creation
    exact Eq.mp (congrArg (fun w => w ∈ P) hcast) hc
  have eq := associative_mod_c2 D a ha s hs v v v hv hv hv
  have hm : m (m v (-1) v) (-1) v ∈ P :=
    (P.sub_mem_iff_left hR).mp eq
  exact hm

/-- The checked vacuum cubic relation acts on the actual twisted odd sector modulo relative C₂. -/
theorem axis_cube_mod (ha : bilinear D a a = 4) (hs : s ^ 2 = 1) (m : Odd D hu) :
    π (L (-2) (L (-2) (L (-2) m))) = 0 := by
  let e := axis ha hs
  let e2 := product D a ha s hs e e
  let e3 := product D a ha s hs e2 e
  let q : _ := fun (m : Odd D hu) => π m
  change q (L (-2) (L (-2) (L (-2) m))) = 0
  have source_zero := source_cube_mem ha hs
  have hz : π (ρ (fixedInclusion e3) (-1) m) = 0 :=
    (@Submodule.Quotient.mk_eq_zero ℂ (Odd D hu) _ _ (paritySpace D hu (-1)).addCommGroup
      (paritySpace D hu (-1)).module C).mpr
        (vacuum_c2_acts_trivially ha hs e3 source_zero m)
  have hp (u v : Axis D a s) :
      fixedInclusion (product D a ha s hs u v) =
        fixedMode D (fixedInclusion u) (-1) (fixedInclusion v) := Subtype.ext rfl
  have outer : π (ρ (fixedInclusion e3) (-1) m) =
      π (ρ (fixedInclusion e2) (-1) (ρ (fixedInclusion e) (-1) m)) := by
    rw [show fixedInclusion e3 = _ from hp e2 e]
    exact minus_one_iterate_mod ha hs e2 e m
  have inner : π (ρ (fixedInclusion e2) (-1) (ρ (fixedInclusion e) (-1) m)) =
      π (ρ (fixedInclusion e) (-1) (ρ (fixedInclusion e) (-1) (ρ (fixedInclusion e) (-1) m))) := by
    rw [show fixedInclusion e2 = _ from hp e e]
    exact minus_one_iterate_mod ha hs e e _
  let z : Module.End ℂ (Odd D hu) := ρ (fixedInclusion e) (-1)
  have v : q (z (z (z m))) = 0 := inner.symm.trans (outer.symm.trans hz)
  have he : fixedInclusion e = normFourFixedSource D a s := fixedInclusion_axis ha hs
  have step (w : Odd D hu) : z w = L (-2) w :=
    congrArg (fun u => ρ (hu := hu) u (-1) w) he
  have apply3 : z (z (z m)) = L (-2) (L (-2) (L (-2) m)) :=
    (step _).trans (congrArg (L (-2)) ((step _).trans (congrArg (L (-2)) (step _))))
  exact (congrArg q apply3).symm.trans v

#print axioms vacuum_c2_acts_trivially
#print axioms axis_cube_mod

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2
