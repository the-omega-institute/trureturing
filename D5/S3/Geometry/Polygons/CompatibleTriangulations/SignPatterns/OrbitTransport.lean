/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/OrbitTransport
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Orbit transport for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyPairProof
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.FastSignIndex

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

structure Transform (n : Nat) where
  labels : Fin n → Fin n
  reflection : Bool

def matchesTransform {n : Nat} (src dst : Nat) (w : Transform n) : Bool :=
  decide (Function.Injective w.labels) &&
    decide (∀ i j k : Fin n, i < j → j < k →
      (signsAt src (w.labels i) (w.labels j) (w.labels k) != w.reflection) =
        dst.testBit (fastIndex i j k))

theorem matchesTransform_sound {n : Nat} (hn : 3 ≤ n) (h8 : n ≤ 8)
    {p : Fin n → CTPoint} (hp : ctGeneral p) {src dst : Nat}
    (hs : Matches p (orderedSign src)) (w : Transform n)
    (h : matchesTransform src dst w = true) :
    ∃ f : Equiv.Perm (Fin n),
      Matches (orientMesh (p ∘ f) w.reflection) (orderedSign dst) := by
  have selected : Function.Injective w.labels ∧
      ∀ i j k : Fin n, i < j → j < k →
      (signsAt src (w.labels i) (w.labels j) (w.labels k) != w.reflection) =
        dst.testBit (fastIndex i j k) := by
    simpa only [matchesTransform, Bool.and_eq_true, decide_eq_true_eq] using h
  let f := Equiv.ofBijective w.labels ⟨selected.1,Finite.surjective_of_injective selected.1⟩
  refine ⟨f,orderedSign_matches (ctGeneral_orientMesh (ctGeneral_relabel hp f) _) ?_⟩
  intro i j k hij hjk
  have il : w.labels i ≠ w.labels j := selected.1.ne hij.ne
  have jl : w.labels j ≠ w.labels k := selected.1.ne hjk.ne
  have kl : w.labels k ≠ w.labels i := selected.1.ne (hij.trans hjk).ne.symm
  have piece := selected.2 i j k hij hjk
  rw [signsAt_eq (fastIndex_eq hn h8) src _ _ _ il jl kl,
    fastIndex_eq hn h8 i j k hij hjk] at piece
  rw [← piece]
  have hs' := matches_relabel_reflect hs hp f w.reflection
    (t := fun a b c => orderedSign src (f a) (f b) (f c) != w.reflection)
    (fun _ _ _ _ _ _ => rfl)
  apply Bool.eq_iff_iff.mpr
  exact (hs' i j k hij.ne hjk.ne (hij.trans hjk).ne.symm).trans
    (by simp only [coordinatesSignTable,decide_eq_true_eq])

end PackedSignSearch

end CompatibleTriangulations
