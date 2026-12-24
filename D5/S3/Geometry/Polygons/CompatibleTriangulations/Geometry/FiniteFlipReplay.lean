/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FiniteFlipReplay
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Family8All.allRows8_check
   digest: Finite flip replay for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FiniteSeedReplay

namespace CompatibleTriangulations

open Set

namespace FiniteMeshChecks

abbrev FlipMove (I : Type) := I × I × I × I

def flipStep {I : Type} [DecidableEq I]
    (s : Positive I) (faces : Faces I) (move : FlipMove I) : Option (Faces I) :=
  let (a,b,c,d) := move
  if decide (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
       {a,b,c} ∈ faces ∧ {a,c,d} ∈ faces ∧ s a c b ≠ s a c d ∧ s b d a ≠ s b d c) then
    some (insert {b,c,d} (insert {b,d,a} ((faces.erase {a,b,c}).erase {a,c,d})))
  else none

theorem flipStep_sound {I : Type} [DecidableEq I] {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) {old next : Faces I}
    (hold : MeshCertificate p (labels old)) (move : FlipMove I)
    (hstep : flipStep s old move = some next) :
    MeshCertificate p (labels next) := by
  obtain ⟨a,b,c,d⟩ := move
  simp only [flipStep] at hstep
  split at hstep
  next checked =>
    obtain ⟨hab,hac,had,hbc,hbd,hcd,hA,hB,hCross₁,hCross₂⟩ := of_decide_eq_true checked
    have hAB : ({a,b,c} : Face I) ≠ {a,c,d} := by
      intro e
      have hb : b ∈ ({a,c,d} : Face I) := e ▸ (by simp : b ∈ ({a,b,c} : Face I))
      simp [hab.symm,hbc,hbd] at hb
    let rest := (old.erase {a,b,c}).erase {a,c,d}
    have hBack : insert ({a,b,c} : Face I) (insert {a,c,d} rest) = old := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hAB.symm,hB⟩), Finset.insert_erase hA]
    have hRestore := congrArg labels hBack
    rw [labels_insert, labels_insert, set_triangle, set_triangle] at hRestore
    have hAbsent (U : Set I) (hU : U ∈ labels rest) : U ≠ {a,b,c} ∧ U ≠ {a,c,d} := by
      obtain ⟨F,hF,rfl⟩ := hU
      have hNotB := (Finset.mem_erase.mp hF).1
      have hNotA := (Finset.mem_erase.mp (Finset.mem_erase.mp hF).2).1
      constructor
      · intro e
        apply hNotA
        exact Finset.coe_injective (e.trans (set_triangle a b c).symm)
      · intro e
        apply hNotB
        exact Finset.coe_injective (e.trans (set_triangle a c d).symm)
    cases hstep
    rw [labels_insert, labels_insert, set_triangle, set_triangle]
    exact .flip a b c d hab hac had hbc hbd hcd
      (crossing_sound hp hm hab hac had hbc hbd hcd hCross₁ hCross₂)
      hAbsent (hRestore.symm ▸ hold)
  next => contradiction

def replayFlips {I : Type} [DecidableEq I]
    (s : Positive I) (faces : Faces I) : List (FlipMove I) → Option (Faces I)
  | [] => some faces
  | move :: tail => (flipStep s faces move).bind (fun next => replayFlips s next tail)

theorem replayFlips_sound {I : Type} [DecidableEq I] {p : I → CTPoint} {s : Positive I}
    (hp : ctGeneral p) (hm : Matches p s) (moves : List (FlipMove I)) {old next : Faces I}
    (hold : MeshCertificate p (labels old)) (h : replayFlips s old moves = some next) :
    MeshCertificate p (labels next) := by
  induction moves generalizing old with
  | nil => cases h; exact hold
  | cons move rest ih =>
      cases hstep : flipStep s old move with
      | none => simp [replayFlips,hstep] at h
      | some faces =>
          exact ih (flipStep_sound hp hm hold move hstep)
            (by simpa only [replayFlips,hstep,Option.bind_some] using h)

end FiniteMeshChecks

end CompatibleTriangulations
