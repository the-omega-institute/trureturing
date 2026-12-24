/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FamilyCertificate
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Family8All.allRows8_check
   digest: Family certificate for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedBoundary

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

structure FamilyWitness (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  seeds : List (SeedMove (Fin n))
  flips : List (FlipMove (Fin n))
  relabel : Fin n → Fin n

def FamilyWitness.check {n : Nat} (s : Positive (Fin n))
    (w : FamilyWitness n) (T : Faces (Fin n)) : Bool :=
  tripleDistinct w.a w.b w.c && decide (Function.Injective w.relabel) &&
    match replaySeed s ({w.a,w.b,w.c},{{w.a,w.b,w.c}}) w.seeds with
    | none => false
    | some (used, first) =>
      used == Finset.univ &&
        match replayFlips s first w.flips with
        | none => false
        | some faces => faces.image (Finset.image w.relabel) == T

theorem labels_image {n : Nat} (e : Fin n ≃ Fin n) (T : Faces (Fin n)) :
    labels (T.image (Finset.image e)) =
      (fun s : Set (Fin n) => e '' s) '' labels T := by
  ext U
  simp only [labels, mem_ofPred_eq]
  constructor
  · rintro ⟨F,hF,heq⟩
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    exact ⟨↑G, ⟨G,hG,rfl⟩,by simpa only [Finset.coe_image] using heq⟩
  · rintro ⟨S,⟨F,hF,heq⟩,rfl⟩
    exact ⟨F.image e,Finset.mem_image.mpr ⟨F,hF,rfl⟩, by rw [Finset.coe_image,heq]⟩

theorem FamilyWitness.sound {n : Nat} {s : Positive (Fin n)} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (hs : Matches p s)
    (w : FamilyWitness n) (T : Faces (Fin n)) (h : w.check s T = true) :
    ∃ e : Equiv.Perm (Fin n), ctMesh (p ∘ e) (convexHull ℝ (range p)) (labels T) := by
  simp only [FamilyWitness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hDistinct,hInj⟩,h⟩ := h
  cases hStart : replaySeed s ({w.a,w.b,w.c},{{w.a,w.b,w.c}}) w.seeds with
  | none => simp [hStart] at h
  | some t =>
    obtain ⟨used, first⟩ := t
    rw [hStart] at h
    obtain ⟨hUsed,hRemaining⟩ := Bool.and_eq_true_iff.mp h
    have heq : used = Finset.univ := beq_iff_eq.mp hUsed
    subst used
    have hInitial : MeshCertificate p (labels first) :=
      replayFromTriangle_sound hp hs hDistinct w.seeds hStart
    cases hFinish : replayFlips s first w.flips with
    | none => simp [hFinish] at hRemaining
    | some faces =>
      rw [hFinish] at hRemaining
      have hFaces : faces.image (Finset.image w.relabel) = T := beq_iff_eq.mp hRemaining
      let e := Equiv.ofBijective w.relabel ⟨hInj,Finite.surjective_of_injective hInj⟩
      have hMesh := (replayFlips_sound hp hs w.flips hInitial hFinish).mesh hp
      have hm := ctMesh_relabel p e.symm _ _ hMesh
      have hSet := labels_image e faces
      change labels (faces.image (Finset.image w.relabel)) = _ at hSet
      rw [hFaces] at hSet
      exact ⟨e.symm,by simpa only [Equiv.symm_symm,← hSet] using hm⟩

theorem compatible_of_relabelled_meshes {n : Nat}
    {p q : Fin n → CTPoint} {T : Faces (Fin n)} (f g : Equiv.Perm (Fin n))
    (hP : ctMesh (p ∘ f) (convexHull ℝ (range p)) (labels T))
    (hQ : ctMesh (q ∘ g) (convexHull ℝ (range q)) (labels T)) :
    ∃ e : Fin n ≃ Fin n, ctCompatible p (q ∘ e) := by
  have hm : ctCompatible (p ∘ f) (q ∘ g) := by
    refine ⟨labels T,?_,?_⟩
    · simpa only [Function.Surjective.range_comp f.surjective] using hP
    · simpa only [Function.Surjective.range_comp g.surjective] using hQ
  obtain h' := ctCompatible_relabel (p ∘ f) (q ∘ g) f.symm hm
  have hc : (p ∘ f) ∘ f.symm = p := funext fun x => congrArg p (f.apply_symm_apply x)
  have hd : (q ∘ g) ∘ f.symm = q ∘ (f.symm.trans g) := by funext i; rfl
  exact ⟨f.symm.trans g, by simpa only [hc,hd] using h'⟩

end PackedSignSearch

end CompatibleTriangulations
