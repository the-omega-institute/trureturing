/- GID: D5/S3/Combinatorics/Permutation/Wachs/Simplicity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Wachs/Simplicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordinary and signed even Wachs polytopes are simple in their original window coordinates. -/

import D5.S3.Combinatorics.Permutation.Wachs.OrdinaryProduct
import D5.S3.Combinatorics.Permutation.Wachs.SignedProduct
import D5.S3.Combinatorics.Permutation.Wachs.OrbitSimplicity

open Set
open WachsOrbitSimplicity (EdgeAt IsSimple)
open scoped BigOperators

namespace WachsJointEndpoint

/-- The usual two-endpoint face condition, with incidence and intrinsic dimension one. -/
theorem edgeAt_iff_incident_oneFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P F : Set E) (v : E) :
    (∃! edge : EdgeAt P v, edge.val = F) ↔
    (v ∈ F ∧ Convex ℝ F ∧ F ⊆ P ∧
      (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ F, z ∈ openSegment ℝ x y → x ∈ F ∧ y ∈ F) ∧
      Module.finrank ℝ (affineSpan ℝ F).direction = 1) := by
  constructor
  · rintro ⟨⟨G, hv, hconv, hface, hdim⟩, hEq, _⟩
    change G = F at hEq
    subst G
    exact ⟨hv, hconv, hface.subset, fun _ hx _ hy _ hz hseg =>
      ⟨hface.left_mem_of_mem_openSegment hx hy hz hseg,
        hface.right_mem_of_mem_openSegment hx hy hz hseg⟩, hdim⟩
  · rintro ⟨hv, hconv, hsub, hface, hdim⟩
    have he : IsExtreme ℝ P F :=
      ⟨hsub, fun x hx y hy z hz hseg => (hface x hx y hy z hz hseg).1⟩
    exact ⟨⟨F, hv, hconv, he, hdim⟩, rfl, fun edge hEq => Subtype.ext hEq⟩

private theorem finrank_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (P : Set E) :
    Module.finrank ℝ (affineSpan ℝ (e '' P)).direction =
      Module.finrank ℝ (affineSpan ℝ P).direction := by
  change Module.finrank ℝ (affineSpan ℝ (e.toLinearMap.toAffineMap '' P)).direction = _
  rw [← AffineSubspace.map_span, AffineSubspace.map_direction]
  exact e.finrank_map_eq _

private theorem signedOrbit_eq {m : ℕ} (a : WachsSignedProduct.BlockVector m) :
    WachsSignedProduct.signedOrbit a = WachsOrbitSimplicity.signedOrbit a := by
  ext x
  constructor
  · rintro ⟨p, s, rfl⟩
    exact ⟨(p, s), rfl⟩
  · rintro ⟨⟨p, s⟩, rfl⟩
    exact ⟨p, s, rfl⟩

private theorem signGenerators_eq_corners (m : ℕ) :
    WachsOrdinaryProduct.signGenerators m =
      WachsOrbitSimplicity.signedOrbit (WachsOrbitSimplicity.cubeTop m) := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨(Equiv.refl _, fun i => decide (b i ≠ 0)), ?_⟩
    funext i
    by_cases hi : b i = 0 <;>
      simp [hi, WachsOrbitSimplicity.cubeTop, WachsOrdinaryProduct.orientationSign]
  · rintro ⟨⟨p, s⟩, rfl⟩
    refine ⟨fun i => if s i then 1 else 0, ?_⟩
    funext i
    cases hs : s i <;>
      simp [hs, WachsOrbitSimplicity.cubeTop, WachsOrdinaryProduct.orientationSign]

private theorem cubeVertices_eq_corners (m : ℕ) :
    WachsSignedProduct.cubeVertices m =
      WachsOrbitSimplicity.signedOrbit (WachsOrbitSimplicity.cubeTop m) := by
  ext x
  constructor
  · intro hx
    refine ⟨(Equiv.refl _, fun i => decide (x i = -1)), ?_⟩
    funext i
    rcases hx i with hi | hi <;> norm_num [hi, WachsOrbitSimplicity.cubeTop]
  · rintro ⟨⟨p, s⟩, rfl⟩ i
    cases hs : s i <;> simp [hs, WachsOrbitSimplicity.cubeTop]

/-- The original ordinary Wachs hull, with every mean and corner independently realized. -/
theorem ordinary_original (m : ℕ) (hm : 0 < m) :
    let P := WachsOrdinaryProduct.polytope m
    P.extremePoints ℝ = WachsOrdinaryProduct.generators m ∧
    WachsOrdinaryProduct.pairMeanDifference m '' P.extremePoints ℝ =
      WachsOrdinaryProduct.meanGenerators m ×ˢ WachsOrdinaryProduct.signGenerators m ∧
    Module.finrank ℝ (affineSpan ℝ P).direction = 2 * m - 1 ∧
    IsSimple P ∧
    ∀ v ∈ P.extremePoints ℝ, Finite (EdgeAt P v) ∧ Nat.card (EdgeAt P v) = 2 * m - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  dsimp only
  let m := n + 1
  let P := WachsOrdinaryProduct.polytope m
  let e := WachsOrdinaryProduct.pairMeanDifferenceLinear m
  let w := WachsOrdinaryProduct.weight (m := m)
  have hw : StrictMono w := by
    intro i j hij
    have hval : (i.val : ℝ) < j.val := by exact_mod_cast hij
    change 2 * (i.val : ℝ) + 3 / 2 < 2 * (j.val : ℝ) + 3 / 2
    linarith
  have hmean : WachsOrdinaryProduct.meanGenerators m =
      WachsOrbitSimplicity.ordinaryOrbit w := rfl
  have hsign := signGenerators_eq_corners m
  have himage : e '' P = WachsOrbitSimplicity.ordinaryProduct w m := by
    change WachsOrdinaryProduct.pairMeanDifference m '' P = _
    rw [WachsOrdinaryProduct.polytope_image, hmean, hsign]
    rfl
  have hvertex : e '' P.extremePoints ℝ =
      WachsOrdinaryProduct.meanGenerators m ×ˢ WachsOrdinaryProduct.signGenerators m := by
    rw [image_extremePoints (𝕜 := ℝ), himage, extremePoints_prod,
      WachsOrbitSimplicity.ordinaryOrbit_eq_vertices hw, WachsOrbitSimplicity.cube_vertices,
      hmean, hsign]
  have hgen : P.extremePoints ℝ = WachsOrdinaryProduct.generators m :=
    e.injective.image_injective (hvertex.trans (WachsOrdinaryProduct.generator_image m).symm)
  have hdim : Module.finrank ℝ (affineSpan ℝ P).direction = 2 * m - 1 := by
    rw [← finrank_image e P, himage, WachsOrbitSimplicity.ordinaryProduct_finrank hw m]
    dsimp [m]
    omega
  have hsimple : IsSimple P := by
    have h := WachsOrbitSimplicity.ordinaryProduct_affineImage_simple hw e.symm.toAffineEquiv
    rw [← himage] at h
    change IsSimple (e.toEquiv.symm '' (e.toEquiv '' P)) at h
    simpa only [Equiv.symm_image_image] using h
  refine ⟨hgen, hvertex, hdim, hsimple, fun v hv => ?_⟩
  simpa only [hdim] using hsimple v hv

/-- The original signed Wachs hull, with independent block-mean signs and cube corners. -/
theorem signed_original (m : ℕ) (hm : 0 < m) :
    let P := convexHull ℝ (WachsSignedProduct.generators m)
    P.extremePoints ℝ = WachsSignedProduct.generators m ∧
    WachsSignedProduct.pairMap m '' P.extremePoints ℝ =
      WachsSignedProduct.signedOrbit (WachsSignedProduct.weight (m := m)) ×ˢ
        WachsSignedProduct.cubeVertices m ∧
    Module.finrank ℝ (affineSpan ℝ P).direction = 2 * m ∧
    IsSimple P ∧
    ∀ v ∈ P.extremePoints ℝ, Finite (EdgeAt P v) ∧ Nat.card (EdgeAt P v) = 2 * m := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  dsimp only
  let m := n + 1
  let P := convexHull ℝ (WachsSignedProduct.generators m)
  let e := WachsSignedProduct.pairMap m
  let w := WachsSignedProduct.weight (m := m)
  have hw : StrictMono w := WachsSignedProduct.weight_strictMono
  have hp : 0 < w 0 := WachsSignedProduct.weight_pos 0
  have hmean := signedOrbit_eq w
  have hsign := cubeVertices_eq_corners m
  have himage : e '' P = WachsOrbitSimplicity.signedProduct w m := by
    change WachsSignedProduct.pairMap m '' convexHull ℝ (WachsSignedProduct.generators m) = _
    rw [WachsSignedProduct.convexHull_product, hmean, hsign]
    rfl
  have hvertex : e '' P.extremePoints ℝ =
      WachsSignedProduct.signedOrbit w ×ˢ WachsSignedProduct.cubeVertices m := by
    rw [image_extremePoints (𝕜 := ℝ), himage, extremePoints_prod,
      WachsOrbitSimplicity.signedOrbit_eq_vertices hw hp, WachsOrbitSimplicity.cube_vertices,
      hmean, hsign]
  have hgen : P.extremePoints ℝ = WachsSignedProduct.generators m :=
    e.injective.image_injective (hvertex.trans (WachsSignedProduct.image_generators m).symm)
  have hdim : Module.finrank ℝ (affineSpan ℝ P).direction = 2 * m :=
    WachsSignedProduct.window_intrinsic_dimension m
  have hsimple : IsSimple P := by
    have h := WachsOrbitSimplicity.signedProduct_affineImage_simple hw hp e.symm.toAffineEquiv
    rw [← himage] at h
    change IsSimple (e.toEquiv.symm '' (e.toEquiv '' P)) at h
    simpa only [Equiv.symm_image_image] using h
  refine ⟨hgen, hvertex, hdim, hsimple, fun v hv => ?_⟩
  simpa only [hdim] using hsimple v hv

end WachsJointEndpoint
