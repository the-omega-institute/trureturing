/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedEightPointProjection
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Marked Eight Point Projection). -/
import D5.S3.Geometry.LineAllEvenTenPoint.EightPointProjection
import D5.S3.Geometry.LineAllEvenTenPoint.SpatialLiftDeficit
import Mathlib.Data.Fintype.EquivFin

/-! Coordinates for the marked eight-point projection. -/

namespace LineAllEven42059

open scoped Classical
open Sweep.RealSweep (QuotientPlane baseCoordinates eq_of_baseCoordinates_eq_height_eq)

noncomputable section

/-- Linear equivalences transport the occupied lines in every direction. -/
theorem lineAllEven_image_linearEquiv {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] [DecidableEq W]
    {S : Finset V} (hLines : LineAllEven S) (T : V ≃ₗ[ℝ] W) :
    LineAllEven (S.image T) := by
  intro d hd
  let P := Submodule.span ℝ {T.symm d}
  let Q := Submodule.span ℝ {d}
  have hMap : P.map T.toLinearMap = Q := by
    simp [P, Q, Submodule.map_span]
  let E := Submodule.Quotient.equiv P Q T hMap
  have hComm : (directionProjection d : W → W ⧸ Q) ∘ T =
      E ∘ directionProjection (T.symm d) := by
    funext p
    change Q.mkQ (T p) = E (P.mkQ p)
    simp [E]
  rw [Finset.image_image, hComm, ← Finset.image_image, Finset.card_image_of_injective _ E.injective]
  exact hLines (T.symm d) (fun h => hd (T.symm.injective (h.trans (map_zero T.symm).symm)))

/-- An affinely spanning ten-point line-all-even configuration is linearly
equivalent to a marked lift on eight distinct quotient points. -/
theorem tenPoint_exists_marked_lift {S : Finset LiftedPoint}
    (hCard : S.card = 10) (hSpan : affineSpan ℝ (S : Set LiftedPoint) = ⊤)
    (hLines : LineAllEven S) :
    ∃ (d : LiftedPoint) (e : QuotientPlane d ≃ₗ[ℝ] QuotientPoint)
      (height : LiftedPoint →ₗ[ℝ] ℝ) (T : LiftedPoint ≃ₗ[ℝ] LiftedPoint)
      (q : Fin 8 → QuotientPoint) (M : Fin 8) (H : Finset ℝ) (z : Fin 8 → ℝ),
      d ≠ 0 ∧ height d = 1 ∧ (∀ p, T p = (baseCoordinates e p, height p)) ∧
      Function.Injective q ∧ H.card = 3 ∧ S.image T = liftedFinset q M H z ∧
      affineSpan ℝ (liftedFinset q M H z : Set LiftedPoint) = ⊤ ∧
      LineAllEven (liftedFinset q M H z) := by
  obtain ⟨d, m, hd, hEight, hm, hTriple, hSingleton⟩ :=
    tenPoint_exists_triple_projection hCard hSpan hLines
  let f := directionProjection d
  let I := S.image f
  have hRank : Module.finrank ℝ (QuotientPlane d) = 2 := by
    have h := (Submodule.span ℝ {d}).finrank_quotient_add_finrank
    rw [finrank_span_singleton hd] at h
    change Module.finrank ℝ (QuotientPlane d) + 1 = Module.finrank ℝ LiftedPoint at h
    simp only [Module.finrank_prod, Module.finrank_self] at h
    omega
  let e : QuotientPlane d ≃ₗ[ℝ] QuotientPoint :=
    LinearEquiv.ofFinrankEq (R := ℝ) (QuotientPlane d) QuotientPoint
      (by simpa only [Module.finrank_prod, Module.finrank_self] using hRank)
  obtain ⟨height, hh⟩ := Module.Projective.exists_dual_eq_one ℝ hd
  let L : LiftedPoint →ₗ[ℝ] LiftedPoint := (baseCoordinates e).prod height
  have hInj : Function.Injective L := fun _ _ h =>
    eq_of_baseCoordinates_eq_height_eq e height hh (congrArg Prod.fst h) (congrArg Prod.snd h)
  let T := LinearEquiv.ofBijective L ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  let u : I ≃ Fin 8 := Finset.equivFinOfCardEq hEight
  let M := u ⟨m, hm⟩
  let q := fun i : Fin 8 => e (u.symm i).val
  have hq : Function.Injective q := fun _ _ h => u.symm.injective (Subtype.ext (e.injective h))
  have hMark : (u.symm M).val = m := congrArg Subtype.val (u.symm_apply_apply ⟨m, hm⟩)
  let H := (projectionFiber S f m).image height
  have hH : H.card = 3 := by
    refine (Finset.card_image_of_injOn ?_).trans hTriple
    intro p hp p' hp' he
    have hpF := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hpF' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
    exact eq_of_baseCoordinates_eq_height_eq e height hh (congrArg e (hpF.trans hpF'.symm)) he
  have hRep (i : Fin 8) : ∃ p, p ∈ projectionFiber S f (u.symm i).val := by
    obtain ⟨p, hp, hfp⟩ := Finset.mem_image.mp (u.symm i).property
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hfp⟩⟩
  choose repr hRepr using hRep
  let z := fun i => height (repr i)
  have hOne (i : Fin 8) (hi : i ≠ M) :
      (projectionFiber S f (u.symm i).val).card ≤ 1 :=
    (hSingleton _ (u.symm i).property (fun h =>
      hi (u.symm.injective (Subtype.ext (h.trans hMark.symm))))).le
  have hImage : S.image T = liftedFinset q M H z := by
    ext v
    change v ∈ S.image T ↔ v ∈ (liftedFinset q M H z : Set LiftedPoint)
    rw [coe_liftedFinset]
    change v ∈ S.image T ↔ ∃ i, v.1 = q i ∧ if i = M then v.2 ∈ H else v.2 = z i
    constructor
    · intro hv
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
      let i := u ⟨f p, Finset.mem_image_of_mem f hp⟩
      have hi : (u.symm i).val = f p :=
        congrArg Subtype.val (u.symm_apply_apply ⟨f p, Finset.mem_image_of_mem f hp⟩)
      refine ⟨i, congrArg e hi.symm, ?_⟩
      by_cases he : i = M
      · rw [ite_eq_left he]
        have hpm : f p = m := hi.symm.trans ((congrArg (fun j => (u.symm j).val) he).trans hMark)
        exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpm⟩, rfl⟩
      · rw [ite_eq_right he]
        have hpF : p ∈ projectionFiber S f (u.symm i).val :=
          Finset.mem_filter.mpr ⟨hp, hi.symm⟩
        exact congrArg height (Finset.card_le_one.mp (hOne i he) _ hpF _ (hRepr i))
    · rintro ⟨i, hBase, hHeight⟩
      by_cases hi : i = M
      · subst i
        rw [ite_eq_left rfl] at hHeight
        obtain ⟨p, hp, hpHeight⟩ := Finset.mem_image.mp hHeight
        obtain ⟨hpS, hpF⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_image.mpr ⟨p, hpS,
          Prod.ext ((congrArg e (hpF.trans hMark.symm)).trans hBase.symm) hpHeight⟩
      · rw [ite_eq_right hi] at hHeight
        obtain ⟨hpS, hpF⟩ := Finset.mem_filter.mp (hRepr i)
        exact Finset.mem_image.mpr ⟨repr i, hpS,
          Prod.ext ((congrArg e hpF).trans hBase.symm) hHeight.symm⟩
  refine ⟨d, e, height, T, q, M, H, z, hd, hh, fun _ => rfl, hq, hH, hImage, ?_, ?_⟩
  · rw [← hImage, Finset.coe_image]
    change affineSpan ℝ (T.toLinearMap.toAffineMap '' (S : Set LiftedPoint)) = ⊤
    exact AffineMap.span_eq_top_of_surjective _ T.surjective hSpan
  · rw [← hImage]
    exact lineAllEven_image_linearEquiv hLines T

end
end LineAllEven42059

#check LineAllEven42059.tenPoint_exists_marked_lift
#print axioms LineAllEven42059.lineAllEven_image_linearEquiv
#print axioms LineAllEven42059.tenPoint_exists_marked_lift
