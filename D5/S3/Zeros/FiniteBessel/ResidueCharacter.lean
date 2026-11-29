/- GID: D5/S3/Zeros/FiniteBessel/ResidueCharacter
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/ResidueCharacter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Residue characters constructed from the actual filling character. -/

import OmegaBuild.Commands
import D5.S3.Zeros.GRH.New.Filling.CrudeBoundDefs

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

open NumberField Matrix Finset Classical

namespace Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)

attribute [local instance] Classical.propDecidable

private abbrev PlaceIndex := Σ i, S.chosenPlaces i
private abbrev ResidueTuple := ∀ p : PlaceIndex S × Bool, ResField p.1.2.val

private def residueMap : Ô E →+ ResidueTuple S :=
  (RingHom.pi fun p ↦ S.reduceAboveG p).toAddMonoidHom

private theorem residueMap_surjective : Function.Surjective (residueMap S) := by
  intro t
  obtain ⟨a, ha⟩ := S.exists_reduceAboveG_eq t
  exact ⟨a, funext ha⟩

private def integralBesselChar : AddChar (Ô E) Circle :=
  ((ψf E).mulShift ((algebraMap E (𝔸f E)) (-S.ϖ.val⁻¹) *
    (S.gIdele⁻¹ : (𝔸f E)ˣ))).compAddMonoidHom (Ô E).subtype.toAddMonoidHom

private theorem integralBesselChar_apply (a : Ô E) :
    (integralBesselChar S a : ℂ) = S.selfDualChar (S.gIdele⁻¹ * a.val) := by
  simp [integralBesselChar, selfDualChar, mul_assoc]

private theorem residueMap_ker_le :
    (residueMap S).ker ≤ (integralBesselChar S).toAddMonoidHom.ker := by
  intro a ha
  have hmem : S.gIdele⁻¹ • a.val ∈ Ô E :=
    (S.inv_gIdele_smul_mem_iff a).2 (fun p ↦ congrFun ha p)
  change integralBesselChar S a = 1
  apply Circle.ext
  simpa [integralBesselChar_apply, integralBesselChar, selfDualChar, mul_assoc,
    Units.smul_def] using S.selfDualChar_eq_one_of_mem _ hmem

private def residueBesselChar : AddChar (ResidueTuple S) Circle :=
  AddChar.toAddMonoidHomEquiv.symm
    ((residueMap S).liftOfSurjective (residueMap_surjective S)
      ⟨(integralBesselChar S).toAddMonoidHom, residueMap_ker_le S⟩)

private theorem residueBesselChar_apply (a : Ô E) :
    residueBesselChar S (residueMap S a) = integralBesselChar S a := by
  change ((residueMap S).liftOfSurjective (residueMap_surjective S)
    ⟨(integralBesselChar S).toAddMonoidHom, residueMap_ker_le S⟩)
      (residueMap S a) = _
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

private def residueSingle (p : PlaceIndex S) (b : Bool) :
    ResField p.2.val →+ ResidueTuple S where
  toFun := Pi.single (p, b)
  map_zero' := by classical; simp
  map_add' := by classical; intros; simp

private def residueTheta (p : PlaceIndex S) : AddChar (ResField p.2.val) Circle :=
  (residueBesselChar S).compAddMonoidHom (residueSingle S p false)

private theorem integralBesselChar_star (a : Ô E) :
    integralBesselChar S (star a) = (integralBesselChar S a)⁻¹ := by
  simp only [integralBesselChar, AddChar.compAddMonoidHom_apply,
    AddChar.mulShift_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.comp_apply]
  rw [ψf_star]
  simp [← AddChar.map_neg_eq_inv, S.star_ϖ, gIdele, map_mul]

private theorem residueMap_star (a : Ô E) :
    residueMap S (star a) = fun p ↦ residueMap S a (p.1, !p.2) := by
  ext p
  rcases p with ⟨p, b⟩
  cases b <;> simp [residueMap, reduceAboveG]

private theorem residueBesselChar_swap (t : ResidueTuple S) :
    residueBesselChar S (fun p ↦ t (p.1, !p.2)) = (residueBesselChar S t)⁻¹ := by
  obtain ⟨a, rfl⟩ := residueMap_surjective S t
  rw [← residueMap_star, residueBesselChar_apply, residueBesselChar_apply,
    integralBesselChar_star]

private theorem residueBesselChar_single_true (p : PlaceIndex S) (a : ResField p.2.val) :
    residueBesselChar S (residueSingle S p true a) = (residueTheta S p a)⁻¹ := by
  classical
  have h : (fun q ↦ residueSingle S p false a (q.1, !q.2)) = residueSingle S p true a := by
    ext ⟨q, b⟩
    cases b <;> simp [residueSingle, Pi.single_apply]
  rw [← h, residueBesselChar_swap]
  rfl

private theorem residueBesselChar_factor (t : ResidueTuple S) :
    residueBesselChar S t =
      ∏ p, residueTheta S p (t (p, false) - t (p, true)) := by
  classical
  have ht : t = ∑ p, (residueSingle S p false (t (p, false)) +
      residueSingle S p true (t (p, true))) := by
    ext ⟨p, b⟩
    cases b <;> simp [residueSingle]
  have hsum (s : Finset (PlaceIndex S)) :
      residueBesselChar S (∑ p ∈ s, (residueSingle S p false (t (p, false)) +
        residueSingle S p true (t (p, true)))) =
      ∏ p ∈ s, residueTheta S p (t (p, false) - t (p, true)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      simp [hp, AddChar.map_add_eq_mul, ih, residueBesselChar_single_true,
        AddChar.map_sub_eq_div, residueTheta, div_eq_mul_inv]
  calc
    residueBesselChar S t = residueBesselChar S
        (∑ p, (residueSingle S p false (t (p, false)) +
          residueSingle S p true (t (p, true)))) := congrArg _ ht
    _ = _ := by simpa using hsum Finset.univ

private theorem residueBesselChar_factor_complex (t : ResidueTuple S) :
    Circle.coeHom (residueBesselChar S t) =
      ∏ p, Circle.coeHom (residueTheta S p (t (p, false) - t (p, true))) := by
  rw [residueBesselChar_factor, map_prod]

private theorem residueTheta_ne_one (p : PlaceIndex S) : residueTheta S p ≠ 1 := by
  intro htriv
  obtain ⟨a, ha⟩ := residueMap_surjective S (residueSingle S p false 1)
  have hzero (r : Ô E) : S.selfDualChar (r * (S.gIdele⁻¹ * a.val)) = 1 := by
    have hmul : residueMap S (r * a) =
        residueSingle S p false (S.reduceAboveG (p, false) r) := by
      ext q
      have hq := congrFun ha q
      simp only [residueMap, RingHom.toAddMonoidHom_eq_coe, RingHom.pi_apply] at hq ⊢
      rw [map_mul, hq]
      classical
      by_cases h : q = (p, false)
      · subst q; simp [residueSingle]
      · simp [residueSingle, Pi.single_apply, h]
    have hc := residueBesselChar_apply S (r * a)
    rw [hmul] at hc
    have hc' : integralBesselChar S (r * a) = 1 := hc.symm.trans (by
      change residueTheta S p _ = 1
      simp [htriv])
    have := congrArg (fun z : Circle ↦ (z : ℂ)) hc'
    simpa [integralBesselChar_apply, mul_assoc, mul_left_comm r.val] using this
  have hmem := (S.forall_selfDualChar_mul_eq_one_iff _).1 hzero
  have hz := (S.inv_gIdele_smul_mem_iff a).1 (by simpa [Units.smul_def] using hmem)
  have he := congrFun ha (p, false)
  have : (1 : ResField p.2.val) = 0 := by
    simpa [residueMap, residueSingle] using (he.symm.trans (hz (p, false)))
  exact one_ne_zero this

private def residueRootSum {F : Type} [CommRing F]
    (A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex F) : F :=
  ∑ a : Fin 𝔰.ϱ, A (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)

/-- The actual finite character of an integral filling matrix factors through constructed
nontrivial residue characters, with conjugate places contributing the inverse character. -/
theorem exists_residue_characters :
    ∃ θ : ∀ p : (Σ i, S.chosenPlaces i), AddChar (ResField p.2.val) ℂ,
      (∀ p, θ p ≠ 1) ∧
      (∀ a : Ô E, S.selfDualChar (S.gIdele⁻¹ * a.val) =
        ∏ p, θ p (S.reduceAboveG (p, false) a - S.reduceAboveG (p, true) a)) ∧
      (∀ u : S.latStabilizer, S.unipotentChar u =
        ∏ p, θ p ((∑ a : Fin 𝔰.ϱ, S.reduction u p.1 p.2
          (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ)) -
          ∑ a : Fin 𝔰.ϱ, S.idOrInvAdjoint true (S.reduction u p.1 p.2)
            (𝔰.besselFrame a.castSucc) (𝔰.besselFrame a.succ))) := by
  refine ⟨fun p ↦ Circle.coeHom.compAddChar (residueTheta S p), ?_, ?_, ?_⟩
  · intro p h
    apply residueTheta_ne_one S p
    ext a
    apply Circle.ext
    exact congrFun (congrArg (fun χ : AddChar (ResField p.2.val) ℂ ↦ ⇑χ) h) a
  · intro a
    rw [← integralBesselChar_apply, ← residueBesselChar_apply]
    simpa [residueMap] using residueBesselChar_factor_complex S (residueMap S a)
  · intro u
    let a : Ô E := ∑ j : Fin 𝔰.ϱ,
      ⟨u.val.val (𝔰.besselFrame j.castSucc) (𝔰.besselFrame j.succ), (mem_intGL.1 u.property).1 _ _⟩
    have hbase := (congrArg Circle.coeHom (residueBesselChar_apply S a)).symm.trans
      (residueBesselChar_factor_complex S (residueMap S a))
    have hmap (p : PlaceIndex S) (b : Bool) : S.reduceAboveG (p, b) a =
        residueRootSum (S.idOrInvAdjoint b (S.reduction u p.1 p.2)).val := by
      have h := S.intGL_map_reduceAboveG u p.1 p.2 b
      simpa [a, residueRootSum, map_sum] using
        congrArg (fun A ↦ residueRootSum A.val) h
    simpa [integralBesselChar_apply, unipotentChar, a, simpleRootSum,
      residueMap, hmap, idOrInvAdjoint] using hbase

end Filling
