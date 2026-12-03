/- GID: D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Construct disjoint maximal arcs by translation and projectivity. -/

import D5.S3.Geometry.FiniteGeometry.HegerNagy.NormIncidence
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.RingTheory.AdjoinRoot

section ProjectiveEndpoint

set_option autoImplicit false

namespace HegerNagy

noncomputable section

variable {F G V W : Type*} [Field F] [Field G]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module G W]

/-- The size and line intersections of a maximal degree-four arc over a finite field.
The ambient vector space is three-dimensional in the projective-plane applications. -/
def IsMaximalFourArc (S : Set (Projectivization F V)) : Prop :=
  S.ncard = 3 * Nat.card F + 4 ∧
    ∀ L : Submodule F V, Module.finrank F L = 2 →
      (S ∩ (L.projectivization : Set _)).ncard = 0 ∨
        (S ∩ (L.projectivization : Set _)).ncard = 4

/-- The projective-plane conclusion of Héger–Nagy, Conjecture 4.5, over a given field. -/
def HasDisjointFourArcs (F : Type*) [Field F] : Prop :=
  ∃ A B : Set (Projectivization F (Fin 3 → F)),
    IsMaximalFourArc A ∧ IsMaximalFourArc B ∧ Disjoint A B

section Semilinear

variable {σ : F →+* G} {τ : G →+* F} [RingHomInvPair σ τ] [RingHomInvPair τ σ]

/-- A semilinear change of homogeneous coordinates induces an equivalence of projective points. -/
private def projectiveEquiv (e : V ≃ₛₗ[σ] W) :
    Projectivization F V ≃ Projectivization G W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv := Projectivization.ind fun v hv => by simp [Projectivization.map_mk]
  right_inv := Projectivization.ind fun w hw => by simp [Projectivization.map_mk]

@[simp]
private theorem projectiveEquiv_mk (e : V ≃ₛₗ[σ] W) (v : V) (hv : v ≠ 0) :
    projectiveEquiv e (Projectivization.mk F v hv) =
      Projectivization.mk G (e v) (e.map_ne_zero_iff.mpr hv) :=
  rfl

/-- The inverse image of a projective line is the projectivization of the vector-space comap. -/
private theorem preimage_projectiveEquiv (e : V ≃ₛₗ[σ] W) (L : Submodule G W) :
    projectiveEquiv e ⁻¹' (L.projectivization : Set _) =
      ((L.comap e.toLinearMap).projectivization : Set _) := by
  ext p
  induction p using Projectivization.ind with
  | h v hv =>
    change projectiveEquiv e (Projectivization.mk F v hv) ∈ L.projectivization ↔
      Projectivization.mk F v hv ∈ (L.comap e.toLinearMap).projectivization
    simp only [projectiveEquiv_mk, Submodule.mk_mem_projectivization_iff,
      Submodule.mem_comap, LinearEquiv.coe_coe]

/-- Arc size and the zero-or-four condition transport along a semilinear equivalence. -/
private theorem IsMaximalFourArc.image (e : V ≃ₛₗ[σ] W)
    {S : Set (Projectivization F V)} (hS : IsMaximalFourArc S) :
    IsMaximalFourArc (projectiveEquiv e '' S) := by
  refine ⟨?_, fun L hL => ?_⟩
  · let r := RingHomInvPair.toRingEquiv σ τ
    rw [Set.ncard_image_of_injective _ (projectiveEquiv e).injective, hS.1,
      Nat.card_congr r.toEquiv]
  · have hrank : Module.finrank F (L.comap e.toLinearMap) = Module.finrank G L := by
      let f := e.ofSubmodule' L
      let r := RingHomInvPair.toRingEquiv σ τ
      have hr := lift_rank_eq_of_equiv_equiv r f.toAddEquiv r.bijective f.map_smulₛₗ
      simpa only [Module.finrank, Cardinal.toNat_lift] using congrArg Cardinal.toNat hr
    rw [← Set.image_inter_preimage, Set.ncard_image_of_injective _ (projectiveEquiv e).injective,
      preimage_projectiveEquiv]
    exact hS.2 _ (hrank.trans hL)

end Semilinear

/-- Field isomorphisms identify the existence assertions in the two coordinate planes. -/
theorem HasDisjointFourArcs.of_ringEquiv (h : HasDisjointFourArcs F) (r : F ≃+* G) :
    HasDisjointFourArcs G := by
  let : RingHomInvPair r.toRingHom r.symm.toRingHom := RingHomInvPair.of_ringEquiv r
  let : RingHomInvPair r.symm.toRingHom r.toRingHom := RingHomInvPair.of_ringEquiv r.symm
  let e : (Fin 3 → F) ≃ₛₗ[r.toRingHom] (Fin 3 → G) :=
    { toFun := fun v i => r (v i)
      invFun := fun v i => r.symm (v i)
      left_inv := fun v => funext (fun i => r.symm_apply_apply (v i))
      right_inv := fun v => funext (fun i => r.apply_symm_apply (v i))
      map_add' := fun v w => funext (fun i => map_add r (v i) (w i))
      map_smul' := fun a v => funext (fun i => map_mul r a (v i)) }
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  exact ⟨_, _, hA.image e, hB.image e,
    (Set.disjoint_image_iff (projectiveEquiv e).injective).mpr hAB⟩

variable {E : Type*} [Field E] [Algebra F E] [Finite F] [Finite E] [CharP F 2] [CharP E 2]

/-- The norm-arc construction, stated using Mathlib's projective subspaces for lines. -/
private theorem isMaximalFourArc_projectiveNormArc (hd : Module.finrank F E = 2)
    (c : E) (H : AddSubgroup F) (hH : Nat.card H = 4) :
    IsMaximalFourArc (projectiveNormArc c H) := by
  refine ⟨card_projectiveNormArc hd c H hH, fun L hL => ?_⟩
  have hline : (L.projectivization : Set _) = linePoints L :=
    Set.ext (Submodule.mem_projectivization_iff_submodule_le L)
  rw [hline]
  exact projectiveLine_card_inter hd c H hH L hL

omit [Finite F] [Finite E] [CharP F 2] [CharP E 2] in
/-- Two disjoint arcs in quadratic-extension coordinates give the assertion in the coordinate plane. -/
private theorem hasDisjointFourArcs_of_quadratic (hd : Module.finrank F E = 2)
    {A B : Set (Projectivization F (E × F))}
    (hA : IsMaximalFourArc A) (hB : IsMaximalFourArc B) (hAB : Disjoint A B) :
    HasDisjointFourArcs F := by
  let : Module.Finite F E := Module.finite_of_finrank_pos (by rw [hd]; decide)
  let e : (E × F) ≃ₗ[F] (Fin 3 → F) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod, hd, Module.finrank_self, Module.finrank_pi, Fintype.card_fin])
  exact ⟨_, _, hA.image e, hB.image e,
    (Set.disjoint_image_iff (projectiveEquiv e).injective).mpr hAB⟩

/-- The trace certificate for norm arcs with affine centers zero and one. -/
def TranslationCertificate (H K : AddSubgroup F) : Prop :=
  ∀ h ∈ H, ∀ k ∈ K, h + k ≠ 1 ∧ absTrace F (h / (1 + h + k) ^ 2) = 0

/-- A certificate gives disjoint maximal degree-four arcs in the coordinate plane. -/
private theorem hasDisjointFourArcs_of_translation_in (hd : Module.finrank F E = 2)
    (H K : AddSubgroup F) (hH : Nat.card H = 4) (hK : Nat.card K = 4)
    (hcert : TranslationCertificate H K) : HasDisjointFourArcs F :=
  hasDisjointFourArcs_of_quadratic hd
    (isMaximalFourArc_projectiveNormArc hd 0 H hH)
    (isMaximalFourArc_projectiveNormArc hd 1 K hK)
    ((disjoint_projectiveNormArcs_iff hd H K).mpr hcert)

end

end HegerNagy

end ProjectiveEndpoint

section QuadraticExtension

set_option autoImplicit false

namespace HegerNagy

open Polynomial
noncomputable section

variable {F : Type*} [Field F]

/-- The characteristic-two polynomial used to realize the quadratic extension. -/
private def quadraticPolynomial (δ : F) : F[X] := X ^ 2 + (X + C δ)

private theorem quadraticPolynomial_natDegree (δ : F) : (quadraticPolynomial δ).natDegree = 2 := by
  rw [quadraticPolynomial, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
  simp

private theorem quadraticPolynomial_monic (δ : F) : (quadraticPolynomial δ).Monic := by
  apply Monic.add_of_left (monic_X_pow 2)
  simp

variable [CharP F 2] [Finite F]

attribute [local instance] ZMod.algebra

private theorem exists_absTrace_eq_one : ∃ δ : F, absTrace F δ = 1 :=
  LinearMap.surjective_of_ne_zero (Algebra.trace_ne_zero (ZMod 2) F) 1

private theorem quadraticPolynomial_irreducible {δ : F} (hδ : absTrace F δ = 1) :
    Irreducible (quadraticPolynomial δ) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [quadraticPolynomial_natDegree]
    decide
  · intro x hx
    have heval : x ^ 2 + x = δ := by
      have hx' : x ^ 2 + (x + δ) = 0 := by
        simpa [quadraticPolynomial, IsRoot] using hx
      rw [← add_assoc, CharTwo.add_eq_zero] at hx'
      exact hx'
    exact one_ne_zero (hδ.symm.trans ((artinSchreier_iff_trace_zero δ).mp ⟨x, heval⟩))

omit [CharP F 2] [Finite F] in
private theorem quadraticExtension_finrank (δ : F) :
    Module.finrank F (AdjoinRoot (quadraticPolynomial δ)) = 2 := by
  exact (AdjoinRoot.powerBasis' (quadraticPolynomial_monic δ)).finrank.trans
    (quadraticPolynomial_natDegree δ)

omit [CharP F 2] in
private instance quadraticExtension_finite (δ : F) :
    Finite (AdjoinRoot (quadraticPolynomial δ)) := by
  let := Module.finite_of_finrank_pos (show 0 < Module.finrank F
      (AdjoinRoot (quadraticPolynomial δ)) by rw [quadraticExtension_finrank]; decide)
  exact Module.finite_of_finite F

/-- The translation certificate suffices over F itself. A trace-one coefficient
supplies the irreducible quadratic extension used by the geometric construction. -/
theorem hasDisjointFourArcs_of_translation (H K : AddSubgroup F)
    (hH : Nat.card H = 4) (hK : Nat.card K = 4)
    (hcert : TranslationCertificate H K) : HasDisjointFourArcs F := by
  obtain ⟨δ, hδ⟩ := exists_absTrace_eq_one (F := F)
  let : Fact (Irreducible (quadraticPolynomial δ)) := ⟨quadraticPolynomial_irreducible hδ⟩
  let : CharP (AdjoinRoot (quadraticPolynomial δ)) 2 := charP_of_injective_algebraMap' F 2
  exact hasDisjointFourArcs_of_translation_in (quadraticExtension_finrank δ) H K hH hK hcert

end

end HegerNagy

end QuadraticExtension

section CorrectedProjectivity

set_option autoImplicit false

namespace HegerNagy

noncomputable section

variable {F : Type*} [Field F] [CharP F 2]

/-- The norm of x + yθ when θ has relative trace one and norm δ. -/
def coordinateNorm (δ x y : F) : F := x ^ 2 + x * y + δ * y ^ 2

/-- The inequality required for the corrected projectivity to avoid the original arc.
The case y + 1 = 0 maps to the line at infinity. -/
def ProjectivityCertificate (δ : F) (H : AddSubgroup F) : Prop :=
  ∀ x y : F, coordinateNorm δ x y ∈ H → y + 1 ≠ 0 →
    ∀ h ∈ H, coordinateNorm δ (x + 1) y ≠ h * (y + 1) ^ 2

/-- The corrected projectivity [x:y:z] ↦ [x+z:y:y+z], before passing to points. -/
private def correctedProjectivity : ((F × F) × F) ≃ₗ[F] ((F × F) × F) where
  toFun v := ((v.1.1 + v.2, v.1.2), v.1.2 + v.2)
  invFun v := ((v.1.1 + (v.1.2 + v.2), v.1.2), v.1.2 + v.2)
  left_inv := by
    rintro ⟨⟨x, y⟩, z⟩
    change ((_, y), _) = ((x, y), z)
    apply Prod.ext
    · apply Prod.ext
      · linear_combination CharTwo.add_self_eq_zero y + CharTwo.add_self_eq_zero z
      · rfl
    · linear_combination CharTwo.add_self_eq_zero y
  right_inv := by
    rintro ⟨⟨x, y⟩, z⟩
    change ((_, y), _) = ((x, y), z)
    apply Prod.ext
    · apply Prod.ext
      · linear_combination CharTwo.add_self_eq_zero y + CharTwo.add_self_eq_zero z
      · rfl
    · linear_combination CharTwo.add_self_eq_zero y
  map_add' := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩
    simp [add_add_add_comm]
  map_smul' := by
    rintro a ⟨⟨x, y⟩, z⟩
    simp [mul_add]

variable {E : Type*} [Field E] [Algebra F E] [Finite F] [Finite E] [CharP E 2]

/-- Coefficient evaluation in the ordered basis (1, θ). -/
private def evalCoordinates (θ : E) : F × F →ₗ[F] E where
  toFun v := algebraMap F E v.1 + v.2 • θ
  map_add' u v := by simp [add_smul, add_add_add_comm]
  map_smul' a v := by simp [Algebra.smul_def, mul_add, mul_assoc]

omit [CharP E 2] in
private theorem evalCoordinates_bijective (hd : Module.finrank F E = 2)
    (θ : E) (hθ : Algebra.trace F E θ = 1) :
    Function.Bijective (evalCoordinates (F := F) θ) := by
  have hinj : Function.Injective (evalCoordinates (F := F) θ) := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    change algebraMap F E x + y • θ = algebraMap F E u + v • θ at h
    have htr := congrArg (Algebra.trace F E) h
    rw [map_add, map_add, (trace_zero_iff_scalar hd _).mpr ⟨x, rfl⟩,
      (trace_zero_iff_scalar hd _).mpr ⟨u, rfl⟩, map_smul, map_smul, hθ] at htr
    simp only [zero_add, smul_eq_mul, mul_one] at htr
    subst v
    exact Prod.ext ((algebraMap F E).injective (add_right_cancel h)) rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, Module.finrank_self, hd] :
      Module.finrank F (F × F) = Module.finrank F E)).mp hinj⟩

omit [CharP F 2] [CharP E 2] in
private theorem norm_evalCoordinates (hd : Module.finrank F E = 2) {δ : F} {θ : E}
    (htr : Algebra.trace F E θ = 1) (hn : Algebra.norm F θ = δ) (x y : F) :
    Algebra.norm F (evalCoordinates θ (x, y)) = coordinateNorm δ x y := by
  change Algebra.norm F (algebraMap F E x + y • θ) = _
  rw [add_comm, norm_add_scalar hd, map_smul, htr, Algebra.smul_def y θ,
    map_mul, Algebra.norm_algebraMap, hd, hn]
  simp only [smul_eq_mul, mul_one, coordinateNorm]
  ring

omit [CharP F 2] [Finite F] [CharP E 2] in
private theorem mem_projectiveNormArc_zero_iff (hd : Module.finrank F E = 2)
    (H : AddSubgroup F) (x : E) (z : F) (hp : (x, z) ≠ 0) :
    Projectivization.mk F (x, z) hp ∈ projectiveNormArc 0 H ↔
      ∃ h ∈ H, Algebra.norm F x = h * z ^ 2 := by
  constructor
  · rintro ⟨u, hu, heq⟩
    have hconic : Projectivization.mk F (x, z) hp ∈ normConic E (Algebra.norm F u) :=
      ⟨u, rfl, by simpa only [zero_add] using heq⟩
    exact ⟨Algebra.norm F u, hu, (mem_normConic_iff hd _ x z hp).mp hconic⟩
  · rintro ⟨h, hh, heq⟩
    obtain ⟨u, hu, hu'⟩ := (mem_normConic_iff hd h x z hp).mpr heq
    exact ⟨u, show Algebra.norm F u ∈ H from hu ▸ hh, by simpa only [zero_add] using hu'⟩

omit [CharP F 2] [Finite F] [Finite E] [CharP E 2] in
private theorem z_ne_zero_of_mem_projectiveNormArc (H : AddSubgroup F) (x : E) (z : F)
    (hp : (x, z) ≠ 0) (h : Projectivization.mk F (x, z) hp ∈ projectiveNormArc 0 H) :
    z ≠ 0 := by
  rintro rfl
  obtain ⟨u, _, hu⟩ := h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).1 hu.symm
  have hz := congrArg Prod.snd ha
  change a * (1 : F) = 0 at hz
  rw [mul_one] at hz
  exact hp (by rw [← ha, hz, zero_smul])

/-- The corrected projectivity turns its homogeneous inequality into disjoint
maximal degree-four arcs. Order 16 uses a trace-one δ and a single subgroup H. -/
private theorem hasDisjointFourArcs_of_projectivity_in (hd : Module.finrank F E = 2)
    {δ : F} {θ : E} (htr : Algebra.trace F E θ = 1) (hn : Algebra.norm F θ = δ)
    (H : AddSubgroup F) (hH : Nat.card H = 4) (hcert : ProjectivityCertificate δ H) :
    HasDisjointFourArcs F := by
  let b := LinearEquiv.ofBijective (evalCoordinates θ) (evalCoordinates_bijective hd θ htr)
  let c := b.prodCongr (LinearEquiv.refl F F)
  let e := (c.symm.trans correctedProjectivity).trans c
  let A := projectiveNormArc (0 : E) H
  have hA : IsMaximalFourArc A := isMaximalFourArc_projectiveNormArc hd 0 H hH
  apply hasDisjointFourArcs_of_quadratic hd hA (hA.image e)
  rw [Set.disjoint_left]
  rintro p hp ⟨q, ⟨u, hu, rfl⟩, hqp⟩
  simp only [zero_add] at hqp
  obtain ⟨⟨x, y⟩, rfl⟩ := b.surjective u
  have he : e (b (x, y), 1) = (evalCoordinates θ (x + 1, y), y + 1) := by
    change c (correctedProjectivity (c.symm (c ((x, y), 1)))) = _
    rw [c.symm_apply_apply]
    rfl
  change projectiveEquiv e (Projectivization.mk F (b (x, y), 1) _) = p at hqp
  rw [projectiveEquiv_mk] at hqp
  have mk_congr {v w : E × F} (h : v = w) (hv : v ≠ 0) :
      Projectivization.mk F v hv = Projectivization.mk F w (h ▸ hv) := by
    subst w
    rfl
  rw [mk_congr he] at hqp
  subst p
  have hz := z_ne_zero_of_mem_projectiveNormArc H _ _ _ hp
  obtain ⟨h, hh, hEq⟩ := (mem_projectiveNormArc_zero_iff hd H _ _ _).mp hp
  change Algebra.norm F (evalCoordinates θ (x, y)) ∈ H at hu
  rw [norm_evalCoordinates hd htr hn] at hu hEq
  exact hcert x y hu hz h hh hEq

/-- The corrected projectivity requires only the base-field coefficient and certificate. -/
theorem hasDisjointFourArcs_of_projectivity {δ : F} (hδ : absTrace F δ = 1)
    (H : AddSubgroup F) (hH : Nat.card H = 4) (hcert : ProjectivityCertificate δ H) :
    HasDisjointFourArcs F := by
  let E := AdjoinRoot (quadraticPolynomial δ)
  let : Fact (Irreducible (quadraticPolynomial δ)) := ⟨quadraticPolynomial_irreducible hδ⟩
  let : CharP E 2 := charP_of_injective_algebraMap' F 2
  have hd : Module.finrank F E = 2 := quadraticExtension_finrank δ
  obtain ⟨θ, htr, hn⟩ := (exists_trace_norm_iff hd 1 δ).mpr
    (Or.inr (by simp [hδ]))
  exact hasDisjointFourArcs_of_projectivity_in hd htr hn H hH hcert

end

end HegerNagy

end CorrectedProjectivity
