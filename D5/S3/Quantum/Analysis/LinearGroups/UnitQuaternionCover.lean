/- GID: D5/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/LinearGroups/UnitQuaternionCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.QuaternionExponential]
   utility: none
   digest: Connected linear groups with Lie algebra su(2) are quotients of the unit quaternions. -/
import D5.S3.Algebra.PlaneClosedLie.CompactForm
import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
import D5.S3.Quantum.AURICOmega.UnitQuaternionPolar
import D5.S3.Quantum.Analysis.LinearGroups.ExponentialChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connected groups with Lie algebra `su(2)`

`exists_cover_of_generatorSubalgebra_su2`: a connected locally compact group with a faithful
continuous representation in a finite-dimensional real algebra, whose Lie algebra is `su(2)`, is the
image of the unit quaternions under a continuous homomorphism with kernel inside `{1, -1}`. The
image of `p` acts on the Lie algebra as `w ↦ p w p*` acts on the pure quaternions. In particular the
group is compact, which is not assumed.

The Lie algebra is spanned by the images `β w` of the pure quaternions `w`, with
`β (v w - w v) = 2 [β v, β w]`. The map `exp v ↦ exp (2 β v)` is a well-defined continuous
homomorphism from the unit quaternions onto the group, and its kernel lies in `{1, -1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover

open Filter Topology
open scoped Quaternion InnerProductSpace Matrix
open D5.S3.Algebra.PlaneClosedLie.CompactForm
open D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
open D5.S3.Quantum.Analysis.LinearGroups.ExponentialChart

section Cover

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {G : Type*} [TopologicalSpace G] [Group G]

/-- `β` identifies the pure quaternions with the Lie algebra of `ρ`, the bracket being half of the
commutator of quaternions. -/
private structure QuatFrame (ρ : G →* Aˣ) (β : ℍ[ℝ] →ₗ[ℝ] A) : Prop where
  mem : ∀ w, IsOneParameterGenerator ρ (β w)
  surj : ∀ X, IsOneParameterGenerator ρ X → ∃ w : ℍ[ℝ], w.re = 0 ∧ β w = X
  comm : ∀ v w, β (v * w - w * v) = (2 : ℝ) • (β v * β w - β w * β v)
  ker : ∀ w, β w = 0 → w.im = 0

private theorem quat_finite : FiniteDimensional ℝ ℍ[ℝ] := inferInstance

/-- Conjugation by `exp (2 β v)` acts on the image of `β` as conjugation by `exp v`. -/
private theorem exp_mul_frame {β : ℍ[ℝ] →ₗ[ℝ] A}
    (hβ : ∀ v w, β (v * w - w * v) = (2 : ℝ) • (β v * β w - β w * β v)) (v w : ℍ[ℝ]) :
    NormedSpace.exp ((2 : ℝ) • β v) * β w =
      β (NormedSpace.exp v * w * NormedSpace.exp (-v)) * NormedSpace.exp ((2 : ℝ) • β v) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨X, hX⟩ : ∃ X : A, X = (2 : ℝ) • β v := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℍ[ℝ],
      q = fun t => NormedSpace.exp (t • v) * w * NormedSpace.exp (t • -v) := ⟨_, rfl⟩
  have hqd : ∀ t, HasDerivAt q (v * q t - q t * v) t := by
    intro t
    have h1 := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) v t).mul_const w).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-v) t)
    rw [hq]
    refine HasDerivAt.congr_deriv h1 ?_
    beta_reduce
    noncomm_ring
  have hβd : ∀ t, HasDerivAt (fun t => β (q t)) (X * β (q t) - β (q t) * X) t := by
    intro t
    have h1 := (LinearMap.toContinuousLinearMap β).hasFDerivAt.comp_hasDerivAt t (hqd t)
    have h2 : β (v * q t - q t * v) = X * β (q t) - β (q t) * X := by
      rw [hβ, hX, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [← h2]
    exact h1
  have hD : ∀ t, HasDerivAt
      (fun t : ℝ => NormedSpace.exp (t • -X) * β (q t) * NormedSpace.exp (t • X)) 0 t := by
    intro t
    have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t).fun_mul (hβd t)).fun_mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t)
    refine HasDerivAt.congr_deriv h1 ?_
    noncomm_ring
  have h1 := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).deriv) 1 0
  have hq0 : q 0 = w := by rw [hq]; simp
  have hq1 : q 1 = NormedSpace.exp v * w * NormedSpace.exp (-v) := by rw [hq]; simp
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, hq0, hq1] at h1
  have h2 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [← hX, ← h1, ← mul_assoc, ← mul_assoc, h2, one_mul]

omit [FiniteDimensional ℝ A] in
private theorem mul_comm_of_exp_comm [CompleteSpace A] {X Y : A}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) * Y = Y * NormedSpace.exp (t • X)) : X * Y = Y * X := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).mul_const Y
  have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0).const_mul Y
  have h3 : (fun t : ℝ => NormedSpace.exp (t • X) * Y) =
      fun t : ℝ => Y * NormedSpace.exp (t • X) := funext h
  rw [h3] at h1
  simpa using h1.unique h2

/-- `g` acts on the frame as conjugation by the unit quaternion `p`. -/
private def Acts (ρ : G →* Aˣ) (β : ℍ[ℝ] →ₗ[ℝ] A) (p : unitary ℍ[ℝ]) (g : G) : Prop :=
  ∀ w : ℍ[ℝ], ((ρ g : Aˣ) : A) * β w = β ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])) * ((ρ g : Aˣ) : A)

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace G] in
private theorem Acts.mul [NormedAlgebra ℝ A] {ρ : G →* Aˣ} {β : ℍ[ℝ] →ₗ[ℝ] A}
    {p q : unitary ℍ[ℝ]} {g h : G} (hp : Acts ρ β p g) (hq : Acts ρ β q h) :
    Acts ρ β (p * q) (g * h) := by
  intro w
  rw [map_mul, Units.val_mul, mul_assoc, hq w, ← mul_assoc, hp, mul_assoc]
  congr 2
  rw [Submonoid.coe_mul, star_mul]
  simp only [mul_assoc]

omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace G] in
private theorem Acts.inv [NormedAlgebra ℝ A] {ρ : G →* Aˣ} {β : ℍ[ℝ] →ₗ[ℝ] A}
    {p : unitary ℍ[ℝ]} {g : G} (hp : Acts ρ β p g) : Acts ρ β p⁻¹ g⁻¹ := by
  intro w
  have h1 := hp (star (p : ℍ[ℝ]) * w * p)
  have h2 : (p : ℍ[ℝ]) * (star (p : ℍ[ℝ]) * w * p) * star (p : ℍ[ℝ]) = w := by
    have h3 : (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := Unitary.mul_star_self_of_mem p.2
    calc _ = ((p : ℍ[ℝ]) * star (p : ℍ[ℝ])) * w * ((p : ℍ[ℝ]) * star (p : ℍ[ℝ])) := by
          simp only [mul_assoc]
      _ = w := by rw [h3, one_mul, mul_one]
  rw [h2] at h1
  have h4 : ((p⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = star (p : ℍ[ℝ]) := rfl
  rw [map_inv, h4, star_star]
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc, Units.mul_inv, mul_one]

/-- The elements of `G` commuting with the image of `β`. -/
private def frameCentralizer (ρ : G →* Aˣ) (β : ℍ[ℝ] →ₗ[ℝ] A) : Subgroup G where
  carrier := {g | Acts ρ β 1 g}
  mul_mem' {g h} hg hh := by simpa using Acts.mul hg hh
  one_mem' := fun w => by simp
  inv_mem' {g} hg := by simpa using Acts.inv hg

private theorem commutes_im_zero {w : ℍ[ℝ]} (h : ∀ u : ℍ[ℝ], w * u = u * w) : w.im = 0 := by
  have h1 := h ⟨0, 1, 0, 0⟩
  have h2 := h ⟨0, 0, 1, 0⟩
  rw [Quaternion.ext_iff] at h1 h2
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2
  obtain ⟨-, -, h13, h14⟩ := h1
  obtain ⟨-, -, -, h24⟩ := h2
  ext <;> simp <;> linarith

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

private theorem discrete_frameCentralizer {ρ : G →* Aˣ} (hc : Continuous ρ)
    (hi : Function.Injective ρ) {β : ℍ[ℝ] →ₗ[ℝ] A} (hβ : QuatFrame ρ β) :
    DiscreteTopology (frameCentralizer ρ β) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hρ : Continuous fun g => ((ρ g : Aˣ) : A) := Units.continuous_val.comp hc
  have hclosed : IsClosed (frameCentralizer ρ β : Set G) := by
    change IsClosed {g | ∀ w : ℍ[ℝ], ((ρ g : Aˣ) : A) * β w = _ * ((ρ g : Aˣ) : A)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_eq (hρ.mul continuous_const)
      (continuous_const.mul hρ)
  have : LocallyCompactSpace (frameCentralizer ρ β) :=
    hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let ρ' : frameCentralizer ρ β →* Aˣ := ρ.comp (frameCentralizer ρ β).subtype
  have hc' : Continuous ρ' := hc.comp continuous_subtype_val
  have hi' : Function.Injective ρ' := hi.comp Subtype.val_injective
  have hzero : ∀ X : generatorSubalgebra ρ' hc' hi', X = 0 := by
    rintro ⟨X, γ, hγ, hX⟩
    obtain ⟨w, hw, rfl⟩ := hβ.surj X ⟨fun t => (γ t : G), continuous_subtype_val.comp hγ, hX⟩
    have h1 : ∀ u, β w * β u = β u * β w := by
      intro u
      refine mul_comm_of_exp_comm fun t => ?_
      have h2 := (γ t).2 u
      simp only [OneMemClass.coe_one, one_mul, star_one, mul_one] at h2
      rw [← hX t]
      exact h2
    have h2 : w.im = 0 := by
      refine commutes_im_zero fun u => ?_
      have h3 := hβ.ker _ (by rw [hβ.comm w u, h1 u, sub_self, smul_zero])
      have h4 : (w * u - u * w).re = 0 := by
        simp only [Quaternion.re_sub, Quaternion.re_mul]; ring
      have h5 : w * u - u * w = 0 := by
        rw [← Quaternion.re_add_im (w * u - u * w), h3, h4]; simp
      exact sub_eq_zero.mp h5
    have h3 : w = 0 := by rw [← Quaternion.re_add_im w, h2, hw]; simp
    exact Subtype.ext (show β w = 0 by rw [h3, map_zero])
  obtain ⟨ε, -, hρε, U, -, hU0, hU⟩ := exists_exp_chart ρ' hc' hi'
  have hε0 : ε 0 = 1 := hi' (Units.ext (by
    rw [hρε, ZeroMemClass.coe_zero, NormedSpace.exp_zero, map_one, Units.val_one]))
  have hr : Set.range (U.domRestrict ε) = {1} := by
    ext g
    constructor
    · rintro ⟨X, rfl⟩
      change ε X = 1
      rw [hzero X, hε0]
    · rintro rfl
      exact ⟨⟨0, hU0⟩, hε0⟩
  exact discreteTopology_of_isOpen_singleton_one (hr ▸ hU.isOpen_range)

/-- The pure quaternion with coordinates `v`. -/
private def pureQuat : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℍ[ℝ] where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

private theorem norm_pureQuat (v : EuclideanSpace ℝ (Fin 3)) : ‖pureQuat v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [pureQuat]

private theorem star_pureQuat (v : EuclideanSpace ℝ (Fin 3)) : star (pureQuat v) = -pureQuat v := by
  ext <;> simp [pureQuat]

private theorem exp_pureQuat (v : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (pureQuat v) =
      ((Real.cos ‖v‖ : ℝ) : ℍ[ℝ]) + (Real.sin ‖v‖ / ‖v‖) • pureQuat v := by
  rw [Quaternion.exp_of_re_eq_zero _ rfl, norm_pureQuat]

private theorem continuous_pureQuat : Continuous pureQuat :=
  LinearMap.continuous_of_finiteDimensional _

/-- The exponential map of the unit quaternions. -/
private noncomputable def expUnit (v : EuclideanSpace ℝ (Fin 3)) : unitary ℍ[ℝ] :=
  ⟨NormedSpace.exp (pureQuat v), by
    let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (star_pureQuat v)⟩

private theorem continuous_expUnit : Continuous expUnit := by
  let _ : NormedAlgebra ℚ ℍ[ℝ] := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
  exact Continuous.subtype_mk (NormedSpace.exp_continuous.comp continuous_pureQuat) _

private theorem star_expUnit (v : EuclideanSpace ℝ (Fin 3)) :
    star (expUnit v : ℍ[ℝ]) = NormedSpace.exp (-pureQuat v) := by
  change star (NormedSpace.exp (pureQuat v)) = _
  rw [NormedSpace.star_exp, star_pureQuat]

private theorem exists_expUnit (p : unitary ℍ[ℝ]) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ Real.pi ∧ expUnit v = p := by
  have hp : ‖(p : ℍ[ℝ])‖ = 1 := by
    have h := p.2.2
    have h1 : Quaternion.normSq (p : ℍ[ℝ]) = 1 := by
      rw [Quaternion.self_mul_star] at h
      exact congrArg QuaternionAlgebra.re h
    rw [Quaternion.normSq_eq_norm_mul_self] at h1
    nlinarith [norm_nonneg (p : ℍ[ℝ])]
  obtain ⟨n, hn0, hn1, hn⟩ :=
    D5.S3.Quantum.AURICOmega.UnitQuaternionPolar.exists_eq_cos_arccos_add_sin_smul (p : ℍ[ℝ]) hp
  set θ := Real.arccos (p : ℍ[ℝ]).re
  have hθ : 0 ≤ θ := Real.arccos_nonneg _
  have hn' : pureQuat !₂[n.imI, n.imJ, n.imK] = n := by ext <;> simp [pureQuat, hn0]
  have hv : ‖θ • (!₂[n.imI, n.imJ, n.imK] : EuclideanSpace ℝ (Fin 3))‖ = θ := by
    rw [norm_smul, ← norm_pureQuat, hn', hn1, mul_one, Real.norm_of_nonneg hθ]
  refine ⟨θ • !₂[n.imI, n.imJ, n.imK], hv.trans_le (Real.arccos_le_pi _), Subtype.ext ?_⟩
  change NormedSpace.exp (pureQuat _) = _
  rw [exp_pureQuat, hv, map_smul, hn', smul_smul, hn]
  congr 2
  by_cases h0 : θ = 0
  · rw [h0]; simp
  · field_simp

private theorem expUnit_eq {v w : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ ≤ Real.pi)
    (hw : ‖w‖ ≤ Real.pi) (h : expUnit v = expUnit w) :
    v = w ∨ (‖v‖ = Real.pi ∧ ‖w‖ = Real.pi) := by
  have h1 : NormedSpace.exp (pureQuat v) = NormedSpace.exp (pureQuat w) := congrArg Subtype.val h
  rw [exp_pureQuat, exp_pureQuat] at h1
  have hre := congrArg QuaternionAlgebra.re h1
  have h2 : ‖v‖ = ‖w‖ := by
    refine Real.injOn_cos ⟨norm_nonneg _, hv⟩ ⟨norm_nonneg _, hw⟩ ?_
    simpa [pureQuat] using hre
  rw [← h2, add_right_inj] at h1
  by_cases h3 : ‖v‖ = Real.pi
  · exact Or.inr ⟨h3, h2 ▸ h3⟩
  left
  by_cases h4 : ‖v‖ = 0
  · have e1 : v = 0 := norm_eq_zero.mp h4
    have e2 : w = 0 := norm_eq_zero.mp (h2.symm.trans h4)
    rw [e1, e2]
  have h5 : Real.sin ‖v‖ / ‖v‖ ≠ 0 :=
    div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h4))
      (lt_of_le_of_ne hv h3)).ne' h4
  have h6 : pureQuat v = pureQuat w := smul_right_injective _ h5 h1
  have h7 : pureQuat (v - w) = 0 := by rw [map_sub, h6, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← norm_pureQuat, h7, norm_zero]))

private theorem expUnit_pi {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = Real.pi) :
    expUnit v = -1 := by
  refine Subtype.ext ?_
  change NormedSpace.exp (pureQuat v) = ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ])
  rw [exp_pureQuat, hv, Real.cos_pi, Real.sin_pi, zero_div, zero_smul, add_zero, Unitary.coe_neg,
    OneMemClass.coe_one]
  simp

private theorem coe_neg_one : ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 := rfl

private theorem connected_unitQuat : ConnectedSpace (unitary ℍ[ℝ]) := by
  have := D5.S3.Quantum.AURICOmega.QuaternionComparisonModel.pathConnectedSpace_unitary
  infer_instance

/-- **The covering homomorphism.** A connected locally compact group whose Lie algebra is framed by
the pure quaternions is a quotient of the group of unit quaternions by a subgroup of `{1, -1}`. -/
private theorem exists_cover [PreconnectedSpace G] {ρ : G →* Aˣ} (hc : Continuous ρ)
    (hi : Function.Injective ρ) {β : ℍ[ℝ] →ₗ[ℝ] A} (hβ : QuatFrame ρ β) :
    ∃ F : unitary ℍ[ℝ] →* G, Continuous F ∧ Function.Surjective F ∧
      (∀ p, F p = 1 → p = 1 ∨ p = -1) ∧ ∀ p, Acts ρ β p (F p) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  have : T2Space G := T2Space.of_injective_continuous (f := fun g => ((ρ g : Aˣ) : A))
    (fun _ _ h => hi (Units.ext h)) (Units.continuous_val.comp hc)
  have := discrete_frameCentralizer hc hi hβ
  have := connected_unitQuat
  obtain ⟨ε, hεc, hρε, U, -, hU0, hU⟩ := exists_exp_chart ρ hc hi
  -- the lift of the exponential map
  obtain ⟨η, hηdef⟩ : ∃ η : EuclideanSpace ℝ (Fin 3) → G,
      η = fun v => ε ⟨(2 : ℝ) • β (pureQuat v), (hβ.mem _).smul 2⟩ := ⟨_, rfl⟩
  have hη : ∀ v, ((ρ (η v) : Aˣ) : A) = NormedSpace.exp ((2 : ℝ) • β (pureQuat v)) := fun v => by
    rw [hηdef, hρε]
  have hηc : Continuous η := by
    rw [hηdef]
    exact hεc.comp (Continuous.subtype_mk (((LinearMap.continuous_of_finiteDimensional β).comp
      continuous_pureQuat).const_smul (2 : ℝ)) _)
  have hη0 : η 0 = 1 := hi (Units.ext (by
    rw [hη, map_zero, map_zero, smul_zero, NormedSpace.exp_zero, map_one, Units.val_one]))
  have hact : ∀ v, Acts ρ β (expUnit v) (η v) := fun v w => by
    rw [hη, star_expUnit]
    exact exp_mul_frame hβ.comm (pureQuat v) w
  -- constancy on the sphere of radius `π`
  have hsphere : ∀ v w : EuclideanSpace ℝ (Fin 3), ‖v‖ = Real.pi → ‖w‖ = Real.pi → η v = η w := by
    have hS : IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) Real.pi) :=
      isPreconnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by norm_num : 1 < 3)) 0 Real.pi
    have hpre : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) Real.pi) :=
      isPreconnected_iff_preconnectedSpace.mp hS
    have hmem : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) Real.pi,
        η v ∈ frameCentralizer ρ β := by
      intro v w
      have h1 := hact v w
      rw [expUnit_pi (mem_sphere_zero_iff_norm.mp v.2), coe_neg_one] at h1
      simpa using h1
    intro v w hv hw
    have h1 := hpre.constant (f := fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) Real.pi =>
      (⟨η v, hmem v⟩ : frameCentralizer ρ β))
      (Continuous.subtype_mk (hηc.comp continuous_subtype_val) _)
      (x := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩) (y := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩)
    exact congrArg Subtype.val h1
  -- the induced map on the unit quaternions
  choose l hl hle using exists_expUnit
  have hF : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ Real.pi → η (l (expUnit v)) = η v := by
    intro v hv
    rcases expUnit_eq (hl _) hv (hle (expUnit v)) with h | ⟨h1, h2⟩
    · rw [h]
    · exact hsphere _ _ h1 h2
  have hFc : Continuous fun p => η (l p) := by
    let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) Real.pi
    have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 Real.pi)
    have hK : Continuous fun v : K => expUnit v := continuous_expUnit.comp continuous_subtype_val
    have hquot : Topology.IsQuotientMap fun v : K => expUnit v :=
      hK.isClosedMap.isQuotientMap hK fun p =>
        ⟨⟨l p, mem_closedBall_zero_iff.mpr (hl p)⟩, hle p⟩
    rw [hquot.continuous_iff]
    refine (hηc.comp continuous_subtype_val).congr fun v => ?_
    exact (hF v (mem_closedBall_zero_iff.mp v.2)).symm
  have hactF : ∀ p, Acts ρ β p (η (l p)) := fun p => by
    have := hact (l p)
    rwa [hle] at this
  have hF1 : η (l 1) = 1 := by
    have h1 : expUnit 0 = 1 := Subtype.ext (by
      change NormedSpace.exp (pureQuat 0) = 1
      rw [map_zero, NormedSpace.exp_zero])
    rw [← h1, hF 0 (by rw [norm_zero]; exact Real.pi_pos.le), hη0]
  have hmul : ∀ p q, η (l (p * q)) = η (l p) * η (l q) := by
    intro p q
    have hmem : ∀ r : unitary ℍ[ℝ] × unitary ℍ[ℝ],
        η (l r.1) * η (l r.2) * (η (l (r.1 * r.2)))⁻¹ ∈ frameCentralizer ρ β := by
      intro r
      have h1 := ((hactF r.1).mul (hactF r.2)).mul (hactF (r.1 * r.2)).inv
      rwa [mul_inv_cancel] at h1
    have hcont : Continuous fun r : unitary ℍ[ℝ] × unitary ℍ[ℝ] =>
        (⟨_, hmem r⟩ : frameCentralizer ρ β) := by
      refine Continuous.subtype_mk ?_ _
      exact ((hFc.comp continuous_fst).mul (hFc.comp continuous_snd)).mul
        (hFc.comp (continuous_fst.mul continuous_snd)).inv
    have h1 := congrArg Subtype.val
      ((inferInstance : PreconnectedSpace (unitary ℍ[ℝ] × unitary ℍ[ℝ])).constant hcont
        (x := (p, q)) (y := (1, 1)))
    change η (l p) * η (l q) * (η (l (p * q)))⁻¹ = η (l 1) * η (l 1) * (η (l (1 * 1)))⁻¹ at h1
    rw [mul_one, hF1, mul_one, one_mul, inv_one] at h1
    exact (mul_inv_eq_one.mp h1).symm
  let F : unitary ℍ[ℝ] →* G :=
    { toFun := fun p => η (l p)
      map_one' := hF1
      map_mul' := hmul }
  refine ⟨F, hFc, ?_, ?_, hactF⟩
  · -- the image contains a neighbourhood of `1`
    have hεF : ∀ X, ε X ∈ F.range := by
      intro X
      obtain ⟨w, hw, hwX⟩ := hβ.surj X X.2
      obtain ⟨v, hv⟩ : ∃ v, pureQuat v = w :=
        ⟨!₂[w.imI, w.imJ, w.imK], by ext <;> simp [pureQuat, hw]⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (‖v‖ / Real.pi)
      have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (norm_nonneg _) Real.pi_pos.le) hN
      set u := ((2 * N : ℝ)⁻¹) • v
      have hu : ‖u‖ ≤ Real.pi := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [div_lt_iff₀ Real.pi_pos] at hN
        rw [inv_mul_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos, mul_pos hN0 Real.pi_pos]
      refine ⟨expUnit u ^ N, ?_⟩
      rw [map_pow]
      refine hi (Units.ext ?_)
      have h1 : F (expUnit u) = η u := hF u hu
      rw [map_pow, Units.val_pow_eq_pow_val, h1, hη, ← NormedSpace.exp_nsmul, hρε, ← hwX, ← hv]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul, map_smul, smul_smul, smul_smul]
      rw [show (N : ℝ) * 2 * (2 * N : ℝ)⁻¹ = 1 by field_simp, one_smul]
    have hSo : IsOpen (ε '' U) := by
      rw [← Set.range_domRestrict]
      exact hU.isOpen_range
    have hε0 : ε 0 = 1 := hi (Units.ext (by
      rw [hρε, ZeroMemClass.coe_zero, NormedSpace.exp_zero, map_one, Units.val_one]))
    have hRo : IsOpen (F.range : Set G) :=
      F.range.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
        (hSo.mem_nhds ⟨0, hU0, hε0⟩) (by rintro _ ⟨X, -, rfl⟩; exact hεF X))
    have hR : (F.range : Set G) = Set.univ :=
      IsClopen.eq_univ ⟨F.range.isClosed_of_isOpen hRo, hRo⟩ ⟨1, F.range.one_mem⟩
    intro g
    have : g ∈ (F.range : Set G) := by rw [hR]; trivial
    exact this
  · intro p hp
    have h1 : ∀ w, (p : ℍ[ℝ]) * w * star (p : ℍ[ℝ]) = w := by
      intro w
      have h2 := hactF p w
      have h3 : η (l p) = 1 := hp
      rw [h3, map_one, Units.val_one, one_mul, mul_one] at h2
      have h4 := hβ.ker (w - (p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])) (by rw [map_sub, ← h2, sub_self])
      have h5 : (w - (p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).re = 0 := by
        have h6 : star (p : ℍ[ℝ]) * p = 1 := Unitary.star_mul_self_of_mem p.2
        have h7 : ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])).re = w.re := by
          have h8 : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
            simp only [Quaternion.re_mul]; ring
          rw [h8, ← mul_assoc, h6, one_mul]
        rw [Quaternion.re_sub, h7, sub_self]
      have h6 : w - (p : ℍ[ℝ]) * w * star (p : ℍ[ℝ]) = 0 := by
        rw [← Quaternion.re_add_im (w - (p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])), h4, h5]; simp
      exact (sub_eq_zero.mp h6).symm
    have h2 : ((p : ℍ[ℝ])).im = 0 := by
      refine commutes_im_zero fun u => ?_
      have h3 := h1 u
      have h6 : star (p : ℍ[ℝ]) * p = 1 := Unitary.star_mul_self_of_mem p.2
      calc (p : ℍ[ℝ]) * u = (p : ℍ[ℝ]) * u * (star (p : ℍ[ℝ]) * p) := by rw [h6, mul_one]
        _ = u * p := by rw [← mul_assoc, h3]
    have h3 : (p : ℍ[ℝ]) = (((p : ℍ[ℝ]).re : ℝ) : ℍ[ℝ]) := by
      conv_lhs => rw [← Quaternion.re_add_im (p : ℍ[ℝ]), h2, add_zero]
    have h4 : (p : ℍ[ℝ]).re * (p : ℍ[ℝ]).re = 1 := by
      have h5 : star (p : ℍ[ℝ]) * p = 1 := Unitary.star_mul_self_of_mem p.2
      rw [h3, Quaternion.star_coe, ← Quaternion.coe_mul] at h5
      exact congrArg QuaternionAlgebra.re h5
    rcases mul_self_eq_one_iff.mp h4 with h5 | h5
    · left; refine Subtype.ext ?_; rw [h3, h5]; simp
    · right; refine Subtype.ext ?_; rw [h3, h5, coe_neg_one]; simp

end Cover

section LieAlgebra

attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- A basis of the Lie algebra with the structure of `su(2)` gives a quaternionic frame. -/
private theorem exists_quatFrame {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [LocallyCompactSpace G] {ρ : G →* Aˣ} (hc : Continuous ρ)
    (hi : Function.Injective ρ) (b : Module.Basis (Fin 3) ℝ (generatorSubalgebra ρ hc hi))
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = b 0) (h20 : ⁅b 2, b 0⁆ = b 1) :
    ∃ β : ℍ[ℝ] →ₗ[ℝ] A, QuatFrame ρ β := by
  have k01 : (b 0 : A) * b 1 - b 1 * b 0 = b 2 := congrArg Subtype.val h01
  have k12 : (b 1 : A) * b 2 - b 2 * b 1 = b 0 := congrArg Subtype.val h12
  have k20 : (b 2 : A) * b 0 - b 0 * b 2 = b 1 := congrArg Subtype.val h20
  let β : ℍ[ℝ] →ₗ[ℝ] A :=
    { toFun := fun w => w.imI • (b 0 : A) + w.imJ • (b 1 : A) + w.imK • (b 2 : A)
      map_add' := fun v w => by
        simp only [Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
        module
      map_smul' := fun c w => by
        simp only [Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul,
          RingHom.id_apply]
        module }
  have hβ : ∀ w, β w = w.imI • (b 0 : A) + w.imJ • (b 1 : A) + w.imK • (b 2 : A) := fun w => rfl
  have hβ' : ∀ w, β w = ((w.imI • b 0 + w.imJ • b 1 + w.imK • b 2 :
      generatorSubalgebra ρ hc hi) : A) := fun w => rfl
  refine ⟨β, ⟨fun w => ?_, fun X hX => ?_, fun v w => ?_, fun w hw => ?_⟩⟩
  · rw [hβ']
    exact Subtype.prop _
  · refine ⟨⟨0, b.repr ⟨X, hX⟩ 0, b.repr ⟨X, hX⟩ 1, b.repr ⟨X, hX⟩ 2⟩, rfl, ?_⟩
    have h := b.sum_repr ⟨X, hX⟩
    rw [Fin.sum_univ_three] at h
    rw [hβ']
    exact congrArg Subtype.val h
  · rw [hβ, hβ, hβ]
    simp only [Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module)
      (-2 * (v.imI * w.imJ - v.imJ * w.imI)) • k01 + (-2 * (v.imJ * w.imK - v.imK * w.imJ)) • k12 +
        (-2 * (v.imK * w.imI - v.imI * w.imK)) • k20
  · rw [hβ'] at hw
    have h := Fintype.linearIndependent_iff.mp b.linearIndependent ![w.imI, w.imJ, w.imK]
      (by rw [Fin.sum_univ_three]; exact Subtype.ext hw)
    have h0 : w.imI = 0 := h 0
    have h1 : w.imJ = 0 := h 1
    have h2 : w.imK = 0 := h 2
    ext <;> simp [h0, h1, h2]

/-- **Connected groups with Lie algebra `su(2)`.** Let a connected locally compact group have a
faithful continuous representation `ρ` in a finite-dimensional real normed algebra. If the Lie
algebra of its one-parameter generators is `su(2)`, the group is the image of the unit quaternions
under a continuous homomorphism `F` whose kernel is contained in `{1, -1}`. A linear map `β` carries
the pure quaternions bijectively to the Lie algebra, and conjugation by `ρ (F p)` acts there as
`w ↦ p w p*`. -/
theorem exists_cover_of_generatorSubalgebra_su2 {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [FiniteDimensional ℝ A] [LocallyCompactSpace G] [PreconnectedSpace G] (ρ : G →* Aˣ)
    (hc : Continuous ρ) (hi : Function.Injective ρ)
    (h : Nonempty (generatorSubalgebra ρ hc hi ≃ₗ⁅ℝ⁆ su2)) :
    ∃ F : unitary ℍ[ℝ] →* G, Continuous F ∧ Function.Surjective F ∧
      (∀ p, F p = 1 → p = 1 ∨ p = -1) ∧
      ∃ β : ℍ[ℝ] →ₗ[ℝ] A, Set.BijOn β {w | w.re = 0} (generatorSubalgebra ρ hc hi) ∧
        ∀ (p : unitary ℍ[ℝ]) (w : ℍ[ℝ]), ((ρ (F p) : Aˣ) : A) * β w =
          β ((p : ℍ[ℝ]) * w * star (p : ℍ[ℝ])) * ((ρ (F p) : Aˣ) : A) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨-, -, b, h01, h12, h20⟩ := threeDimensionalSimple_real.1.mp h
  rw [one_smul] at h12 h20
  obtain ⟨β, hβ⟩ := exists_quatFrame hc hi b h01 h12 h20
  obtain ⟨F, hF, hFs, hFk, hact⟩ := exists_cover hc hi hβ
  refine ⟨F, hF, hFs, hFk, β, ⟨fun w _ => hβ.mem w, fun v hv w hw hvw => ?_, fun X hX => ?_⟩, hact⟩
  · have hv : v.re = 0 := hv
    have hw : w.re = 0 := hw
    have h1 := hβ.ker (v - w) (by rw [map_sub, hvw, sub_self])
    refine sub_eq_zero.mp ?_
    rw [← Quaternion.re_add_im (v - w), h1, Quaternion.re_sub, hv, hw]
    simp
  · obtain ⟨w, hw, hwX⟩ := hβ.surj X hX
    exact ⟨w, hw, hwX⟩

end LieAlgebra

end D5.S3.Quantum.Analysis.LinearGroups.UnitQuaternionCover
