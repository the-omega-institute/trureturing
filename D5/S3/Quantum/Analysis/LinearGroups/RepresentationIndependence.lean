/- GID: D5/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/LinearGroups/RepresentationIndependence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A continuous homomorphism of locally compact groups induces one of the Lie algebras. -/
import D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homomorphisms of groups and of their Lie algebras

For a continuous injective homomorphism `ρ` of a locally compact group `G` into the units of a real
Banach algebra, `generatorSubalgebra ρ` consists of all `X` whose one-parameter group `exp (t X)`
lifts through `ρ` to a continuous curve in `G`.

* `existsUnique_generatorSubalgebra_hom`: a continuous homomorphism `φ : G → H` of two such groups
  induces exactly one homomorphism of the Lie algebras that is compatible with the exponentials.
* `existsUnique_generatorSubalgebra_equiv`: for `φ = id` it is an isomorphism, so the Lie algebra of
  a group and the exponential map into the group do not depend on the representation.

The proof uses that every continuous one-parameter group in a Banach algebra has the form
`t ↦ exp (t X)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence

open Filter Topology
open D5.S3.Quantum.Analysis.LinearGroups.OneParameterGenerators

section OneParameter

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem eq_of_forall_exp_eq [CompleteSpace A] {X Y : A}
    (h : ∀ t : ℝ, NormedSpace.exp (t • X) = NormedSpace.exp (t • Y)) : X = Y := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  have h3 : (fun t : ℝ => NormedSpace.exp (t • X)) = fun t : ℝ => NormedSpace.exp (t • Y) :=
    funext h
  rw [h3] at h1
  simpa using h1.unique h2

/-- **Continuous one-parameter groups in a Banach algebra** are the curves `t ↦ exp (t X)`. -/
private theorem exists_eq_exp_smul [CompleteSpace A] {γ : ℝ → A} (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) :
    ∃ X : A, ∀ t : ℝ, γ t = NormedSpace.exp (t • X) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ → A, Φ = fun t => ∫ s in (0 : ℝ)..t, γ s := ⟨_, rfl⟩
  have hΦ : ∀ t, HasDerivAt Φ (γ t) t := fun t => by
    rw [hΦdef]; exact (hγ.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨a, M, hM⟩ : ∃ (a : ℝ) (M : Aˣ), (M : A) = Φ a := by
    have h1 := (hΦ 0).tendsto_slope_zero
    have hΦ0 : Φ 0 = 0 := by rw [hΦdef]; exact intervalIntegral.integral_same
    simp only [zero_add, hΦ0, sub_zero, h0] at h1
    have h2 : {x : A | IsUnit x} ∈ 𝓝 (1 : A) := by simpa using Units.nhds (1 : Aˣ)
    have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnit (t⁻¹ • Φ t) := h1 h2
    obtain ⟨a, h, ha⟩ := (h3.and self_mem_nhdsWithin).exists
    have ha' : a ≠ 0 := ha
    have h4 := ((IsUnit.mk0 a ha').map (algebraMap ℝ A)).mul h
    rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ ha', one_smul] at h4
    obtain ⟨M, hM⟩ := h4
    exact ⟨a, M, hM⟩
  have hint : ∀ a b : ℝ, IntervalIntegrable γ MeasureTheory.volume a b := fun a b =>
    hγ.intervalIntegrable a b
  have hshift : ∀ t, γ t * Φ a = Φ (t + a) - Φ t := by
    intro t
    have e1 := (ContinuousLinearMap.mul ℝ A (γ t)).intervalIntegral_comp_comm (hint 0 a)
    simp only [ContinuousLinearMap.mul_apply', ← hadd] at e1
    rw [hΦdef]
    change γ t * (∫ s in (0 : ℝ)..a, γ s) = (∫ s in (0 : ℝ)..(t + a), γ s) - ∫ s in (0 : ℝ)..t, γ s
    rw [← e1, intervalIntegral.integral_comp_add_left (fun s => γ s) t, add_zero,
      intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
  obtain ⟨X, hX⟩ : ∃ X, HasDerivAt γ X 0 := by
    have e : ∀ t, γ t = (Φ (t + a) - Φ t) * ((M⁻¹ : Aˣ) : A) := fun t => by
      rw [← hshift, ← hM, mul_assoc, Units.mul_inv, mul_one]
    have h1 : HasDerivAt (fun t => Φ (t + a)) (γ (0 + a)) 0 := (hΦ (0 + a)).comp_add_const 0 a
    exact ⟨_, ((h1.sub (hΦ 0)).mul_const ((M⁻¹ : Aˣ) : A)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall e)⟩
  have hd : ∀ t, HasDerivAt γ (γ t * X) t := by
    intro t
    have h2 : HasDerivAt (fun s => γ (s - t)) X t :=
      HasDerivAt.comp_sub_const t t (by simpa using hX)
    refine (h2.const_mul (γ t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change γ s = γ t * γ (s - t)
    rw [← hadd, add_sub_cancel]
  have hc : ∀ t : ℝ, γ t * NormedSpace.exp (t • -X) = 1 := by
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => γ t * NormedSpace.exp (t • -X)) 0 t := by
      intro t
      have h2 := (hd t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t)
      refine HasDerivAt.congr_deriv h2 ?_
      noncomm_ring
    intro t
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
      (fun t => (h1 t).deriv) t 0
    simpa [h0] using h2
  refine ⟨X, fun t => ?_⟩
  have hinv : NormedSpace.exp (t • -X) * NormedSpace.exp (t • X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
    rw [smul_neg]
    exact (Commute.refl _).neg_left
  calc γ t = γ t * (NormedSpace.exp (t • -X) * NormedSpace.exp (t • X)) := by rw [hinv, mul_one]
    _ = NormedSpace.exp (t • X) := by rw [← mul_assoc, hc, one_mul]

end OneParameter

section Independence

attribute [local instance] LieRing.ofAssociativeRing

variable {G : Type*} [TopologicalSpace G] [Group G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {C : Type*} [NormedRing C] [NormedAlgebra ℝ C] [CompleteSpace C]

omit [TopologicalSpace G] in
private theorem lift_add {ρ : G →* Aˣ} (hi : Function.Injective ρ) {X : A} {γ : ℝ → G}
    (hγ : ∀ t : ℝ, ((ρ (γ t) : Aˣ) : A) = NormedSpace.exp (t • X)) (s t : ℝ) :
    γ (s + t) = γ s * γ t := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  refine hi (Units.ext ?_)
  rw [map_mul, Units.val_mul, hγ, hγ, hγ, add_smul, NormedSpace.exp_add_of_commute]
  exact ((Commute.refl X).smul_left s).smul_right t

omit [TopologicalSpace G] [CompleteSpace A] in
private theorem lift_zero {ρ : G →* Aˣ} (hi : Function.Injective ρ) {X : A} {γ : ℝ → G}
    (hγ : ∀ t : ℝ, ((ρ (γ t) : Aˣ) : A) = NormedSpace.exp (t • X)) : γ 0 = 1 :=
  hi (Units.ext (by rw [hγ, zero_smul, NormedSpace.exp_zero, map_one, Units.val_one]))

variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  {H : Type*} [TopologicalSpace H] [Group H] [IsTopologicalGroup H] [LocallyCompactSpace H]

/-- A continuous algebra homomorphism `π` carrying the faithful representation `τ` to the faithful
representation `ρ` identifies their Lie algebras, and corresponding elements are generators of the
same elements of the group. -/
private theorem lieEquiv_of_algHom {τ : G →* Cˣ} (hτ : Continuous τ) (hτi : Function.Injective τ)
    {ρ : G →* Aˣ} (hρ : Continuous ρ) (hρi : Function.Injective ρ) (π : C →ₐ[ℝ] A)
    (hπ : Continuous π) (h : ∀ g, π (τ g : Cˣ) = (ρ g : Aˣ)) :
    ∃ e : generatorSubalgebra τ hτ hτi ≃ₗ⁅ℝ⁆ generatorSubalgebra ρ hρ hρi,
      ∀ (X : generatorSubalgebra τ hτ hτi) (g : G),
        ((τ g : Cˣ) : C) = NormedSpace.exp (X : C) ↔
          ((ρ g : Aˣ) : A) = NormedSpace.exp (e X : A) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let _ : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℝ C
  have hexp : ∀ (t : ℝ) (X : C), π (NormedSpace.exp (t • X)) = NormedSpace.exp (t • π X) := by
    intro t X
    rw [NormedSpace.map_exp π hπ, map_smul]
  have hmem : ∀ X : C, IsOneParameterGenerator τ X → IsOneParameterGenerator ρ (π X) := by
    rintro X ⟨γ, hγ, hX⟩
    exact ⟨γ, hγ, fun t => by rw [← h, hX, hexp]⟩
  let f : generatorSubalgebra τ hτ hτi →ₗ⁅ℝ⁆ generatorSubalgebra ρ hρ hρi :=
    { toFun := fun X => ⟨π X, hmem X X.2⟩
      map_add' := fun X Y => Subtype.ext (map_add π (X : C) Y)
      map_smul' := fun c X => Subtype.ext (map_smul π c (X : C))
      map_lie' := fun {X Y} => Subtype.ext (by
        change π (⁅(X : C), (Y : C)⁆) = ⁅π (X : C), π (Y : C)⁆
        rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]) }
  have hf : Function.Bijective f := by
    constructor
    · rw [← LieHom.coe_toLinearMap, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro X hX
      have hX' : π (X : C) = 0 := congrArg Subtype.val hX
      obtain ⟨γ, -, hγ⟩ := (X.2 : IsOneParameterGenerator τ (X : C))
      refine Subtype.ext (eq_of_forall_exp_eq fun t => ?_)
      have h1 : γ t = 1 := hρi (Units.ext (by
        rw [← h, hγ, hexp, hX', smul_zero, NormedSpace.exp_zero, map_one, Units.val_one]))
      rw [← hγ, h1, map_one, Units.val_one, ZeroMemClass.coe_zero, smul_zero, NormedSpace.exp_zero]
    · rintro ⟨Y, γ, hγ, hY⟩
      obtain ⟨X, hX⟩ := exists_eq_exp_smul (γ := fun t => ((τ (γ t) : Cˣ) : C))
        (Units.continuous_val.comp (hτ.comp hγ))
        (by rw [lift_zero hρi hY, map_one, Units.val_one])
        (fun s t => by rw [lift_add hρi hY, map_mul, Units.val_mul])
      refine ⟨⟨X, γ, hγ, hX⟩, Subtype.ext (eq_of_forall_exp_eq fun t => ?_)⟩
      change NormedSpace.exp (t • π X) = _
      rw [← hexp, ← hX, h, hY]
  refine ⟨LieEquiv.ofBijective f hf, fun X g => ?_⟩
  change _ ↔ ((ρ g : Aˣ) : A) = NormedSpace.exp (π (X : C))
  refine ⟨fun hX => by rw [← h, hX, NormedSpace.map_exp π hπ], fun hX => ?_⟩
  obtain ⟨δ, -, hδ⟩ := (X.2 : IsOneParameterGenerator τ (X : C))
  have h1 : g = δ 1 := hρi (Units.ext (by rw [hX, ← h, hδ, hexp, one_smul]))
  rw [h1, hδ, one_smul]

/-- The compatibility with the exponentials determines a linear map. -/
private theorem unique_linear (ρ : G →* Aˣ) (hρ : Continuous ρ)
    (hρi : Function.Injective ρ) (σ : G →* Cˣ) (hσ : Continuous σ) (hσi : Function.Injective σ)
    (e e' : generatorSubalgebra ρ hρ hρi →ₗ[ℝ] generatorSubalgebra σ hσ hσi)
    (h : ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G), ((ρ g : Aˣ) : A) = NormedSpace.exp (X : A) →
          ((σ g : Cˣ) : C) = NormedSpace.exp (e X : C))
    (h' : ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G), ((ρ g : Aˣ) : A) = NormedSpace.exp (X : A) →
          ((σ g : Cˣ) : C) = NormedSpace.exp (e' X : C)) : e = e' := by
  refine LinearMap.ext fun X => Subtype.ext (eq_of_forall_exp_eq fun t => ?_)
  obtain ⟨γ, -, hγ⟩ := (X.2 : IsOneParameterGenerator ρ (X : A))
  have h1 := h (t • X) (γ t) (hγ t)
  have h2 := h' (t • X) (γ t) (hγ t)
  rw [map_smul] at h1 h2
  exact h1.symm.trans h2

/-- **The Lie algebra is functorial.** Let `ρ` and `σ` be continuous injective homomorphisms of the
locally compact groups `G` and `H` into the units of real Banach algebras. A continuous homomorphism
`φ : G → H` induces exactly one homomorphism `f` between their Lie algebras of one-parameter
generators such that `ρ g = exp X` implies `σ (φ g) = exp (f X)`, for all `X` and all `g` in `G`. -/
theorem existsUnique_generatorSubalgebra_hom (φ : G →* H) (hφ : Continuous φ) (ρ : G →* Aˣ)
    (hρ : Continuous ρ) (hρi : Function.Injective ρ) (σ : H →* Cˣ) (hσ : Continuous σ)
    (hσi : Function.Injective σ) :
    ∃! f : generatorSubalgebra ρ hρ hρi →ₗ⁅ℝ⁆ generatorSubalgebra σ hσ hσi,
      ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G),
        ((ρ g : Aˣ) : A) = NormedSpace.exp (X : A) →
          ((σ (φ g) : Cˣ) : C) = NormedSpace.exp (f X : C) := by
  let _ : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℝ C
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let τ : G →* (A × C)ˣ := MulEquiv.prodUnits.symm.toMonoidHom.comp (ρ.prod (σ.comp φ))
  have hτ : Continuous τ := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (Units.continuous_val.comp hρ).prodMk (Units.continuous_val.comp (hσ.comp hφ))
    · exact (Units.continuous_coe_inv.comp hρ).prodMk (Units.continuous_coe_inv.comp (hσ.comp hφ))
  have hτi : Function.Injective τ := fun g g' hg =>
    hρi (Units.ext (congrArg Prod.fst (congrArg Units.val hg)))
  obtain ⟨e₁, h₁⟩ :=
    lieEquiv_of_algHom hτ hτi hρ hρi (AlgHom.fst ℝ A C) continuous_fst fun g => rfl
  let _ : NormedAlgebra ℚ (A × C) := NormedAlgebra.restrictScalars ℚ ℝ (A × C)
  have hexp : ∀ X : A × C, (NormedSpace.exp X).2 = NormedSpace.exp X.2 := fun X =>
    NormedSpace.map_exp (AlgHom.snd ℝ A C) continuous_snd X
  let s : generatorSubalgebra τ hτ hτi →ₗ⁅ℝ⁆ generatorSubalgebra σ hσ hσi :=
    { toFun := fun X => ⟨(X : A × C).2, by
        obtain ⟨γ, hγ, hX⟩ := (X.2 : IsOneParameterGenerator τ (X : A × C))
        exact ⟨fun t => φ (γ t), hφ.comp hγ, fun t => by
          have h := congrArg Prod.snd (hX t)
          rw [hexp] at h
          exact h⟩⟩
      map_add' := fun X Y => rfl
      map_smul' := fun c X => rfl
      map_lie' := fun {X Y} => rfl }
  have key : ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G),
      ((ρ g : Aˣ) : A) = NormedSpace.exp (X : A) →
        ((σ (φ g) : Cˣ) : C) = NormedSpace.exp ((s.comp e₁.symm.toLieHom) X : C) := by
    intro X g hg
    have h := h₁ (e₁.symm X) g
    rw [LieEquiv.apply_symm_apply] at h
    have h2 := congrArg Prod.snd (h.mpr hg)
    rw [hexp] at h2
    exact h2
  refine ⟨s.comp e₁.symm.toLieHom, key, fun e he => ?_⟩
  refine LieHom.ext fun X => Subtype.ext (eq_of_forall_exp_eq fun t => ?_)
  obtain ⟨γ, -, hγ⟩ := (X.2 : IsOneParameterGenerator ρ (X : A))
  have h1 := he (t • X) (γ t) (hγ t)
  have h2 := key (t • X) (γ t) (hγ t)
  rw [map_smul] at h1 h2
  exact h1.symm.trans h2

/-- **The Lie algebra does not depend on the representation.** Let `ρ` and `σ` be continuous
injective homomorphisms of a locally compact group into the units of real Banach algebras. There is
exactly one isomorphism `e` between their Lie algebras of one-parameter generators such that
`ρ g = exp X` iff `σ g = exp (e X)`, for all `X` and all `g` in the group. So the exponential map
into the group does not depend on the representation. -/
theorem existsUnique_generatorSubalgebra_equiv (ρ : G →* Aˣ) (hρ : Continuous ρ)
    (hρi : Function.Injective ρ) (σ : G →* Cˣ) (hσ : Continuous σ) (hσi : Function.Injective σ) :
    ∃! e : generatorSubalgebra ρ hρ hρi ≃ₗ⁅ℝ⁆ generatorSubalgebra σ hσ hσi,
      ∀ (X : generatorSubalgebra ρ hρ hρi) (g : G),
        ((ρ g : Aˣ) : A) = NormedSpace.exp (X : A) ↔
          ((σ g : Cˣ) : C) = NormedSpace.exp (e X : C) := by
  obtain ⟨f, hf, -⟩ := existsUnique_generatorSubalgebra_hom (MonoidHom.id G) continuous_id
    ρ hρ hρi σ hσ hσi
  obtain ⟨f', hf', -⟩ := existsUnique_generatorSubalgebra_hom (MonoidHom.id G) continuous_id
    σ hσ hσi ρ hρ hρi
  have h1 : (f'.comp f : _ →ₗ[ℝ] _) = LinearMap.id :=
    unique_linear ρ hρ hρi ρ hρ hρi _ _ (fun X g hg => hf' _ g (hf X g hg)) fun X g hg => hg
  have h2 : (f.comp f' : _ →ₗ[ℝ] _) = LinearMap.id :=
    unique_linear σ hσ hσi σ hσ hσi _ _ (fun X g hg => hf _ g (hf' X g hg)) fun X g hg => hg
  have h1' : ∀ X, f' (f X) = X := fun X => LinearMap.congr_fun h1 X
  have h2' : ∀ X, f (f' X) = X := fun X => LinearMap.congr_fun h2 X
  refine ⟨{ f with invFun := f', left_inv := h1', right_inv := h2' }, fun X g => ⟨hf X g, ?_⟩, ?_⟩
  · intro hg
    have h3 := hf' (f X) g hg
    rw [h1'] at h3
    exact h3
  · intro e he
    refine LieEquiv.ext fun X => ?_
    exact LinearMap.congr_fun (unique_linear ρ hρ hρi σ hσ hσi e f
      (fun X g => (he X g).mp) hf) X

end Independence

end D5.S3.Quantum.Analysis.LinearGroups.RepresentationIndependence
