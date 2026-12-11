/- GID: D5/S3/Quantum/Analysis/NullConeGravity/FockAffineVisibility
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/FockAffineVisibility
   mirror-E: none(waiver:identity-in-the-occupation-Fock-representation)
   anchors: []
   utility: none
   digest: Exact vacuum commutator visibility for two rotations with distinct Weyl centers. -/
import D5.S3.Quantum.Analysis.NullConeGravity.CCRFockWeyl
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Fock visibility of displaced rotations -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility

open CCRFockOccupation CCRFockWeyl

universe u v
variable {I : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Fock lift sends the coherent exponential at x to the one at Rx. -/
def fockLift (b : HilbertBasis I ℂ H) (R : H ≃ₗᵢ[ℂ] H) :
    BosonFock I ≃ₗᵢ[ℂ] BosonFock I :=
  fockBasisChange b (HilbertBasis.ofRepr (R.trans b.repr))

private theorem fockLift_exponential (b : HilbertBasis I ℂ H) (R : H ≃ₗᵢ[ℂ] H) (x : H) :
    fockLift b R (fockExponential b x) = fockExponential b (R x) := by
  rw [fockLift, fockBasisChange_exponential]
  rfl

private theorem coherent_ext (b : HilbertBasis I ℂ H) (U V : BosonFock I ≃ₗᵢ[ℂ] BosonFock I)
    (h : ∀ x : H, U (fockExponential b x) = V (fockExponential b x)) : U = V := by
  apply LinearIsometryEquiv.ext
  intro ψ
  refine (fockExponential_dense_span b).induction ?_ (isClosed_eq U.continuous V.continuous) ψ
  exact LinearMap.eqOn_span (f := U.toLinearEquiv.toLinearMap) (g := V.toLinearEquiv.toLinearMap)
    (by rintro _ ⟨x, rfl⟩; exact h x)

private theorem fockLift_weyl (b : HilbertBasis I ℂ H) (R : H ≃ₗᵢ[ℂ] H) (z : H)
    (ψ : BosonFock I) :
    fockLift b R (fockWeyl b z ψ) = fockWeyl b (R z) (fockLift b R ψ) := by
  have h : (fockWeyl b z).trans (fockLift b R) = (fockLift b R).trans (fockWeyl b (R z)) := by
    apply coherent_ext b
    intro x
    simp only [LinearIsometryEquiv.trans_apply, fockWeyl_exponential, fockLift_exponential,
      map_smul, LinearIsometryEquiv.norm_map, R.inner_map_map, map_add]
  exact DFunLike.congr_fun h ψ

private theorem fockLift_commute (b : HilbertBasis I ℂ H) (R₁ R₂ : H ≃ₗᵢ[ℂ] H)
    (comm : ∀ x, R₁ (R₂ x) = R₂ (R₁ x)) (ψ : BosonFock I) :
    fockLift b R₁ (fockLift b R₂ ψ) = fockLift b R₂ (fockLift b R₁ ψ) := by
  have h : (fockLift b R₂).trans (fockLift b R₁) = (fockLift b R₁).trans (fockLift b R₂) := by
    apply coherent_ext b
    intro x
    simp only [LinearIsometryEquiv.trans_apply, fockLift_exponential, comm x]
  exact DFunLike.congr_fun h ψ

/-- Choose the Weyl center with the convention U = W(−v) Γ(R) W(v). -/
def displacedRotation (b : HilbertBasis I ℂ H) (R : H ≃ₗᵢ[ℂ] H) (v : H) :
    BosonFock I ≃ₗᵢ[ℂ] BosonFock I :=
  ((fockWeyl b v).trans (fockLift b R)).trans (fockWeyl b (-v))

/-- Displacement of the group commutator in the order U₁ U₂ U₁⁻¹ U₂⁻¹. -/
def commutatorDisplacement (R₁ R₂ : H ≃ₗᵢ[ℂ] H) (v₁ v₂ : H) : H :=
  let d := R₂ (v₂ - v₁) - (v₂ - v₁)
  R₁ d - d

private def weylPhase (z w : H) : ℂ :=
  Complex.exp (-(Complex.I * (⟪z, w⟫_ℂ).im))

private theorem weylPhase_norm (z w : H) : ‖weylPhase z w‖ = 1 := by
  simp [weylPhase, Complex.norm_exp, Complex.mul_re]

private theorem displacedRotation_mul (b : HilbertBasis I ℂ H) (R S : H ≃ₗᵢ[ℂ] H)
    (v w : H) (ψ : BosonFock I) :
    let y := R v - v
    let z := S w - w
    displacedRotation b R v (displacedRotation b S w ψ) =
      (weylPhase (-w) (S w) * weylPhase (-v) (R v) * weylPhase y (R z)) •
        fockWeyl b (y + R z) (fockLift b R (fockLift b S ψ)) := by
  dsimp only
  have action (Q : H ≃ₗᵢ[ℂ] H) (a : H) (ξ : BosonFock I) :
      displacedRotation b Q a ξ =
        weylPhase (-a) (Q a) • fockWeyl b (Q a - a) (fockLift b Q ξ) := by
    simp only [displacedRotation, LinearIsometryEquiv.trans_apply, fockLift_weyl,
      fockWeyl_mul, weylPhase, sub_eq_add_neg, add_comm (-a) (Q a)]
  rw [action R v, action S w, map_smul, map_smul, fockLift_weyl, fockWeyl_mul]
  simp only [smul_smul, weylPhase]
  congr 1
  ring

private theorem shift_eq (R₁ R₂ : H ≃ₗᵢ[ℂ] H) (v₁ v₂ : H)
    (comm : ∀ x, R₁ (R₂ x) = R₂ (R₁ x)) :
    commutatorDisplacement R₁ R₂ v₁ v₂ + ((R₂ v₂ - v₂) + R₂ (R₁ v₁ - v₁)) =
      (R₁ v₁ - v₁) + R₁ (R₂ v₂ - v₂) := by
  simp only [commutatorDisplacement, map_sub, comm]
  abel

private theorem displaced_rotation_visibility (b : HilbertBasis I ℂ H) (R₁ R₂ : H ≃ₗᵢ[ℂ] H)
    (v₁ v₂ : H) (comm : ∀ x, R₁ (R₂ x) = R₂ (R₁ x)) :
    let U := displacedRotation b R₁ v₁
    let V := displacedRotation b R₂ v₂
    let Ω := fockVacuum I
    ‖⟪Ω, U (V (U.symm (V.symm Ω)))⟫_ℂ‖ =
      Real.exp (-(‖commutatorDisplacement R₁ R₂ v₁ v₂‖ ^ 2) / 2) := by
  dsimp only
  let U := displacedRotation b R₁ v₁
  let V := displacedRotation b R₂ v₂
  let Ω := fockVacuum I
  let ξ := U.symm (V.symm Ω)
  let z := commutatorDisplacement R₁ R₂ v₁ v₂
  let w₁ := R₁ v₁ - v₁
  let w₂ := R₂ v₂ - v₂
  let s₁ := w₁ + R₁ w₂
  let s₂ := w₂ + R₂ w₁
  let c₁ := weylPhase (-v₂) (R₂ v₂) * weylPhase (-v₁) (R₁ v₁) * weylPhase w₁ (R₁ w₂)
  let c₂ := weylPhase (-v₁) (R₁ v₁) * weylPhase (-v₂) (R₂ v₂) * weylPhase w₂ (R₂ w₁)
  change ‖⟪Ω, U (V ξ)⟫_ℂ‖ = Real.exp (-(‖z‖ ^ 2) / 2)
  have h₁ : U (V ξ) = c₁ • fockWeyl b s₁ (fockLift b R₁ (fockLift b R₂ ξ)) :=
    displacedRotation_mul b R₁ R₂ v₁ v₂ ξ
  have h₂ : V (U ξ) = c₂ • fockWeyl b s₂ (fockLift b R₁ (fockLift b R₂ ξ)) := by
    rw [fockLift_commute b R₁ R₂ comm]
    exact displacedRotation_mul b R₂ R₁ v₂ v₁ ξ
  have hΩ : V (U ξ) = Ω := by simp [ξ]
  have htransport : fockWeyl b z Ω =
      (c₂ * weylPhase z s₂) • fockWeyl b s₁ (fockLift b R₁ (fockLift b R₂ ξ)) := by
    rw [← hΩ, h₂, map_smul, fockWeyl_mul, smul_smul, shift_eq R₁ R₂ v₁ v₂ comm]
    rfl
  have hc₁ : ‖c₁‖ = 1 := by simp [c₁, weylPhase_norm]
  have hc₂ : ‖c₂‖ = 1 := by simp [c₂, weylPhase_norm]
  calc
    ‖⟪Ω, U (V ξ)⟫_ℂ‖ = ‖⟪Ω, fockWeyl b s₁ (fockLift b R₁ (fockLift b R₂ ξ))⟫_ℂ‖ := by
      rw [h₁, inner_smul_right, norm_mul, hc₁, one_mul]
    _ = ‖⟪Ω, fockWeyl b z Ω⟫_ℂ‖ := by
      rw [htransport, inner_smul_right, norm_mul, norm_mul, hc₂, weylPhase_norm, one_mul, one_mul]
    _ = Real.exp (-(‖z‖ ^ 2) / 2) := by
      rw [fockWeyl_vacuum_inner, Complex.norm_exp]
      congr 1
      norm_cast

/-- The Fock lifts are Weyl-covariant and the two rotated readings have the stated visibility. -/
theorem covariance_and_visibility (b : HilbertBasis I ℂ H) (R₁ R₂ : H ≃ₗᵢ[ℂ] H)
    (v₁ v₂ : H) (comm : ∀ x, R₁ (R₂ x) = R₂ (R₁ x)) :
    let observe := Real.exp
    (∀ (z : H) (ψ : BosonFock I),
      fockLift b R₁ (fockWeyl b z ψ) = fockWeyl b (R₁ z) (fockLift b R₁ ψ) ∧
      fockLift b R₂ (fockWeyl b z ψ) = fockWeyl b (R₂ z) (fockLift b R₂ ψ)) ∧
    (let U := displacedRotation b R₁ v₁
     let V := displacedRotation b R₂ v₂
     let Ω := fockVacuum I
     ‖⟪Ω, U (V (U.symm (V.symm Ω)))⟫_ℂ‖ =
       observe (-(‖commutatorDisplacement R₁ R₂ v₁ v₂‖ ^ 2) / 2)) := by
  exact ⟨fun z ψ => ⟨fockLift_weyl b R₁ z ψ, fockLift_weyl b R₂ z ψ⟩,
    displaced_rotation_visibility b R₁ R₂ v₁ v₂ comm⟩

end D5.S3.Quantum.Analysis.NullConeGravity.FockAffineVisibility
