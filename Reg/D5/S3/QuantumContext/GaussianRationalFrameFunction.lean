import D5.S3.QuantumContext.GaussianRationalFrameFunction
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

set_option autoImplicit false

namespace Reg.D5.S3.QuantumContext.GaussianRationalFrameFunction

open _root_.D5.S3.QuantumContext.GaussianRationalFrameFunction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Matrix

noncomputable section

/-- The state is a vector of the cube of the Gaussian rationals; the readout is its weight. -/
private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Fin 3 → GaussianRational) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ v => rayWeight v) (fun e => nomatch e)

/-- The readout that replaces every weight by `2`. -/
private def two : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

/-- The standard basis of the cube. -/
private def basis (j : Fin 3) : Fin 3 → GaussianRational := fun k => if k = j then 1 else 0

private theorem basis_ne_zero (j : Fin 3) : basis j ≠ 0 := fun h => by
  have := congrFun h j
  simp [basis] at this

private theorem basis_orthogonal {j l : Fin 3} (h : j ≠ l) : star (basis j) ⬝ᵥ basis l = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = l
  · simp [basis, hk, h.symm]
  · simp [basis, hk]

private theorem basis_sum :
    rayWeight (basis 0) + rayWeight (basis 1) + rayWeight (basis 2) = 1 :=
  rayWeight_frame_function_not_quadratic.2.2.1 _ _ _ (basis_ne_zero 0) (basis_ne_zero 1)
    (basis_ne_zero 2) (basis_orthogonal (by decide)) (basis_orthogonal (by decide))
    (basis_orthogonal (by decide))

private theorem weight_ones : rayWeight (fun _ => ⟨1, 0⟩) = 2 / 3 := by
  rw [rayWeight, ite_eq_left]
  refine ⟨1, 0, 0, one_ne_zero, fun k => ?_, by simp⟩
  rw [one_mul]
  simp

private theorem depends : ObservationalDependence signature actual := by
  intro i
  by_contra h
  have hall : ∀ v, rayWeight v = 2 / 3 := fun v => by
    by_contra hv
    exact h ⟨(), v, fun _ => ⟨1, 0⟩, fun he => hv (he.trans weight_ones)⟩
  have := basis_sum
  rw [hall, hall, hall] at this
  norm_num at this

private abbrev frameArena : Arena where
  signature := signature
  Law R :=
    (∀ v : Fin 3 → GaussianRational,
      rayWeight v = 0 ∨ rayWeight v = 1 / 3 ∨ rayWeight v = 2 / 3) ∧
    (∀ (c : GaussianRational) (v : Fin 3 → GaussianRational), c ≠ 0 →
      rayWeight (c • v) = rayWeight v) ∧
    (∀ u v w : Fin 3 → GaussianRational, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      star u ⬝ᵥ v = 0 → star u ⬝ᵥ w = 0 → star v ⬝ᵥ w = 0 →
      R.readout () () u + rayWeight v + rayWeight w = 1) ∧
    ¬ ∃ A : Matrix (Fin 3) (Fin 3) ℂ, ∀ v : Fin 3 → ℚ, v ≠ 0 →
      (∀ k, v k = 0 ∨ v k = 1) →
      (rayWeight (fun k => ⟨v k, 0⟩) : ℂ) =
        (star (fun k => (v k : ℂ)) ⬝ᵥ A *ᵥ fun k => (v k : ℂ)) /
          (star (fun k => (v k : ℂ)) ⬝ᵥ fun k => (v k : ℂ))

private theorem two_rejected : ¬ frameArena.Law two := by
  intro h
  have hs : (2 : ℚ) + rayWeight (basis 1) + rayWeight (basis 2) = 1 :=
    h.2.2.1 (basis 0) (basis 1) (basis 2) (basis_ne_zero 0) (basis_ne_zero 1)
      (basis_ne_zero 2) (basis_orthogonal (by decide)) (basis_orthogonal (by decide))
      (basis_orthogonal (by decide))
  have h1 := h.1 (basis 1)
  have h2 := h.1 (basis 2)
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] at hs <;>
    norm_num at hs

def frameFamily : Registration frameArena
    (type_of% @rayWeight_frame_function_not_quadratic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@rayWeight_frame_function_not_quadratic, two, two_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ two_rejected
  dependence := depends

def frameRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rayWeight_frame_function_not_quadratic) (Realization signature) Unit Unit where
  unitName := `D5.S3.QuantumContext.GaussianRationalFrameFunction.rayWeight_frame_function_not_quadratic.__information_unit
  realizationName := `Reg.D5.S3.QuantumContext.GaussianRationalFrameFunction.frameFamily
  realizationSource := none
  generated := false
  arena := .source ⟨frameArena⟩
  objectArena := .source ⟨frameArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source frameArena ⟨frameFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ v => rayWeight v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumContext.GaussianRationalFrameFunction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.QuantumContext.GaussianRationalFrameFunction
