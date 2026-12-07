import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Poisson.PaisPoissonCenter
import Reg.Support.SingleDependentReadout

/-! The selected observation is the signed contribution of the first energy
to the center generator. Erasing it makes the center claim fail already at s = 1. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Poisson.PaisPoissonCenter
open Omega.PaisPoisson Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace Reg.D5.S3.Geometry.Poisson.PaisPoissonCenter

abbrev Exponents := Σ _ : ℕ, ℕ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Exponents (fun _ => ℝ)
    (fun p => Paper p.1 p.2)

def actual : Realization signature :=
  realize signature (fun _ p s => s • qu p.1 p.2) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (Ω s : ℝ), Ω ≠ 0 →
    ∀ a : Paper n m,
      (∀ z : Paper n m, (paperPoisson n m hn hm Ω s).bracket.ham a z = 0) ↔
        a ∈ Set.range (aeval (qv n m - R.readout () ⟨n, m⟩ s) :
          ℝ[X] →ₐ[ℝ] Paper n m)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h1 : 0 < (1 : ℕ) := by decide
  have hv : (paperPoisson 1 1 h1 h1 1 1).bracket.ham (qv 1 1) (qx 1 1) = 0 :=
    (h 1 1 h1 h1 1 1 one_ne_zero (qv 1 1)).mpr
      ⟨X, by simp [rejected, realize]⟩ (qx 1 1)
  have ht := (quotientBracket_table 1 1 h1 h1 1 1).vx
  change (quotientBracket 1 1 h1 h1 1 1).ham (qv 1 1) (qx 1 1) = 0 at hv
  rw [hv, one_smul, one_smul] at ht
  have hy := congrArg (fun a : Paper 1 1 => (paperEquiv 1 1 a).im) ht
  have hz : (0 : B) = 1 := by
    simpa only [map_zero, QuadraticAlgebra.im_zero, paperEquiv_qy, y,
      QuadraticAlgebra.im_omega] using hy
  exact zero_ne_one hz

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
    intro h
    have hu : (0 : Paper 1 1) = qu 1 1 := by simpa [actual, realize] using h
    let f : A 1 1 →ₐ[ℝ] ℝ := evaluate 1 0 0 0 (by norm_num)
    have he := congrArg (fun a : Paper 1 1 => f (paperEquiv 1 1 a)) hu
    have hz : (0 : ℝ) = 1 := by simpa [f] using he
    exact zero_ne_one hz

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonCenter.signed_energy
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonCenter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => s • qu p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonCenter
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms family
#print axioms registration

end Reg.D5.S3.Geometry.Poisson.PaisPoissonCenter
