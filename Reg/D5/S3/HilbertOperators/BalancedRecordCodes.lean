import D5.S3.HilbertOperators.BalancedRecordCodes
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.HilbertOperators.BalancedRecordCodes

open _root_.D5.S3.HilbertOperators.ComplementaryRecordCodes
open _root_.D5.S3.HilbertOperators.BalancedRecordCodes
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Filter Topology Set
open scoped InnerProductSpace ENNReal
universe u
noncomputable section

private abbrev signature : Signature.{u+1,0,0,0,0} :=
  _root_.Reg.Support.UniverseSingleReadout.signature Problem.{u}
    (fun _ => ℝ) (fun _=>ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p x => splitAmplitude p x) (fun e => nomatch e)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena.{u+1,0,0,0,0} where
  signature := signature
  Law R :=
    ∀ p : Problem.{u},
      let observe := R.readout () p
      ExtremalInputs p → ∀ q : ℝ, 0<q → q<1 →
      ∃ C : BalancedCode p q,
        (∀ x : C.space, p.V x=(observe q : ℂ) • C.bulkIsometry x) ∧
        (∀ x : C.space, p.O x=(observe (1-q) : ℂ) • C.recordIsometry x) ∧
        (∀ x : C.space, C.bulkDecoder (p.V x)=(observe q : ℂ) • x) ∧
        (∀ x : C.space, C.recordDecoder (p.O x)=(observe (1-q) : ℂ) • x)

private abbrev E := lp (fun _ : ULift.{u} ℕ => ℂ) 2
private abbrev B := WithLp 2 (E.{u} × E.{u})
private def e (n : ℕ) : E.{u} := lp.single 2 (ULift.up n) 1
private def uvec (n : ℕ) : B.{u} := WithLp.toLp 2 (0, e.{u} n)
private def vvec (n : ℕ) : B.{u} := WithLp.toLp 2 (e.{u} n, 0)

private theorem orth_u : Orthonormal ℂ uvec.{u} := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [WithLp.prod_inner_apply]
  change ⟪(0:E.{u}), (0:E.{u})⟫_ℂ + ⟪e.{u} i,e.{u} j⟫_ℂ = _
  rw [inner_zero_left, zero_add]
  by_cases h : i = j
  · subst j; simp [e]
  · simp [e, lp.inner_single_left, lp.single_apply, h]

private theorem orth_v : Orthonormal ℂ vvec.{u} := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [WithLp.prod_inner_apply]
  change ⟪e.{u} i,e.{u} j⟫_ℂ + ⟪(0:E.{u}),(0:E.{u})⟫_ℂ = _
  rw [inner_zero_left, add_zero]
  by_cases h : i = j
  · subst j; simp [e]
  · simp [e, lp.inner_single_left, lp.single_apply, h]

private theorem weak_of_orthonormal {v : ℕ → B.{u}}
    (hv : Orthonormal ℂ v) (x : B.{u}) :
    Tendsto (fun i => ⟪x,v i⟫_ℂ) atTop (𝓝 0) := by
  have h := (hv.inner_products_summable (x := x)).tendsto_atTop_zero
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have he : ∀ i, Real.sqrt (‖⟪v i,x⟫_ℂ‖^2) = ‖⟪x,v i⟫_ℂ‖ := by
    intro i
    rw [Real.sqrt_sq (norm_nonneg _), ← inner_conj_symm x (v i), Complex.norm_conj]
  change Tendsto (fun i => Real.sqrt (‖⟪v i,x⟫_ℂ‖^2)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [he, Real.sqrt_zero] using hs

private abbrev sample : Problem.{u} where
  H := B.{u}
  G := E.{u}
  K := E.{u}
  V := (ContinuousLinearMap.fst ℂ E.{u} E.{u}).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E.{u} E.{u}).toContinuousLinearMap
  O := (ContinuousLinearMap.snd ℂ E.{u} E.{u}).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ E.{u} E.{u}).toContinuousLinearMap
  u := uvec.{u}
  v := vvec.{u}

private theorem sample_balance (x : B.{u}) :
    ‖sample.{u}.V x‖^2 + ‖sample.{u}.O x‖^2 = ‖x‖^2 :=
  (WithLp.prod_norm_sq_eq_of_L2 x).symm

private theorem sample_smallV :
    Tendsto (fun i => ‖sample.{u}.V (sample.{u}.u i)‖) atTop (𝓝 0) := by
  change Tendsto (fun _ : ℕ => ‖(0:E.{u})‖) atTop (𝓝 0)
  simpa only [norm_zero] using tendsto_const_nhds

private theorem sample_smallO :
    Tendsto (fun i => ‖sample.{u}.O (sample.{u}.v i)‖) atTop (𝓝 0) := by
  change Tendsto (fun _ : ℕ => ‖(0:E.{u})‖) atTop (𝓝 0)
  simpa only [norm_zero] using tendsto_const_nhds

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  have admissible : ExtremalInputs sample.{u} := ⟨sample_balance,orth_u.1,orth_v.1,
    weak_of_orthonormal orth_u,weak_of_orthonormal orth_v,sample_smallV,sample_smallO⟩
  obtain ⟨C,hV,_,_,_⟩ := h sample.{u} admissible (1/2) (by norm_num) (by norm_num)
  let x := C.e 0
  have hx : ‖x‖=1 := C.orthonormal.1 0
  have hnorm := C.bulkNorm x
  rw [hx] at hnorm
  have he := hV x
  change sample.{u}.V x = (2 : ℂ) • C.bulkIsometry x at he
  rw [he,norm_smul,C.bulkIsometry.norm_map,hx] at hnorm
  norm_num at hnorm

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  refine ⟨sample.{u}, (1/2 : ℝ), (1/3 : ℝ), ?_⟩
  intro h
  change Real.sqrt (1/2:ℝ) = Real.sqrt (1/3:ℝ) at h
  have hs := congrArg (fun a : ℝ => a^2) h
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hs
  norm_num at hs

def source : Registration arena.{u} (type_of% @balanced_record_code.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@balanced_record_code.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := dependence

set_option linter.style.longLine false in
def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_record_code.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.HilbertOperators.BalancedRecordCodes.balanced_record_code.__information_unit
  realizationName := `Reg.D5.S3.HilbertOperators.BalancedRecordCodes.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => splitAmplitude p x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.HilbertOperators.BalancedRecordCodes
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.HilbertOperators.BalancedRecordCodes

