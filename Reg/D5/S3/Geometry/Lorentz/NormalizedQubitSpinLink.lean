import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink
import Reg.Support.DependentFamily

open scoped Matrix ComplexOrder MatrixOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink

open Matrix
open _root_.D5.S3.Geometry.Lorentz.SL2CLorentzCover4D (H2 SL2C)
open _root_.D5.S3.Geometry.Hyperbolic.BlochBallKleinModel
open _root_.D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch blochMatrix blochLinear bloch_geometry_of_isHermitian)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink (densityBoost blochFilter_iff_existsUnique_su2
  traceFactor blochFilter_traceFactor)

noncomputable section

abbrev signature : Signature where
  Params := SL2C
  State _ := EuclideanSpace ℝ (Fin 3)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := EuclideanSpace ℝ (Fin 3)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ A r => blochFilter (A : H2) r) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law ρ :=
    ∀ (A : SL2C) {X Y : H2}
      (hX : X.PosDef) (hY : Y.PosDef) (_ : X.trace = 1) (_ : Y.trace = 1),
      ρ.readout () A (bloch X) = bloch Y ↔
        ∃! U : SL2C, (U : H2) * (U : H2)ᴴ = 1 ∧
          A = densityBoost Y hY * U * (densityBoost X hX)⁻¹

private def shift : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private theorem shift_ne_zero : shift ≠ 0 := by
  intro h
  have h0 := congrArg (fun r : EuclideanSpace ℝ (Fin 3) => r 0) h
  simp [shift] at h0

private def rejected : Realization signature :=
  realize signature (fun _ _ r => r + shift) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let X : H2 := (1 / 2 : ℝ) • (1 : H2)
  have hp : X.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have ht : X.trace = 1 := by
    change ((1 / 2 : ℝ) • (1 : H2)).trace = 1
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.trace_smul, Matrix.trace_one]
    norm_num
  have hf : blochFilter ((1 : SL2C) : H2) (bloch X) = bloch X :=
    bloch_ball_hyperbolic.2.1 (bloch X)
  have he := (h (1 : SL2C) hp hp ht ht).mpr
    ((blochFilter_iff_existsUnique_su2 1 hp hp ht ht).mp hf)
  change bloch X + shift = bloch X at he
  exact shift_ne_zero (add_left_cancel (he.trans (add_zero _).symm))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, shift, 0, ?_⟩
  change blochFilter (1 : H2) shift ≠ blochFilter (1 : H2) 0
  rw [bloch_ball_hyperbolic.2.1, bloch_ball_hyperbolic.2.1]
  exact shift_ne_zero

abbrev sourceStatement : Prop := type_of% @blochFilter_iff_existsUnique_su2

def source_registration : Registration arena sourceStatement where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@blochFilter_iff_existsUnique_su2, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := dependence

def blochFilter_iff_existsUnique_su2_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@blochFilter_iff_existsUnique_su2) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink.blochFilter_iff_existsUnique_su2_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ A r => blochFilter (A : H2) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

/-- Vary the lift at a fixed input matrix. The law carries the endpoint hypotheses. -/
abbrev traceSignature : Signature where
  Params := H2
  State _ := SL2C
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def traceActual : Realization traceSignature :=
  realize traceSignature (fun _ X A => traceFactor A X) (fun e => nomatch e)

def traceRejected : Realization traceSignature :=
  realize traceSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Replace the left-hand side of the source equality by the one real readout. -/
abbrev traceArena : Arena where
  signature := traceSignature
  Law ρ := ∀ (A : SL2C) {X Y : H2},
    X.PosDef → Y.PosDef → X.trace = 1 → Y.trace = 1 →
      blochFilter (A : H2) (bloch X) = bloch Y →
      ρ.readout () X A = Real.sqrt (X.det.re / Y.det.re)

private def diagonalReal (a b : ℝ) : H2 :=
  diagonal ![(a : ℂ), (b : ℂ)]

private theorem diagonalReal_posDef {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (diagonalReal a b).PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i
  · simpa [Complex.lt_def] using ha
  · simpa [Complex.lt_def] using hb

private theorem diagonalReal_trace (a b : ℝ) :
    (diagonalReal a b).trace = ((a + b : ℝ) : ℂ) := by
  simp [diagonalReal, Fin.sum_univ_two]

private theorem diagonalReal_mul (a b c d : ℝ) :
    diagonalReal a b * diagonalReal c d = diagonalReal (a * c) (b * d) := by
  rw [diagonalReal, diagonalReal, diagonalReal, diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem diagonalReal_adjoint (a b : ℝ) :
    (diagonalReal a b)ᴴ = diagonalReal a b := by
  rw [diagonalReal, diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem real_smul_diagonalReal (t a b : ℝ) :
    t • diagonalReal a b = diagonalReal (t * a) (t * b) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), diagonalReal, diagonalReal, ← diagonal_smul]
  congr 1
  funext i
  fin_cases i <;> simp

private def diagonalLift (a b : ℝ) (hab : a * b = 1) : SL2C :=
  ⟨diagonalReal a b, by simp [diagonalReal, det_diagonal, Fin.prod_univ_two, ← Complex.ofReal_mul, hab]⟩

private def input : H2 := diagonalReal (1 / 2) (1 / 2)

private theorem input_posDef : input.PosDef := diagonalReal_posDef (by norm_num) (by norm_num)

private theorem input_trace : input.trace = 1 := by
  rw [input, diagonalReal_trace]
  norm_num

/-- Both fixtures satisfy exact Bloch transport and supply the stated real normalizer. -/
private theorem diagonal_link (a b p q τ : ℝ) (hab : a * b = 1)
    (_hp : 0 < p) (_hq : 0 < q) (hpq : p + q = 1)
    (h₀ : a * (1 / 2) * a = τ * p) (h₁ : b * (1 / 2) * b = τ * q) :
    blochFilter (diagonalLift a b hab : H2) (bloch input) = bloch (diagonalReal p q) ∧
      traceFactor (diagonalLift a b hab) input = τ := by
  have hcong : (diagonalLift a b hab : H2) * input * (diagonalLift a b hab : H2)ᴴ =
      τ • diagonalReal p q := by
    change diagonalReal a b * diagonalReal (1 / 2) (1 / 2) * (diagonalReal a b)ᴴ = _
    rw [diagonalReal_adjoint, diagonalReal_mul, diagonalReal_mul,
      real_smul_diagonalReal, h₀, h₁]
  have hτ : traceFactor (diagonalLift a b hab) input = τ := by
    change ((diagonalLift a b hab : H2) * input * (diagonalLift a b hab : H2)ᴴ).trace.re = _
    rw [hcong, real_smul_diagonalReal, diagonalReal_trace, Complex.ofReal_re,
      ← mul_add, hpq, mul_one]
  have hinput : input = blochMatrix 1 (bloch input) := by
    simpa only [input_trace, Complex.one_re] using
      (bloch_geometry_of_isHermitian input input_posDef.isHermitian).1
  refine ⟨?_, hτ⟩
  have hτne : τ ≠ 0 := by
    intro hzero
    have hy₀ : a * (1 / 2) * a = 0 := by simpa [hzero] using h₀
    have ha : a ≠ 0 := by intro ha; simp [ha] at hab
    exact (mul_ne_zero (mul_ne_zero ha (by norm_num)) ha) hy₀
  unfold blochFilter
  rw [← hinput]
  change (traceFactor (diagonalLift a b hab) input)⁻¹ •
      bloch ((diagonalLift a b hab : H2) * input * (diagonalLift a b hab : H2)ᴴ) = _
  rw [hτ, hcong, show bloch (τ • diagonalReal p q) = τ • bloch (diagonalReal p q)
    from blochLinear.map_smul _ _, smul_smul, inv_mul_cancel₀ hτne, one_smul]

private theorem link_two :
    blochFilter (diagonalLift 2 (1 / 2) (by norm_num) : H2) (bloch input) =
      bloch (diagonalReal (16 / 17) (1 / 17)) ∧
      traceFactor (diagonalLift 2 (1 / 2) (by norm_num)) input = 17 / 8 :=
  diagonal_link 2 (1 / 2) (16 / 17) (1 / 17) (17 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem link_three :
    blochFilter (diagonalLift 3 (1 / 3) (by norm_num) : H2) (bloch input) =
      bloch (diagonalReal (81 / 82) (1 / 82)) ∧
      traceFactor (diagonalLift 3 (1 / 3) (by norm_num)) input = 41 / 9 :=
  diagonal_link 3 (1 / 3) (81 / 82) (1 / 82) (41 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem trace_rejects : ¬ traceArena.Law traceRejected := by
  intro h
  have hy : (diagonalReal (16 / 17) (1 / 17)).trace = 1 := by
    rw [diagonalReal_trace]
    norm_num
  have hpos := diagonalReal_posDef (a := 16 / 17) (b := 1 / 17) (by norm_num) (by norm_num)
  have hbad := h _ input_posDef hpos input_trace hy link_two.1
  have hgood := blochFilter_traceFactor _ input_posDef hpos input_trace hy link_two.1
  change (0 : ℝ) = _ at hbad
  rw [link_two.2, ← hbad] at hgood
  norm_num at hgood

theorem trace_dependence : ObservationalDependence traceSignature traceActual := by
  intro i
  cases i
  refine ⟨input, diagonalLift 2 (1 / 2) (by norm_num),
    diagonalLift 3 (1 / 3) (by norm_num), ?_⟩
  change traceFactor _ input ≠ traceFactor _ input
  rw [link_two.2, link_three.2]
  norm_num

abbrev traceStatement : Prop := type_of% @blochFilter_traceFactor

def traceSource : Registration traceArena traceStatement where
  actual := traceActual
  bridge := Iff.rfl
  variation := ⟨@blochFilter_traceFactor, traceRejected, trace_rejects⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨traceRejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, trace_rejects⟩
    · intro e
      exact nomatch e
  dependence := trace_dependence

def blochFilter_traceFactor_registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@blochFilter_traceFactor) (Realization traceSignature) Unit Unit := {
  unitName := `D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink.blochFilter_traceFactor.audit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink.traceSource
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize traceSignature (fun _ X A => traceFactor A X) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Geometry.Lorentz.NormalizedQubitSpinLink
