import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open _root_.D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich (forgetB forgetC forgetBC)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich

open _root_.D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich (relativeEntropy_tensorization)

universe u

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

local notation "D(" A "," B ")" => Complex.re (Matrix.trace (A * (CFC.log A - CFC.log B)))

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
private abbrev arena : Arena where
  signature := signature
  Law F := ∀ {R B C : Type u}
      [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (sR : Matrix R R ℂ) (sB : Matrix B B ℂ) (sC : Matrix C C ℂ)
      (hsR : sR.PosDef) (hsB : sB.PosDef) (hsC : sC.PosDef)
      (htrR : sR.trace = 1) (htrB : sB.trace = 1) (htrC : sC.trace = 1)
      (P Q : Matrix ((R × B) × C) ((R × B) × C) ℂ) (hP : P.trace = 1) (hQ : Q.trace = 1)
      (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M)
      (hPlo : (P - m • ((sR ⊗ₖ sB) ⊗ₖ sC)).PosSemidef)
      (hPhi : (M • ((sR ⊗ₖ sB) ⊗ₖ sC) - P).PosSemidef)
      (hQlo : (Q - m • ((sR ⊗ₖ sB) ⊗ₖ sC)).PosSemidef)
      (hQhi : (M • ((sR ⊗ₖ sB) ⊗ₖ sC) - Q).PosSemidef),
    F.readout () ()
      (D(P, Q) - D(forgetBC P, forgetBC Q))
      (((M + m) / (2 * m)) *
        ((D(P, Q) - D(forgetB P, forgetB Q)) + (D(P, Q) - D(forgetC P, forgetC Q))))

theorem source_equivalence :
    (type_of% @relativeEntropy_tensorization.{u}) ↔ arena.{u}.Law actual := Iff.rfl

private abbrev Singleton := ULift.{u} Unit

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let I : Matrix Singleton.{u} Singleton.{u} ℂ := 1
  let J : Matrix ((Singleton.{u} × Singleton.{u}) × Singleton.{u})
      ((Singleton.{u} × Singleton.{u}) × Singleton.{u}) ℂ := 1
  have hI : I.PosDef := Matrix.PosDef.one
  have htr : I.trace = 1 := by
    simp only [I, Matrix.trace_one, Fintype.card_ulift, Fintype.card_unit, Nat.cast_one]
  have hS : ((I ⊗ₖ I) ⊗ₖ I) = J := by
    simp only [I, J, Matrix.one_kronecker_one]
  have hJtrace : J.trace = 1 := by
    rw [← hS]
    simp only [Matrix.trace_kronecker, htr, mul_one]
  have hlo : (J - (1 : ℝ) • ((I ⊗ₖ I) ⊗ₖ I)).PosSemidef := by
    rw [hS, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  have hhi : ((1 : ℝ) • ((I ⊗ₖ I) ⊗ₖ I) - J).PosSemidef := by
    rw [hS, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  exact h (R := Singleton.{u}) (B := Singleton.{u}) (C := Singleton.{u})
    I I I hI hI hI htr htr htr J J hJtrace hJtrace 1 1 one_pos le_rfl hlo hhi hlo hhi

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  intro he
  have hh := congrFun he 0
  norm_num [actual, realize] at hh

def family : Registration arena.{u} (type_of% @relativeEntropy_tensorization.{u}) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨@relativeEntropy_tensorization, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@relativeEntropy_tensorization.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich.relativeEntropy_tensorization.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich
    definition := none
    coordinates := #[]
    readouts := #[{
      -- Three carriers, six instances and twenty-one arguments precede the comparison.
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Reg.D5.S3.Quantum.Divergence.Markov.UmegakiProductSandwich
