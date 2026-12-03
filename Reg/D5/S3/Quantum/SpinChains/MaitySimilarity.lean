import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.SpinChains.MaitySimilarity

namespace Reg.D5.S3.Quantum.SpinChains.MaitySimilarity
open Matrix LeanInformationAudit
open scoped Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Quantum.SpinChains.MaitySimilarity

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ ChainMatrix (fun _ => ℕ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ P => P.rank) (fun a => nomatch a)

def shifted : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ L P => P.rank + 2 ^ L + 1) (fun a => nomatch a)

def arena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {L : ℕ} (_hL : 2 ≤ L),
    hᴴ = h ∧
    (wordTensor (fun _ : Fin L => G) * wordTensor (fun _ : Fin L => GInv) = 1 ∧
      wordTensor (fun _ : Fin L => GInv) * wordTensor (fun _ : Fin L => G) = 1) ∧
    (∀ e : Edge L, wordTensor (fun _ : Fin L => G) * chainBond h e *
        wordTensor (fun _ : Fin L => GInv) = chainBond transformed e) ∧
    Fintype.card (Fin L → Bool) = 2 ^ L ∧
    Fintype.card (Word L) = 3 ^ L ∧
    (∃ P : (Fin L → Bool) ↪ {Q : ChainMatrix L // Sector (chainAlgebra L h) Q},
      Pairwise (fun ε δ => (P ε).val * (P δ).val = 0)) ∧
    (∀ P : ChainMatrix L, Sector (chainAlgebra L h) P → R.readout () L P ≤ 2 ^ L) ∧
    chainAlgebra L transformed = ⊤ ∧
    (∀ P : ChainMatrix L, ReducingProjector (chainAlgebra L transformed) P → P = 0 ∨ P = 1)

abbrev sourceScope := type_of% (@result)

private theorem shifted_fails : ¬ arena.Law shifted := by
  intro bad
  have hL : 2 ≤ (2 : ℕ) := le_rfl
  obtain ⟨_, _, _, _, _, ⟨P, _⟩, _, _, _⟩ := result hL
  let p := P (fun _ => false)
  obtain ⟨_, _, _, _, _, _, hrank, _, _⟩ := bad hL
  have hp := hrank p.val p.prop
  change p.val.rank + 2 ^ (2 : ℕ) + 1 ≤ 2 ^ (2 : ℕ) at hp
  omega

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, shifted, shifted_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ shifted_fails
  dependence := by
    intro i
    cases i
    refine ⟨(2 : ℕ), (0 : ChainMatrix 2), (1 : ChainMatrix 2), ?_⟩
    change (0 : ChainMatrix 2).rank ≠ (1 : ChainMatrix 2).rank
    rw [Matrix.rank_zero, Matrix.rank_one]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@result) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.SpinChains.MaitySimilarity.result.__information_unit
  realizationName := `Reg.D5.S3.Quantum.SpinChains.MaitySimilarity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature (fun _ _ P => P.rank) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.SpinChains.MaitySimilarity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.SpinChains.MaitySimilarity
