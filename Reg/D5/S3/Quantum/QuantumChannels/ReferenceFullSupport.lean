import D5.S3.Quantum.QuantumChannels.ReferenceFullSupport
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker
open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open _root_.D5.S3.Quantum.QuantumChannels.ReferenceFullSupport

namespace Reg.D5.S3.Quantum.QuantumChannels.ReferenceFullSupport

open private projector ket0 ket1 plusProbe minusProbe block
  trace_wrong_sign_eq_sum amp0 amp1 ampX from
  D5.S3.Quantum.QuantumChannels.ReferenceFullSupport

-- Source coordinates are a, b, κ, and σ. The selector captures the dictionaries in lexical order.
set_option linter.checkUnivs false in
private abbrev Params.{u,v,w} :=
  Σ a : Type u, Σ b : Type v, Σ κ : Type w, Σ _ : Fintype a, Σ _ : DecidableEq a,
    Σ _ : Fintype b, Σ _ : DecidableEq b, Σ _ : Fintype κ, Matrix a a ℂ

set_option linter.checkUnivs false in
private abbrev signature.{u,v,w} :
    Signature.{max (u + 1) (v + 1) (w + 1), max u v w, 0, 0, 0} where
  Params := Params.{u,v,w}
  State p := p.2.2.1 → Matrix (p.2.1 × Fin 2) (p.1 × Fin 2) ℂ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual.{u,v,w} : Realization signature.{u,v,w} :=
  realize signature (fun _ (p : Params) K =>
    @threeWrongSignWeights p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 K p.2.2.2.2.2.2.2.2)
    (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena.{u,v,w} : Arena where
  signature := signature.{u,v,w}
  Law R := ∀ {a : Type u} {b : Type v} {κ : Type w}
    [fa : Fintype a] [da : DecidableEq a] [fb : Fintype b] [db : DecidableEq b] [fk : Fintype κ]
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ) {σ : Matrix a a ℂ} (_ : σ.PosDef),
    R.readout () ⟨a, b, κ, fa, da, fb, db, fk, σ⟩ K = 0 →
    ∃ A : κ → Matrix b a ℂ,
      MatrixMap.of_kraus K K =
        MatrixMap.kron (MatrixMap.of_kraus A A) (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ) ∧
      (MatrixMap.of_kraus A A).IsCompletelyPositive ∧
      ((∀ Z, Z.PosSemidef → (MatrixMap.of_kraus K K Z).trace.re ≤ Z.trace.re) →
        ∀ X, X.PosSemidef → (MatrixMap.of_kraus A A X).trace.re ≤ X.trace.re)

private abbrev sourceStatement.{u,v,w} : Prop :=
  type_of% (@reference_factorization_of_zero_wrong_sign.{u,v,w})

private theorem actualBridge.{u,v,w} :
    sourceStatement.{u,v,w} ↔ arena.{u,v,w}.Law actual := Iff.rfl

open Complex (normSq)

private abbrev ST := Fin 2 × Fin 2
private abbrev STR := ST × Fin 2

/-- The diagonal on the declared STR coordinate order, with R the least-significant bit. -/
private def transport (flips : ST → Prop) [DecidablePred flips] (c : ℂ) :
    Unit → Matrix STR STR ℂ :=
  fun _ => diagonal fun x => if flips x.1 ∧ x.2 = 1 then -c else c

private def identity : Unit → Matrix STR STR ℂ := transport (fun _ => False) 1

private def czTR : Unit → Matrix STR STR ℂ := transport (fun i => i.2 = 1) 1

private def mixedST : Matrix ST ST ℂ :=
  diagonal (fun _ => (((1 / 4 : ℝ) : ℂ)))

private def fixed00Base : Matrix ST ST ℂ :=
  diagonal fun i => (if i = (0, 0) then (1 : ℝ) else 0 : ℝ)

private theorem transport_block (flips : ST → Prop) [DecidablePred flips]
    (c : ℂ) (j : Unit) (i o : ST) :
    block (transport flips c j) i o =
      if o = i then !![c, 0; 0, if flips i then -c else c] else 0 := by
  by_cases h : o = i
  · subst o
    ext u v
    fin_cases u <;> fin_cases v <;> simp [block, transport]
  · ext u v
    simp [block, transport, h]

private theorem diagonal_readouts (flips : ST → Prop) [DecidablePred flips]
    (c : ℂ) (p : ST → ℝ) :
    let e (v w : Fin 2 → ℂ) :=
      (trace (((1 : Matrix ST ST ℂ) ⊗ₖ projector w) * MatrixMap.of_kraus
        (transport flips c) (transport flips c) (diagonal (fun i => (p i : ℂ)) ⊗ₖ projector v))).re
    e ket0 ket1 = 0 ∧ e ket1 ket0 = 0 ∧
      e plusProbe minusProbe = ∑ i : ST, if flips i then p i * normSq c else 0 := by
  dsimp only
  simp only [trace_wrong_sign_eq_sum, Fintype.sum_unique, amp0, amp1, ampX, transport_block]
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro o _
    by_cases h : o = i <;> simp [h]
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro o _
    by_cases h : o = i <;> simp [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · by_cases h : flips i
    · simp [h]
    · simp [h]
  · intro o _ h
    simp [h]
  · simp

private theorem transport_wrongSignWeights (flips : ST → Prop) [DecidablePred flips]
    (c : ℂ) (p : ST → ℝ) :
    threeWrongSignWeights (transport flips c) (diagonal (fun i => (p i : ℂ))) =
      ∑ i : ST, if flips i then p i * normSq c else 0 := by
  obtain ⟨h0, h1, hPlus⟩ := diagonal_readouts flips c p
  unfold threeWrongSignWeights
  dsimp only at h0 h1 hPlus ⊢
  rw [h0, h1, hPlus, add_zero, zero_add]

private theorem identity_readout : threeWrongSignWeights identity mixedST = 0 := by
  rw [identity, mixedST, transport_wrongSignWeights]
  simp

private theorem czTR_weight (c : ℂ) :
    threeWrongSignWeights (transport (fun i => i.2 = 1) c) mixedST = normSq c / 2 := by
  rw [mixedST, transport_wrongSignWeights, Fintype.sum_prod_type]
  simp
  ring

private theorem czTR_fixed00_readout : threeWrongSignWeights czTR fixed00Base = 0 := by
  rw [czTR, fixed00Base, transport_wrongSignWeights, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]

private theorem trace_submatrix_equiv {a a' : Type*} [Fintype a] [Fintype a']
    (e : a' ≃ a) (M : Matrix a a ℂ) :
    (M.submatrix e e).trace = M.trace :=
  e.sum_comp (fun i => M i i)

private theorem of_kraus_submatrix_equiv
    {a b κ a' b' κ' : Type*} [Fintype a] [Fintype a']
    [Fintype κ] [Fintype κ'] (eIn : a' ≃ a) (eOut : b' ≃ b) (eK : κ' ≃ κ)
    (K : κ → Matrix b a ℂ) (X : Matrix a a ℂ) :
    let L := fun j => (K (eK j)).submatrix eOut eIn
    MatrixMap.of_kraus L L (X.submatrix eIn eIn) =
      (MatrixMap.of_kraus K K X).submatrix eOut eOut := by
  dsimp only
  simp only [MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  ext i j
  simp only [Matrix.sum_apply, Matrix.submatrix_apply]
  exact eK.sum_comp (fun k => (K k * X * (K k).conjTranspose) (eOut i) (eOut j))

/-- Pull back the spectator coordinates and the Kraus labels along independent equivalences. -/
private theorem threeWrongSignWeights_reindex
    {a b κ a' b' κ' : Type*}
    [Fintype a] [Fintype b] [Fintype κ] [DecidableEq a] [DecidableEq b]
    [Fintype a'] [Fintype b'] [Fintype κ'] [DecidableEq a'] [DecidableEq b']
    (eIn : a' ≃ a) (eOut : b' ≃ b) (eK : κ' ≃ κ)
    (K : κ → Matrix (b × Fin 2) (a × Fin 2) ℂ) (σ : Matrix a a ℂ) :
    threeWrongSignWeights
      (fun j => (K (eK j)).submatrix (eOut.prodCongr (Equiv.refl _))
        (eIn.prodCongr (Equiv.refl _))) (σ.submatrix eIn eIn) =
      threeWrongSignWeights K σ := by
  let ei := eIn.prodCongr (Equiv.refl (Fin 2))
  let eo := eOut.prodCongr (Equiv.refl (Fin 2))
  let L := fun j => (K (eK j)).submatrix eo ei
  have h (v w : Fin 2 → ℂ) :
      (trace (((1 : Matrix b' b' ℂ) ⊗ₖ projector w) * MatrixMap.of_kraus L L
        (σ.submatrix eIn eIn ⊗ₖ projector v))).re =
      (trace (((1 : Matrix b b ℂ) ⊗ₖ projector w) * MatrixMap.of_kraus K K
        (σ ⊗ₖ projector v))).re := by
    have hin : σ.submatrix eIn eIn ⊗ₖ projector v = (σ ⊗ₖ projector v).submatrix ei ei :=
      rfl
    have hout : (1 : Matrix b' b' ℂ) ⊗ₖ projector w =
        ((1 : Matrix b b ℂ) ⊗ₖ projector w).submatrix eo eo := by
      rw [← Matrix.submatrix_one_equiv (α := ℂ) eOut]
      rfl
    rw [hin, hout, of_kraus_submatrix_equiv ei eo eK K, Matrix.submatrix_mul_equiv,
      trace_submatrix_equiv]
  unfold threeWrongSignWeights
  dsimp only
  rw [h ket0 ket1, h ket1 ket0, h plusProbe minusProbe]

-- The two spectator copies and the Kraus label are lifted independently.
private abbrev Spectator.{u} := ULift.{u} ST
private abbrev Singleton.{w} := ULift.{w} Unit

private abbrev liftedTransport.{u,v,w} (K : Unit → Matrix STR STR ℂ) :
    Singleton.{w} → Matrix (Spectator.{v} × Fin 2) (Spectator.{u} × Fin 2) ℂ :=
  fun j => (K (Equiv.ulift j)).submatrix (Equiv.ulift.prodCongr (Equiv.refl _))
    (Equiv.ulift.prodCongr (Equiv.refl _))

private def uniformST.{u} : Matrix (Spectator.{u}) (Spectator.{u}) ℂ :=
  mixedST.submatrix Equiv.ulift Equiv.ulift

private theorem uniformST_posDef.{u} : (uniformST.{u}).PosDef := by
  rw [uniformST, mixedST, Matrix.submatrix_diagonal_equiv, Matrix.posDef_diagonal_iff]
  intro i
  norm_num

private def fixed00.{u} : Matrix (Spectator.{u}) (Spectator.{u}) ℂ :=
  fixed00Base.submatrix Equiv.ulift Equiv.ulift

private abbrev replay.{u,v,w} : Params.{u,v,w} :=
  ⟨Spectator.{u}, Spectator.{v}, Singleton.{w}, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, uniformST.{u}⟩

private def identityTransport.{u,v,w} : signature.{u,v,w}.State replay :=
  liftedTransport identity

private def controlledPhase.{u,v,w} : signature.{u,v,w}.State replay :=
  liftedTransport czTR

private def selectedPhase.{u,v,w} (c : ℂ) : signature.{u,v,w}.State replay :=
  liftedTransport (transport (fun i => i.2 = 1) c)

private theorem identityUniform.{u,v,w} :
    threeWrongSignWeights identityTransport.{u,v,w} uniformST = 0 :=
  (threeWrongSignWeights_reindex Equiv.ulift.{u} Equiv.ulift.{v} Equiv.ulift.{w}
    identity mixedST).trans identity_readout

private theorem selectedPhaseWeight.{u,v,w} (c : ℂ) :
    threeWrongSignWeights (selectedPhase.{u,v,w} c) uniformST = normSq c / 2 :=
  (threeWrongSignWeights_reindex Equiv.ulift.{u} Equiv.ulift.{v} Equiv.ulift.{w}
    (transport (fun i => i.2 = 1) c) mixedST).trans (czTR_weight c)

/-- Absolute wrong weights for the Bell record and for its joint event with the AB click. -/
private theorem selectedCalibrationWeights.{u,v,w} :
    threeWrongSignWeights (selectedPhase.{u,v,w} (1 / 2)) uniformST = 1 / 8 ∧
    threeWrongSignWeights
      (selectedPhase.{u,v,w} (Real.sqrt (361 / 2600 : ℝ) : ℂ)) uniformST = 361 / 5200 := by
  constructor
  · have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [selectedPhaseWeight, hc, Complex.normSq_ofReal]
    norm_num
  · rw [selectedPhaseWeight, Complex.normSq_ofReal,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 361 / 2600)]
    norm_num

private theorem czFixed00.{u,v,w} :
    threeWrongSignWeights controlledPhase.{u,v,w} fixed00 = 0 :=
  (threeWrongSignWeights_reindex Equiv.ulift.{u} Equiv.ulift.{v} Equiv.ulift.{w}
    czTR fixed00Base).trans czTR_fixed00_readout

private def rejected.{u,v,w} : Realization signature.{u,v,w} := by
  classical
  exact realize signature
    (fun role p K => if h : p = replay then threeWrongSignWeights (h ▸ K) fixed00
      else actual.readout role p K)
    (fun e => nomatch e)

/-- The CZ replay cannot factor as a spectator map tensored with the reference identity. -/
private theorem controlledPhase_ne_kron_id.{u,v,w}
    (f : MatrixMap (Spectator.{u}) (Spectator.{v}) ℂ) :
    MatrixMap.of_kraus controlledPhase.{u,v,w} controlledPhase.{u,v,w} ≠
      MatrixMap.kron f (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ) := by
  let input : Spectator.{u} := ⟨(0, 1)⟩
  let output : Spectator.{v} := ⟨(0, 1)⟩
  let matrixUnit (r : Fin 2) : Matrix (Spectator.{u} × Fin 2) (Spectator.{u} × Fin 2) ℂ :=
    Matrix.single (input, 0) (input, r) 1
  have kronEntry (r : Fin 2) :
      MatrixMap.kron f (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ)
        (matrixUnit r) (output, 0) (output, r) =
      f (Matrix.single input input 1) output output := by
    rw [MatrixMap.kron_def]
    simp [matrixUnit, Matrix.single, Prod.mk.injEq, ite_and, mul_ite]
  have czEntry (r : Fin 2) :
      MatrixMap.of_kraus controlledPhase.{u,v,w} controlledPhase.{u,v,w}
        (matrixUnit r) (output, 0) (output, r) =
      star (if r = 1 then -1 else (1 : ℂ)) := by
    let gate : Matrix (Spectator.{v} × Fin 2) (Spectator.{u} × Fin 2) ℂ :=
      controlledPhase.{u,v,w} default
    simp only [MatrixMap.of_kraus, Fintype.sum_unique, LinearMap.coe_mk, AddHom.coe_mk]
    change (gate * matrixUnit r * gate.conjTranspose)
      (output, 0) (output, r) = _
    dsimp only [matrixUnit]
    rw [Matrix.mul_apply, Finset.sum_eq_single (input, r)]
    · rw [Matrix.mul_single_apply_same]
      simp [gate, controlledPhase, liftedTransport, czTR, transport, input, output,
        Matrix.conjTranspose_apply]
    · intro i _ hi
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi, zero_mul]
    · simp
  -- The reference identity gives the same spectator coefficient for both matrix units.
  intro h
  have entry (r : Fin 2) := congrArg
    (fun k : MatrixMap (Spectator.{u} × Fin 2) (Spectator.{v} × Fin 2) ℂ =>
      k (matrixUnit r) (output, 0) (output, r)) h
  have hzero := entry 0
  have hone := entry 1
  rw [czEntry, kronEntry] at hzero hone
  have impossible := hzero.trans hone.symm
  norm_num at impossible

private theorem czNonfactor.{u,v,w} :
    ¬ ∃ A : Singleton.{w} → Matrix (Spectator.{v}) (Spectator.{u}) ℂ,
      MatrixMap.of_kraus controlledPhase.{u,v,w} controlledPhase.{u,v,w} =
        MatrixMap.kron (MatrixMap.of_kraus A A) (LinearMap.id : MatrixMap (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨A, h⟩
  exact controlledPhase_ne_kron_id (MatrixMap.of_kraus A A) h

private theorem rejectedFails.{u,v,w} :
    ¬ arena.{u,v,w}.Law rejected := by
  intro law
  have loss : rejected.readout () replay controlledPhase.{u,v,w} = 0 := by
    classical
    simpa [rejected, realize] using czFixed00.{u,v,w}
  obtain ⟨A, hmap, _, _⟩ := law controlledPhase.{u,v,w} uniformST_posDef loss
  exact czNonfactor.{u,v,w} ⟨A, hmap⟩

private theorem dependence.{u,v,w} :
    ObservationalDependence signature.{u,v,w} actual := by
  rintro ⟨⟩
  refine ⟨replay, identityTransport, selectedPhase (1 / 2), ?_⟩
  change threeWrongSignWeights identityTransport.{u,v,w} uniformST ≠
    threeWrongSignWeights (selectedPhase.{u,v,w} (1 / 2)) uniformST
  rw [identityUniform.{u,v,w}, selectedCalibrationWeights.{u,v,w}.1]
  norm_num

/-- The actual full-support readout and the fixed-preparation intervention. -/
def readoutEvidence.{u,v,w} :
    Registration arena.{u,v,w} sourceStatement.{u,v,w} where
  actual := actual
  bridge := actualBridge
  variation := ⟨actualBridge.mp (@reference_factorization_of_zero_wrong_sign), rejected,
    rejectedFails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, ?_, rejectedFails⟩
      · intro other h
        exact (h (Subsingleton.elim other role)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

/-- The enrolled contract for the three wrong-sign weights. -/
def readoutAudit.{u,v,w} :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reference_factorization_of_zero_wrong_sign.{u,v,w})
      (Realization signature.{u,v,w}) Unit Unit where
  unitName := Lean.Name.str ``reference_factorization_of_zero_wrong_sign "__information_unit"
  realizationName := ``readoutEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨readoutEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ (p : Params) K =>
    @threeWrongSignWeights p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.2.1 K p.2.2.2.2.2.2.2.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.ReferenceFullSupport
    definition := none
    coordinates := #[0, 1, 2, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.QuantumChannels.ReferenceFullSupport
