import D5.S3.Quantum.Foundation.RectangularSkewPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity

open _root_.D5.S3.Quantum.Foundation.RectangularSkewPurity
  (UnitFlat2 normalized_flat2_purity_sharp)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, Fintype ι

private abbrev State (p : Params.{u}) := Matrix (p.1 ⊕ p.1) (p.1 ⊕ p.1) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u} State (fun _ => ℝ)

private def read (p : Params.{u}) (B : State p) : ℝ :=
  let := p.2
  (B * B).trace

private def actual : Realization signature.{u} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [Nonempty ι],
    IsGreatest
      {p : ℝ | ∃ B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        B.PosSemidef ∧ UnitFlat2 B ∧ R.readout () ⟨ι, fi⟩ B = p}
      ((Fintype.card ι : ℝ)⁻¹ - (Fintype.card ι % 2 : ℕ) / (2 * (Fintype.card ι : ℝ)^2))

private abbrev Site := ULift.{u} (Fin 2)

private abbrev params : Params.{u} := ⟨Site.{u}, inferInstance⟩

private theorem rejects_zero : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, _, _, hzero⟩ := (h (ι := Site.{u})).1
  change (0 : ℝ) = (Fintype.card Site.{u} : ℝ)⁻¹ -
    (Fintype.card Site.{u} % 2 : ℕ) / (2 * (Fintype.card Site.{u} : ℝ)^2) at hzero
  norm_num [Site] at hzero

private def uniform : State params.{u} := (1/4 : ℝ) • 1

private theorem uniform_valid : uniform.{u}.PosSemidef ∧ UnitFlat2 uniform.{u} := by
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_⟩
  intro a b v
  let w := Sum.elim (a • v) (b • v)
  change w ⬝ᵥ (uniform *ᵥ w) = _
  have split : w ⬝ᵥ w = (a • v) ⬝ᵥ (a • v) + (b • v) ⬝ᵥ (b • v) := by
    simp [w, dotProduct, Fintype.sum_sum_type]
  rw [uniform, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, split]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
  norm_num [Site]
  ring

private theorem uniform_purity : (uniform.{u} * uniform.{u}).trace = 1/4 := by
  change (((1/4 : ℝ) • (1 : Matrix (Site.{u} ⊕ Site.{u}) (Site.{u} ⊕ Site.{u}) ℝ)) *
    ((1/4 : ℝ) • 1)).trace = 1/4
  norm_num [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_sum, Site]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  obtain ⟨B, hB, hFlat, hp⟩ := (normalized_flat2_purity_sharp (ι := Site.{u})).1
  have hp' : (B * B).trace = 1/2 := by
    change (B * B).trace = (Fintype.card Site.{u} : ℝ)⁻¹ -
      (Fintype.card Site.{u} % 2 : ℕ) / (2 * (Fintype.card Site.{u} : ℝ)^2) at hp
    simpa [Site] using hp
  have distinct : ∃ C D : State params.{u}, (C.PosSemidef ∧ UnitFlat2 C) ∧
      (D.PosSemidef ∧ UnitFlat2 D) ∧ (C * C).trace ≠ (D * D).trace := by
    refine ⟨uniform, B, uniform_valid, ⟨hB, hFlat⟩, ?_⟩
    rw [uniform_purity, hp']
    norm_num
  obtain ⟨C, D, _, _, h⟩ := distinct
  exact ⟨params.{u}, C, D, h⟩

def source : Registration arena.{u} (type_of% @normalized_flat2_purity_sharp.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_flat2_purity_sharp.{u}, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_flat2_purity_sharp.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RectangularSkewPurity.normalized_flat2_purity_sharp.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RectangularSkewPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity

namespace Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Rank

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.RectangularSkewPurity
  (UnitFlat2 normalized_flat2_purity_eq_iff_rank normalized_flat2_rank_minimum)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, Fintype ι
private abbrev State (p : Params.{u}) := Matrix (p.1 ⊕ p.1) (p.1 ⊕ p.1) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u} State (fun _ => ℕ)

private def observeRank (p : Params.{u}) (B : State p) : ℕ :=
  letI : Fintype p.1 := p.2
  B.rank

private def actual : Realization signature.{u} :=
  realize signature (fun _ => observeRank) (fun e => nomatch e)

private def constantZero : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev criterionArena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [Nonempty ι]
      (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (_hP : B.PosSemidef) (_hF : UnitFlat2 B),
    let rank := R.readout () ⟨ι, fi⟩
    Fintype.card ι + Fintype.card ι % 2 ≤ rank B ∧
      ((B*B).trace = (Fintype.card ι : ℝ)⁻¹ -
        (Fintype.card ι % 2 : ℕ) / (2 * (Fintype.card ι : ℝ)^2) ↔
          rank B = Fintype.card ι + Fintype.card ι % 2) ∧ B.trace = 1

abbrev minimumArena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [Nonempty ι],
    let rank := R.readout () ⟨ι, fi⟩
    IsLeast
      {r : ℕ | ∃ B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        B.PosSemidef ∧ UnitFlat2 B ∧ rank B = r}
      (Fintype.card ι + Fintype.card ι % 2)

private abbrev Two := ULift.{u} (Fin 2)
private abbrev exampleParams : Params.{u} := ⟨Two.{u}, inferInstance⟩
private abbrev ExampleState := State exampleParams.{u}

private def uniform : ExampleState.{u} := (1 / 4 : ℝ) • 1

private theorem uniform_psd : (uniform.{u}).PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num : 0 ≤ (1 / 4 : ℝ))

private theorem uniform_flat : UnitFlat2 uniform.{u} := by
  intro a b v
  let w := Sum.elim (a • v) (b • v)
  change w ⬝ᵥ (uniform *ᵥ w) =
    (2 * (Fintype.card Two.{u} : ℝ))⁻¹ * ((a^2+b^2) * (v ⬝ᵥ v))
  have hsplit : w ⬝ᵥ w = (a • v) ⬝ᵥ (a • v) + (b • v) ⬝ᵥ (b • v) := by
    simp [w, dotProduct, Fintype.sum_sum_type]
  have hw : w ⬝ᵥ w = (a^2+b^2) * (v ⬝ᵥ v) := by
    rw [hsplit]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  norm_num [uniform, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, hw, div_eq_mul_inv]

private theorem rank_uniform : uniform.{u}.rank = 4 := by
  unfold uniform
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (1 / 4 : ℝ) ≠ 0)),
    Matrix.rank_one]
  simp [Fintype.card_sum]

private theorem rejects_criterion : ¬ criterionArena.{u}.Law constantZero := by
  intro candidate
  have h := (candidate uniform.{u} uniform_psd uniform_flat).1
  change Fintype.card Two.{u} + Fintype.card Two.{u} % 2 ≤ 0 at h
  simp at h

private theorem rejects_minimum : ¬ minimumArena.{u}.Law constantZero := by
  intro candidate
  obtain ⟨_, _, _, h⟩ := (candidate (ι := Two.{u})).1
  change (0 : ℕ) = Fintype.card Two.{u} + Fintype.card Two.{u} % 2 at h
  simp at h

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  have attainable := (normalized_flat2_rank_minimum (ι := Two.{u})).1
  obtain ⟨B, _, _, hB⟩ := attainable
  have hsmall : B.rank = 2 := by simpa using hB
  refine ⟨exampleParams.{u}, uniform.{u}, B, ?_⟩
  change uniform.{u}.rank ≠ B.rank
  rw [rank_uniform, hsmall]
  decide

def criterionSource : Registration criterionArena.{u} (type_of% @normalized_flat2_purity_eq_iff_rank.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_flat2_purity_eq_iff_rank.{u}, constantZero, rejects_criterion⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    criterionArena.{u}.Law actual constantZero rejects_criterion
  dependence := dependence

def minimumSource : Registration minimumArena.{u} (type_of% @normalized_flat2_rank_minimum.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_flat2_rank_minimum.{u}, constantZero, rejects_minimum⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    minimumArena.{u}.Law actual constantZero rejects_minimum
  dependence := dependence

def criterionAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_flat2_purity_eq_iff_rank.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RectangularSkewPurity.normalized_flat2_purity_eq_iff_rank.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Rank.criterionSource
  realizationSource := none
  generated := false
  arena := .source ⟨criterionArena⟩
  objectArena := .source ⟨criterionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source criterionArena ⟨criterionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observeRank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RectangularSkewPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def minimumAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_flat2_rank_minimum.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RectangularSkewPurity.normalized_flat2_rank_minimum.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Rank.minimumSource
  realizationSource := none
  generated := false
  arena := .source ⟨minimumArena⟩
  objectArena := .source ⟨minimumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source minimumArena ⟨minimumSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => observeRank) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RectangularSkewPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms criterionSource
#print axioms minimumSource
#print axioms criterionAudit
#print axioms minimumAudit

end

end Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Rank

namespace Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Shape

open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.RectangularSkewPurity
  (Flat2 UnitFlat2 flat_psd_iff_skew_contraction normalized_flat2_iff_unique_skew_contraction)

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u

private abbrev Params := Σ ι : Type u, Σ _ : Fintype ι, DecidableEq ι
private abbrev Block (p : Params.{u}) := Matrix p.1 p.1 ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u} Block Block

private def defect (p : Params.{u}) (K : Block p) : Block p :=
  letI : Fintype p.1 := p.2.1
  letI : DecidableEq p.1 := p.2.2
  1 - Kᵀ * K

private def actual : Realization signature.{u} :=
  realize signature (fun _ => defect) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ =>
    letI : DecidableEq p.1 := p.2.2
    (-1 : Block p)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [eq : DecidableEq ι]
      (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ),
    C.PosSemidef ∧ Flat2 C ↔ ∃ K : Matrix ι ι ℝ,
      Kᵀ = -K ∧ (R.readout () ⟨ι, fi, eq⟩ K).PosSemidef ∧
      C = Matrix.fromBlocks 1 K Kᵀ 1

abbrev normalizedArena : Arena where
  signature := signature.{u}
  Law R := ∀ {ι : Type u} [fi : Fintype ι] [eq : DecidableEq ι] [Nonempty ι]
      (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ),
    let defect := R.readout () ⟨ι, fi, eq⟩
    let d := 2 * (Fintype.card ι : ℝ)
    B.PosSemidef ∧ UnitFlat2 B ↔ ∃! K : Matrix ι ι ℝ,
      Kᵀ = -K ∧ (defect K).PosSemidef ∧
      d • B = Matrix.fromBlocks 1 K Kᵀ 1 ∧ B.rank = Fintype.card ι + (defect K).rank

private abbrev Site := ULift.{u} (Fin 2)
private abbrev params : Params.{u} := ⟨Site.{u}, inferInstance, inferInstance⟩
private abbrev siteZero : Site.{u} := ⟨0⟩

private theorem neg_identity_not_psd :
    ¬ (-(1 : Matrix Site.{u} Site.{u} ℝ)).PosSemidef := by
  intro hnegative
  have hentry := hnegative.dotProduct_mulVec_nonneg (Pi.single siteZero.{u} (1 : ℝ))
  norm_num [Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, star_trivial] at hentry

private def uniformRaw : Matrix (Site.{u} ⊕ Site.{u}) (Site.{u} ⊕ Site.{u}) ℝ :=
  Matrix.fromBlocks 1 0 0 1

private theorem uniformRaw_valid : (uniformRaw.{u}).PosSemidef ∧ Flat2 uniformRaw.{u} :=
  (flat_psd_iff_skew_contraction uniformRaw.{u}).mpr
    ⟨0, by simp, by simp [Matrix.PosSemidef.one], rfl⟩

private theorem rejects_negative_identity : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, _, hnegative, _⟩ := (h uniformRaw.{u}).mp uniformRaw_valid
  exact neg_identity_not_psd hnegative

private theorem rejects_negative_normalized : ¬ normalizedArena.{u}.Law rejected := by
  intro h
  let B := (1 / 4 : ℝ) • uniformRaw.{u}
  have hP : B.PosSemidef := uniformRaw_valid.1.smul (by norm_num)
  have hF : UnitFlat2 B := by
    intro a b v
    dsimp only [B]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, uniformRaw_valid.2 a b v]
    norm_num [Site]
  obtain ⟨_, hnegative, _⟩ := (h B).mp ⟨hP,hF⟩
  exact neg_identity_not_psd hnegative.2.1

private def rotation : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

private abbrev coordinates : Site.{u} ≃ Fin 2 := Equiv.ulift

private def turned : Block params.{u} := rotation.submatrix coordinates coordinates

private theorem turned_skew : turned.{u}ᵀ = -turned.{u} := by
  have h : rotationᵀ = -rotation := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation]
  ext i j
  exact congr_fun (congr_fun h (coordinates i)) (coordinates j)

private theorem turned_gram : turned.{u}ᵀ * turned.{u} = 1 := by
  have h : rotationᵀ * rotation = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  change rotationᵀ.submatrix coordinates coordinates *
    rotation.submatrix coordinates coordinates = _
  rw [Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro _
  let legal (K : Block params.{u}) :=
    Kᵀ = -K ∧ ((1 : Block params.{u}) - Kᵀ * K).PosSemidef
  have distinct : ∃ K L : Block params.{u}, legal K ∧ legal L ∧
      defect params.{u} K ≠ defect params.{u} L := by
    refine ⟨0, turned.{u}, ?_, ?_, ?_⟩
    · simp [legal, Matrix.PosSemidef.one]
    · exact ⟨turned_skew, by rw [turned_gram, sub_self]; exact Matrix.PosSemidef.zero⟩
    · intro h
      change (1 : Block params.{u}) - (0 : Block params.{u})ᵀ * 0 =
        1 - turned.{u}ᵀ * turned.{u} at h
      rw [turned_gram] at h
      have he : (1 : Matrix Site.{u} Site.{u} ℝ) = 0 := by
        simpa only [Matrix.transpose_zero, Matrix.zero_mul, sub_zero, sub_self] using h
      have bad := congr_fun (congr_fun he siteZero.{u}) siteZero.{u}
      norm_num [Matrix.one_apply] at bad
  obtain ⟨K, L, _, _, h⟩ := distinct
  exact ⟨params.{u}, K, L, h⟩

def source : Registration arena.{u} (type_of% @flat_psd_iff_skew_contraction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@flat_psd_iff_skew_contraction.{u}, rejected, rejects_negative_identity⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u}.Law actual rejected rejects_negative_identity
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@flat_psd_iff_skew_contraction.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RectangularSkewPurity.flat_psd_iff_skew_contraction.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Shape.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => defect) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RectangularSkewPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def normalizedSource : Registration normalizedArena.{u} (type_of% @normalized_flat2_iff_unique_skew_contraction.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_flat2_iff_unique_skew_contraction.{u}, rejected, rejects_negative_normalized⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    normalizedArena.{u}.Law actual rejected rejects_negative_normalized
  dependence := dependence

def normalizedAudit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_flat2_iff_unique_skew_contraction.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RectangularSkewPurity.normalized_flat2_iff_unique_skew_contraction.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Shape.normalizedSource
  realizationSource := none
  generated := false
  arena := .source ⟨normalizedArena.{u}⟩
  objectArena := .source ⟨normalizedArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normalizedArena.{u} ⟨normalizedSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => defect) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RectangularSkewPurity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit
#print axioms normalizedSource
#print axioms normalizedAudit

end
end Reg.D5.S3.Quantum.Foundation.RectangularSkewPurity.Shape
