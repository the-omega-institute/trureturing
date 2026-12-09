import D5.S3.Quantum.Foundation.RealProductBlockPurity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.Normalized

open _root_.D5.S3.Quantum.Foundation.RealProductBlockPurity (normalized_purity_bound_and_rank)
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector normalized_gram_density_iff)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- The source permits two independent universes for its two factors.
set_option linter.checkUnivs false

noncomputable section

universe u v

inductive Reading
  | purity | rank
  deriving DecidableEq

instance : Fintype Reading :=
  ⟨⟨[Reading.purity, Reading.rank], by decide⟩, fun r => by cases r <;> decide⟩

instance : Nonempty Reading := ⟨.purity⟩

private abbrev Params := Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Fintype n

private abbrev State (p : Params.{u,v}) :=
  Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ

private abbrev Output : Reading → Type
  | .purity => ℝ
  | .rank => ℕ

private abbrev signature : Signature where
  Params := Params.{u,v}
  State := State
  Role := Reading
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output r _ := Output r
  Anchor := Empty
  finiteAnchor := inferInstance

private def read (r : Reading) (p : Params.{u,v}) (B : State p) : Output r :=
  let := p.2.2.1
  let := p.2.2.2
  match r with
  | .purity => (B * B).trace
  | .rank => B.rank

private def actual : Realization signature.{u,v} :=
  realize signature read (fun e => nomatch e)

private def changed (r : Reading) : Output r :=
  match r with
  | .purity => 2
  | .rank => 0

private def intervention (selected : Reading) : Realization signature.{u,v} :=
  realize signature (fun r p B => if r = selected then changed r else read r p B)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
    [fm : Fintype m] [fn : Fintype n] [Nonempty m] [Nonempty n]
    (B : Matrix (m × n) (m × n) ℝ) (_hB : B.PosSemidef)
    (_hflat : ∀ (u : m → ℝ) (v : n → ℝ),
      let w := productVector u v
      w ⬝ᵥ (B *ᵥ w) = (Fintype.card (m × n) : ℝ)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))),
    letI : DecidableEq m := Classical.decEq m
    letI : DecidableEq n := Classical.decEq n
    let purity := R.readout .purity ⟨m, n, fm, fn⟩ B
    let rank := R.readout .rank ⟨m, n, fm, fn⟩ B
    let operatorDefect := (Fintype.card n : ℝ)⁻¹ • (1 : Matrix (m × n) (m × n) ℝ) - B
    purity ≤ (Fintype.card n : ℝ)⁻¹ ∧
      (purity = (Fintype.card n : ℝ)⁻¹ ↔ rank = Fintype.card n) ∧
      operatorDefect.PosSemidef ∧ Fintype.card n ≤ rank

private abbrev LeftSite := ULift.{u} (Fin 2)
private abbrev RightSite := ULift.{v} (Fin 2)
private abbrev PairSite := LeftSite.{u} × RightSite.{v}
private abbrev pairParams : Params.{u,v} := ⟨LeftSite.{u}, RightSite.{v}, inferInstance, inferInstance⟩

private theorem sum_site (f : ULift.{u} (Fin 2) → ℝ) : ∑ a, f a = f ⟨0⟩ + f ⟨1⟩ := by
  rw [← (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).symm.sum_comp f, Fin.sum_univ_two]
  rfl

private def gram : Matrix (Fin 2) PairSite.{u,v} ℝ := fun k (a,b) =>
  if k = 0 then
    if a.down = b.down then (if a.down = 0 then 1 else -1) else 0
  else if a.down = b.down then 0 else 1

private theorem gram_norm (x : LeftSite.{u} → ℝ) (y : RightSite.{v} → ℝ) :
    (gram *ᵥ productVector x y) ⬝ᵥ (gram *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type,
    Fin.sum_univ_two, sum_site]
  norm_num [gram]
  ring

private theorem gram_rank : (gram.{u,v}).rank = 2 := by
  have h : gram.{u,v} * (gram.{u,v})ᵀ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, sum_site,
        gram, Matrix.one_apply, Matrix.smul_apply]
  rw [← Matrix.rank_self_mul_transpose gram.{u,v}, h,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    Matrix.rank_one]
  rfl

private def endpoint : State pairParams.{u,v} := (1/4 : ℝ) • (gramᵀ * gram)

private def uniform : State pairParams.{u,v} := (1/4 : ℝ) • 1

private theorem endpoint_valid :
    endpoint.{u,v}.PosSemidef ∧ endpoint.{u,v}.rank = 2 ∧
      ∀ x y, productVector x y ⬝ᵥ (endpoint.{u,v} *ᵥ productVector x y) =
        (Fintype.card PairSite.{u,v} : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  obtain ⟨hp, _, hr, hf⟩ := (normalized_gram_density_iff gram.{u,v}).2 gram_norm
  have hs : (Fintype.card PairSite.{u,v} : ℝ)⁻¹ = 1/4 := by
    norm_num [PairSite, LeftSite, RightSite, Fintype.card_prod]
  rw [hs] at hp hr hf
  exact ⟨hp, hr.trans gram_rank, by rw [hs]; exact hf⟩

private theorem uniform_valid :
    uniform.{u,v}.PosSemidef ∧ uniform.{u,v}.rank = 4 ∧
      ∀ x y, productVector x y ⬝ᵥ (uniform.{u,v} *ᵥ productVector x y) =
        (Fintype.card PairSite.{u,v} : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  have hs : (Fintype.card PairSite.{u,v} : ℝ)⁻¹ = 1/4 := by
    norm_num [PairSite, LeftSite, RightSite, Fintype.card_prod]
  refine ⟨Matrix.PosSemidef.one.smul (by norm_num), ?_, fun x y => ?_⟩
  · rw [uniform, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (by norm_num)), Matrix.rank_one]
    simp [LeftSite, RightSite, Fintype.card_prod]
  · rw [uniform, hs, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, productVector, Fintype.sum_prod_type, sum_site]
    ring

private theorem endpoint_purity : (endpoint.{u,v} * endpoint.{u,v}).trace = 1/2 := by
  have h := (normalized_purity_bound_and_rank endpoint.{u,v}
    endpoint_valid.1 endpoint_valid.2.2).2.1.mpr
  have hr : endpoint.{u,v}.rank = Fintype.card RightSite.{v} := by
    simpa [RightSite] using endpoint_valid.2.1
  simpa [RightSite] using h hr

private theorem uniform_purity : (uniform.{u,v} * uniform.{u,v}).trace = 1/4 := by
  change (((1/4 : ℝ) • (1 : Matrix PairSite.{u,v} PairSite.{u,v} ℝ)) *
    ((1/4 : ℝ) • (1 : Matrix PairSite.{u,v} PairSite.{u,v} ℝ))).trace = 1/4
  norm_num [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_one, PairSite, LeftSite, RightSite, Fintype.card_prod]

private theorem rejects_intervention (r : Reading) : ¬ arena.{u,v}.Law (intervention r) := by
  intro h
  have hp := h endpoint.{u,v} endpoint_valid.1 endpoint_valid.2.2
  cases r
  · have hbad := hp.1
    change (2 : ℝ) ≤ (Fintype.card RightSite.{v} : ℝ)⁻¹ at hbad
    norm_num [RightSite] at hbad
  · have hbad : (0 : ℕ) = Fintype.card RightSite.{v} := hp.2.1.mp (by
      change (endpoint.{u,v} * endpoint.{u,v}).trace = (Fintype.card RightSite.{v} : ℝ)⁻¹
      simpa [RightSite] using endpoint_purity.{u,v})
    norm_num [RightSite] at hbad

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro r
  refine ⟨pairParams.{u,v}, uniform.{u,v}, endpoint.{u,v}, ?_⟩
  cases r
  · change (uniform.{u,v} * uniform.{u,v}).trace ≠ (endpoint.{u,v} * endpoint.{u,v}).trace
    norm_num [uniform_purity, endpoint_purity]
  · change uniform.{u,v}.rank ≠ endpoint.{u,v}.rank
    norm_num [uniform_valid.2.1, endpoint_valid.2.1]

def source : Registration arena.{u,v} (type_of% @normalized_purity_bound_and_rank.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@normalized_purity_bound_and_rank.{u,v}, intervention .purity, rejects_intervention .purity⟩
  sensitivity := by
    constructor
    · intro r
      refine ⟨intervention r, ?_, rfl, rejects_intervention r⟩
      intro j hj
      funext p B
      change read j p B = (if j = r then changed j else read j p B)
      rw [ite_eq_right hj]
    · intro e
      exact nomatch e
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@normalized_purity_bound_and_rank.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RealProductBlockPurity.normalized_purity_bound_and_rank.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.Normalized.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature read (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RealProductBlockPurity
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"],
        stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false },
      { path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"],
        stateBinder := 6, functionOperand := false, stateOperand := none, booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.Normalized

namespace Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.BlockDefect

open _root_.D5.S3.Quantum.Foundation.RealProductBlockPurity (block block_defect_psd)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- The source permits independent universes for the two indices.
set_option linter.checkUnivs false

noncomputable section

universe u v

private abbrev Params :=
  Σ m : Type u, Σ n : Type v, Σ _ : Fintype n, Σ _ : DecidableEq n, Σ _ : m, m

private abbrev State (p : Params.{u,v}) :=
  Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ

private abbrev Defect (p : Params.{u,v}) := Matrix p.2.1 p.2.1 ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v} State Defect

private def read (p : Params.{u,v}) (C : State p) : Defect p :=
  let ⟨_, _, fn, dec, i, j⟩ := p
  let := fn
  let := dec
  1 - (block C i j)ᵀ * block C i j

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ ⟨_, _, _, dec, _, _⟩ _ =>
    let := dec
    (-1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v} [fn : Fintype n] [dec : DecidableEq n]
      {C : Matrix (m × n) (m × n) ℝ} (_hC : C.PosSemidef)
      (i j : m) (_hii : block C i i = 1) (_hjj : block C j j = 1),
    let defect := R.readout () ⟨m, n, fn, dec, i, j⟩
    (defect C).PosSemidef

private abbrev Rows := ULift.{u} (Fin 2)
private abbrev Col := ULift.{v} Unit
private abbrev Concrete := Matrix (Rows.{u} × Col.{v}) (Rows.{u} × Col.{v}) ℝ
private abbrev params : Params.{u,v} :=
  ⟨Rows.{u}, Col.{v}, inferInstance, inferInstance, ⟨0⟩, ⟨1⟩⟩

private theorem id_diagonal (i : Rows.{u}) :
    block (1 : Concrete.{u,v}) i i = 1 := by
  ext a b
  simp [block, Matrix.one_apply]

private def factor : Matrix Unit (Rows.{u} × Col.{v}) ℝ := fun _ _ => 1

private def ones : Concrete.{u,v} := (factor.{u,v})ᵀ * factor.{u,v}

private theorem ones_psd : (ones.{u,v}).PosSemidef := by
  simpa only [ones, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self factor.{u,v}

private theorem ones_block (i j : Rows.{u}) :
    block ones.{u,v} i j = (1 : Matrix Col.{v} Col.{v} ℝ) := by
  ext a b
  have heq : a = b := Subsingleton.elim a b
  subst b
  simp [block, ones, factor, Matrix.mul_apply]

private theorem rejects_negative : ¬ arena.{u,v}.Law rejected := by
  intro h
  have hd := h (C := (1 : Concrete.{u,v})) Matrix.PosSemidef.one ⟨0⟩ ⟨1⟩
    (id_diagonal ⟨0⟩) (id_diagonal ⟨1⟩)
  change (-1 : Matrix Col.{v} Col.{v} ℝ).PosSemidef at hd
  have hn := hd.diag_nonneg (i := (⟨()⟩ : Col.{v}))
  norm_num at hn

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  refine ⟨params.{u,v}, 1, ones.{u,v}, ?_⟩
  have hzero : block (1 : Concrete.{u,v}) (⟨0⟩ : Rows.{u}) ⟨1⟩ = 0 := by
    ext a b
    have h : (⟨0⟩ : Rows.{u}) ≠ ⟨1⟩ := by decide
    simp [block, h]
  change (1 : Matrix Col.{v} Col.{v} ℝ) -
    (block (1 : Concrete.{u,v}) (⟨0⟩ : Rows.{u}) ⟨1⟩)ᵀ *
      block (1 : Concrete.{u,v}) (⟨0⟩ : Rows.{u}) ⟨1⟩ ≠
    1 - (block ones.{u,v} (⟨0⟩ : Rows.{u}) ⟨1⟩)ᵀ *
      block ones.{u,v} (⟨0⟩ : Rows.{u}) ⟨1⟩
  rw [hzero, ones_block]
  simp

def source : Registration arena.{u,v} (type_of% @block_defect_psd.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@block_defect_psd.{u,v}, rejected, rejects_negative⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual rejected rejects_negative
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@block_defect_psd.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RealProductBlockPurity.block_defect_psd.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.BlockDefect.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RealProductBlockPurity
    definition := none
    coordinates := #[0, 1, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.BlockDefect

namespace Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.NormComposition

open _root_.D5.S3.Quantum.Foundation.RealProductBlockPurity (purity_cap_attained_iff_norm_composition)
open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- The two factors of the source live in independent universes.
set_option linter.checkUnivs false

noncomputable section

universe u v

private abbrev Params := Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Fintype n

private abbrev State (p : Params.{u,v}) :=
  Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v} State (fun _ => ℝ)

private def read (p : Params.{u,v}) (B : State p) : ℝ :=
  let := p.2.2.1
  let := p.2.2.2
  (B * B).trace

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v}
      [fm : Fintype m] [fn : Fintype n] [Nonempty m] [Nonempty n],
    (∃ B : Matrix (m × n) (m × n) ℝ, B.PosSemidef ∧
      (∀ (u : m → ℝ) (v : n → ℝ), let w := productVector u v
        w ⬝ᵥ (B *ᵥ w) = (Fintype.card (m × n) : ℝ)⁻¹ * ((u ⬝ᵥ u) * (v ⬝ᵥ v))) ∧
      R.readout () ⟨m, n, fm, fn⟩ B = (Fintype.card n : ℝ)⁻¹) ↔
    ∃ G : Matrix (Fin (Fintype.card n)) (m × n) ℝ,
      ∀ (u : m → ℝ) (v : n → ℝ),
        (G *ᵥ productVector u v) ⬝ᵥ (G *ᵥ productVector u v) = (u ⬝ᵥ u) * (v ⬝ᵥ v)

private theorem rejects_zero : ¬ arena.{u,v}.Law rejected := by
  intro h
  have hOne := @h (ULift.{u} Unit) (ULift.{v} Unit)
    inferInstance inferInstance inferInstance inferInstance
  have hNorm :
      ∃ G : Matrix (Fin (Fintype.card (ULift.{v} Unit))) (ULift.{u} Unit × ULift.{v} Unit) ℝ,
        ∀ (x : ULift.{u} Unit → ℝ) (y : ULift.{v} Unit → ℝ),
          (G *ᵥ productVector x y) ⬝ᵥ (G *ᵥ productVector x y) = (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    refine ⟨fun _ _ => 1, fun x y => ?_⟩
    simp [Matrix.mulVec, dotProduct, productVector, Fintype.sum_prod_type, Finset.sum_const]
    ring
  obtain ⟨_, _, _, hbad⟩ := hOne.mpr hNorm
  change (0 : ℝ) = (Fintype.card (ULift.{v} Unit) : ℝ)⁻¹ at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro _
  obtain ⟨p, B, C, hne⟩ := Normalized.source.{u,v}.dependence .purity
  exact ⟨p, B, C, hne⟩

def source : Registration arena.{u,v} (type_of% @purity_cap_attained_iff_norm_composition.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@purity_cap_attained_iff_norm_composition.{u,v}, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@purity_cap_attained_iff_norm_composition.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RealProductBlockPurity.purity_cap_attained_iff_norm_composition.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.NormComposition.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RealProductBlockPurity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.NormComposition

namespace Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.BlockTrace

open _root_.D5.S3.Quantum.Foundation.RealProductBlockPurity (block trace_squared_by_blocks)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

noncomputable section

universe u v

private abbrev Params := Σ m : Type u, Σ n : Type v, Σ _ : Fintype m, Fintype n

private abbrev State (p : Params.{u,v}) :=
  Matrix (p.1 × p.2.1) (p.1 × p.2.1) ℝ

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Params.{u,v} State (fun _ => ℝ)

private def read (p : Params.{u,v}) (C : State p) : ℝ :=
  let ⟨_, _, fm, fn⟩ := p
  let := fm
  let := fn
  (C * C).trace

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ => read) (fun e => nomatch e)

private def rejected : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u,v}
  Law R := ∀ {m : Type u} {n : Type v} [fm : Fintype m] [fn : Fintype n]
      {C : Matrix (m × n) (m × n) ℝ} (_hC : C.PosSemidef),
    R.readout () ⟨m, n, fm, fn⟩ C = ∑ i, ∑ j, ((block C i j)ᵀ * block C i j).trace

private abbrev Rows := ULift.{u} (Fin 3)
private abbrev Cols := ULift.{v} Unit
private abbrev Concrete := Matrix (Rows.{u} × Cols.{v}) (Rows.{u} × Cols.{v}) ℝ
private abbrev params : Params.{u,v} := ⟨Rows.{u}, Cols.{v}, inferInstance, inferInstance⟩

private theorem rejects_zero : ¬ arena.{u,v}.Law rejected := by
  intro h
  have hzero := h (C := (1 : Concrete.{u,v})) Matrix.PosSemidef.one
  change (0 : ℝ) = ∑ i, ∑ j, ((block (1 : Concrete.{u,v}) i j)ᵀ *
    block (1 : Concrete.{u,v}) i j).trace at hzero
  have hblock (i j : Rows.{u}) :
      block (1 : Concrete.{u,v}) i j = if i = j then 1 else 0 := by
    ext a b
    by_cases hij : i = j <;> simp [block, Matrix.one_apply, hij]
  have htrace (i j : Rows.{u}) :
      ((block (1 : Concrete.{u,v}) i j)ᵀ * block (1 : Concrete.{u,v}) i j).trace =
        if i = j then (1 : ℝ) else 0 := by
    by_cases hij : i = j <;> simp [hblock, hij]
  simp [htrace] at hzero

private theorem dependence : ObservationalDependence signature.{u,v} actual := by
  intro i
  cases i
  refine ⟨params.{u,v}, 0, 1, ?_⟩
  change ((0 : Concrete.{u,v}) * 0).trace ≠ ((1 : Concrete.{u,v}) * 1).trace
  simp [Fintype.card_prod]

def source : Registration arena.{u,v} (type_of% @trace_squared_by_blocks.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_squared_by_blocks.{u,v}, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.{u,v}.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@trace_squared_by_blocks.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Quantum.Foundation.RealProductBlockPurity.trace_squared_by_blocks.audit
  realizationName := `Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.BlockTrace.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => read) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Foundation.RealProductBlockPurity
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Foundation.RealProductBlockPurity.BlockTrace
