import D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Tactic.NormNum

/-! Source-realized audits of the face residue module. Each registration reads the coordinate
sum that the statement constrains: the residue sum `φ x + φ y + φ z` of the ring-valued
statements, and the integer sum `x + y + z` of the integer form, with the last coordinate as the
state. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
open _root_.D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

universe u

/-! ### The ring-valued statements -/

/-- Parameters: the ring `k` with its ring structure, the subring `A`, the homomorphism `φ` and the
first two coordinates. State: the third coordinate. Observation: the residue sum. -/
abbrev Params := Σ k : Type u, Σ _ : CommRing k, Σ A : Subring ℝ, Σ _ : (A →+* k), Σ _ : A, A

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => p.2.2.1) (fun p => p.1)

/-- The residue sum read at the parameters and the third coordinate. -/
def actual : Realization family.{u} :=
  realize family (fun _ p z => letI := p.2.1;
    p.2.2.2.1 p.2.2.2.2.1 + p.2.2.2.1 p.2.2.2.2.2 + p.2.2.2.1 z) (fun e => nomatch e)

private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2.1; (0 : p.1)) (fun e => nomatch e)

/-- The real numbers in every universe, with the full subring as coordinates. -/
private abbrev R := ULift.{u} ℝ

private def phiTop : (⊤ : Subring ℝ) →+* R.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp (⊤ : Subring ℝ).subtype

private def top (r : ℝ) : (⊤ : Subring ℝ) := ⟨r, Subring.mem_top r⟩

private theorem phiTop_top (r : ℝ) : phiTop.{u} (top r) = ULift.up r := rfl

private theorem two_mul_cancel (a : R.{u}) (h : 2 * a = 0) : a = 0 := by
  have : (2 : ℝ) * a.down = 0 := congrArg ULift.down h
  exact ULift.ext (by simpa using this)

private def topParam (x y : ℝ) : Params.{u} :=
  ⟨R.{u}, inferInstance, ⊤, phiTop, top x, top y⟩

private theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨topParam 0 0, top 1, top 0, fun h => ?_⟩
  change phiTop.{u} (top 0) + phiTop (top 0) + phiTop (top 1) =
    phiTop (top 0) + phiTop (top 0) + phiTop (top 0) at h
  rw [phiTop_top, phiTop_top] at h
  have := congrArg ULift.down h
  simp at this

/-- `(1, 0, 0)` is a vertex at step `0`. -/
private theorem vertex_one : IsVertex ((faceStep 2)^[0] ((1 : ℝ), (0 : ℝ), (0 : ℝ))) :=
  Or.inr (Or.inr ⟨rfl, rfl⟩)

namespace Evolution

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {k : Type u} [inst : CommRing k] {A : Subring ℝ} (φ : A →+* k) {θ : A}, φ θ = 2 →
    ∀ {x y z : A}, r.readout () ⟨k, inst, A, φ, x, y⟩ z = 0 → ∀ (n : ℕ),
    ∃ (x' y' z' : A) (j : ℕ),
      (faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)) = ((x' : ℝ), (y' : ℝ), (z' : ℝ)) ∧
      φ x' + φ y' + φ z' = 0 ∧
      (φ x', φ y', φ z') = ((-1) ^ j * 2 ^ n : k) • rot^[j] (φ x, φ y, φ z)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨a, b, c, j, he, hs, -⟩ := h (k := R.{u}) phiTop (θ := top 2) rfl
    (x := top 1) (y := top 0) (z := top 0) rfl 0
  have ha : (a : ℝ) = 1 := (congrArg Prod.fst he).symm
  have hb : (b : ℝ) = 0 := (congrArg (fun p => p.2.1) he).symm
  have hc : (c : ℝ) = 0 := (congrArg (fun p => p.2.2) he).symm
  have := congrArg ULift.down hs
  change (a : ℝ) + b + c = 0 at this
  rw [ha, hb, hc] at this
  norm_num at this

def source : Registration arena.{u} (type_of% @exists_residue_eq.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @exists_residue_eq.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_residue_eq.{u}) (Realization family.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.exists_residue_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.Evolution.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
    definition := none
    coordinates := #[0, 2, 3, 6, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Evolution

namespace Vertex

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {k : Type u} [inst : CommRing k] {A : Subring ℝ} (φ : A →+* k),
    (∀ a : k, 2 * a = 0 → a = 0) → ∀ {θ : A}, φ θ = 2 →
    ∀ {x y z : A}, r.readout () ⟨k, inst, A, φ, x, y⟩ z = 0 →
    ¬ (φ x = 0 ∧ φ y = 0 ∧ φ z = 0) → ∀ (n : ℕ),
    ¬ IsVertex ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)))

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  refine h (k := R.{u}) phiTop two_mul_cancel (θ := top 2) rfl
    (x := top 1) (y := top 0) (z := top 0) rfl ?_ 0 vertex_one
  rintro ⟨h1, -, -⟩
  have := congrArg ULift.down h1
  change (1 : ℝ) = 0 at this
  norm_num at this

def source : Registration arena.{u} (type_of% @faceStep_not_isVertex_of_residue.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_not_isVertex_of_residue.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_not_isVertex_of_residue.{u}) (Realization family.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_not_isVertex_of_residue.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.Vertex.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
    definition := none
    coordinates := #[0, 2, 3, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Vertex

namespace Centre

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {k : Type u} [inst : CommRing k] {A : Subring ℝ} (φ : A →+* k),
    (∀ a : k, 2 * a = 0 → a = 0) → ∀ {θ : A}, φ θ = 2 →
    ∀ {x y z : A}, r.readout () ⟨k, inst, A, φ, x, y⟩ z = 0 →
    ¬ (φ x = φ y ∧ φ y = φ z) → ∀ (n : ℕ),
    ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)))

/-- `(4, 1, 1)` goes to the centre `(2, 2, 2)` in one step of the reading with multiplier `2`. -/
private theorem centre_four : IsCentre ((faceStep 2)^[1] ((4 : ℝ), (1 : ℝ), (1 : ℝ))) := by
  simp only [Function.iterate_one, faceStep, IsCentre]
  norm_num

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  refine h (k := R.{u}) phiTop two_mul_cancel (θ := top 2) rfl
    (x := top 4) (y := top 1) (z := top 1) rfl ?_ 1 centre_four
  rintro ⟨h1, -⟩
  have := congrArg ULift.down h1
  change (4 : ℝ) = 1 at this
  norm_num at this

def source : Registration arena.{u} (type_of% @faceStep_not_isCentre_of_residue.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_not_isCentre_of_residue.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_not_isCentre_of_residue.{u}) (Realization family.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_not_isCentre_of_residue.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.Centre.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family.{u} actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
    definition := none
    coordinates := #[0, 2, 3, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Centre

/-! ### The integer form -/

namespace Terminal

/-- Parameters: the first two integer coordinates. State: the third. Observation: the coordinate
sum `x + y + z`. -/
abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℤ, ℤ) (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization family :=
  realize family (fun _ p z => p.1 + p.2 + z) (fun e => nomatch e)

private def rejected : Realization family :=
  realize family (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := family
  Law r := ∀ {θ : ℝ} {m : ℕ}, Odd m → (∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval 2) →
    ∀ {x y z : ℤ}, (m : ℤ) ∣ r.readout () ⟨x, y⟩ z →
    ¬ ((m : ℤ) ∣ x - y ∧ (m : ℤ) ∣ y - z) → ∀ (n : ℕ),
    ¬ IsVertex ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))) ∧
      ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)))

/-- Every integer polynomial vanishing at `2` vanishes at `2` over the integers. -/
private theorem dvd_eval_two (g : ℤ[X]) (hg : aeval (2 : ℝ) g = 0) : ((5 : ℕ) : ℤ) ∣ g.eval 2 := by
  have h : ((g.eval 2 : ℤ) : ℝ) = 0 := by
    have h1 := Polynomial.eval₂_at_apply (p := g) (algebraMap ℤ ℝ) (2 : ℤ)
    have h2 : aeval (2 : ℝ) g = eval₂ (algebraMap ℤ ℝ) ((algebraMap ℤ ℝ) 2) g := by
      rw [aeval_def]; simp
    rw [h2, h1] at hg
    simpa using hg
  have : g.eval 2 = 0 := by exact_mod_cast h
  rw [this]; exact dvd_zero _

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h (θ := 2) (m := 5) (by decide) dvd_eval_two (x := 1) (y := 0) (z := 0)
    (dvd_zero _) (by decide) 0).1
  apply this
  push_cast
  exact vertex_one

theorem dependence : ObservationalDependence family actual := by
  intro _
  refine ⟨⟨0, 0⟩, 1, 0, ?_⟩
  change (0 : ℤ) + 0 + 1 ≠ 0 + 0 + 0
  decide

def source : Registration arena (type_of% @faceStep_not_terminal_of_dvd_eval_two) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_not_terminal_of_dvd_eval_two, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_not_terminal_of_dvd_eval_two) (Realization family) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_not_terminal_of_dvd_eval_two.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.Terminal.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize family actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Terminal

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
