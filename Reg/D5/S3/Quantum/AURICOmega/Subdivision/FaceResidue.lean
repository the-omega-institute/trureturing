import D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Source-realized audits of the face residue module. The registrations at residue `2` read the
coordinate sum that the statement constrains: the residue sum `φ x + φ y + φ z` of the ring-valued
statements, and the value `(x + y + z)(2)` of the polynomial coordinates in the integer form, with
the last coordinate as the state. The registrations at residue `-1` read the residue `φ θ` of the
multiplier, with `θ` as the state, in the ring-valued statements, and the value at `-1` of one
difference of polynomial coordinates, with the last coordinate as the state, in the integer
forms. -/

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

/-- `(4, 1, 1)` goes to the centre `(2, 2, 2)` in one step of the reading with multiplier `2`. -/
private theorem centre_four : IsCentre ((faceStep 2)^[1] ((4 : ℝ), (1 : ℝ), (1 : ℝ))) := by
  simp only [Function.iterate_one, faceStep, IsCentre]
  norm_num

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

/-! ### The forms with polynomial coordinates -/

/-- Parameters: the first two coordinates, as integer polynomials. State: the third. -/
abbrev polyFamily : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Σ _ : ℤ[X], ℤ[X]) (fun _ => ℤ[X]) (fun _ => ℤ)

/-- Factor theorem at an integer `a`: if `m = a - c`, then `m` divides `g(c)` for every integer
polynomial `g` vanishing at `a`. -/
private theorem dvd_eval_of_aeval_int (a c : ℤ) (m : ℕ) (hm : (m : ℤ) = a - c) (g : ℤ[X])
    (hg : aeval (a : ℝ) g = 0) : (m : ℤ) ∣ g.eval c := by
  have h : ((g.eval a : ℤ) : ℝ) = 0 := by
    have h1 := Polynomial.eval₂_at_apply (p := g) (algebraMap ℤ ℝ) a
    have h2 : aeval (a : ℝ) g = eval₂ (algebraMap ℤ ℝ) ((algebraMap ℤ ℝ) a) g := by
      rw [aeval_def]; simp
    rw [h2, h1] at hg
    simpa using hg
  have h4 : g.eval a = 0 := by exact_mod_cast h
  obtain ⟨q, rfl⟩ := (dvd_iff_isRoot (a := a) (p := g)).2 h4
  rw [hm, ← neg_sub, neg_dvd]
  exact ⟨q.eval c, by simp only [eval_mul, eval_sub, eval_X, eval_C]⟩

namespace Terminal

/-- Observation: the value `(x + y + z)(2)` of the coordinate sum at `2`. -/
def actual : Realization polyFamily :=
  realize polyFamily (fun _ p z => (p.1 + p.2 + z).eval 2) (fun e => nomatch e)

private def rejected : Realization polyFamily :=
  realize polyFamily (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := polyFamily
  Law r := ∀ {θ : ℝ} {m : ℕ}, Odd m ∨ m = 0 →
    (∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval 2) →
    ∀ {x y z : ℤ[X]}, (m : ℤ) ∣ r.readout () ⟨x, y⟩ z →
    ¬ ((m : ℤ) ∣ (x - y).eval 2 ∧ (m : ℤ) ∣ (y - z).eval 2) → ∀ (n : ℕ),
    ¬ IsVertex ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)) ∧
      ¬ IsCentre ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z))

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have := (h (θ := ((2 : ℤ) : ℝ)) (m := 0) (Or.inr rfl) (dvd_eval_of_aeval_int 2 2 0 (by simp))
    (x := 1) (y := 0) (z := 0) (dvd_refl _) (by simp) 0).1
  apply this
  simp only [map_one, map_zero]
  exact vertex_one

theorem dependence : ObservationalDependence polyFamily actual := by
  intro _
  refine ⟨⟨0, 0⟩, 1, 0, ?_⟩
  change ((0 : ℤ[X]) + 0 + 1).eval 2 ≠ ((0 : ℤ[X]) + 0 + 0).eval 2
  simp

def source : Registration arena (type_of% @faceStep_not_terminal_of_dvd_eval_two) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_not_terminal_of_dvd_eval_two, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_not_terminal_of_dvd_eval_two) (Realization polyFamily) Unit Unit where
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
  readout := some (realize polyFamily actual.readout actual.anchor)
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

/-! ### The ring-valued statements at residue `-1` -/

namespace NegOne

/-- Parameters: the ring `k` with its ring structure, the subring `A` and the homomorphism `φ`.
State: the multiplier `θ`. Observation: its residue `φ θ`. -/
abbrev Params := Σ k : Type u, Σ _ : CommRing k, Σ A : Subring ℝ, (A →+* k)

abbrev family : Signature :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} (fun p => p.2.2.1) (fun p => p.1)

/-- The residue of the multiplier. -/
def actual : Realization family.{u} :=
  realize family (fun _ p θ => p.2.2.2 θ) (fun e => nomatch e)

/-- The constant readout `-1`, which makes the residue hypothesis hold for every multiplier. -/
private def rejected : Realization family.{u} :=
  realize family (fun _ p _ => letI := p.2.1; (-1 : p.1)) (fun e => nomatch e)

private def topParam : Params.{u} := ⟨R.{u}, inferInstance, ⊤, phiTop⟩

theorem dependence : ObservationalDependence family.{u} actual.{u} := by
  intro _
  refine ⟨topParam, top 1, top 0, fun h => ?_⟩
  have := congrArg ULift.down h
  change (1 : ℝ) = 0 at this
  norm_num at this

/-- `(5, 1, 2)` goes to `(2, 2, 4)` in one step of the reading with multiplier `2`. -/
private theorem step_five :
    (faceStep 2)^[1] ((5 : ℝ), (1 : ℝ), (2 : ℝ)) = ((2 : ℝ), (2 : ℝ), (4 : ℝ)) := by
  simp only [Function.iterate_one, faceStep]
  norm_num

private theorem top_ne {r s : ℝ} (h : r ≠ s) : phiTop.{u} (top r) ≠ phiTop (top s) :=
  fun e => h (congrArg ULift.down e)

namespace Differences

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {k : Type u} [inst : CommRing k] {A : Subring ℝ} (φ : A →+* k) {θ : A},
    r.readout () ⟨k, inst, A, φ⟩ θ = -1 → ∀ (x y z : A) (n : ℕ),
    ∃ (x' y' z' : A) (j : ℕ) (σ : Equiv.Perm (Fin 3)),
      (faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)) = ((x' : ℝ), (y' : ℝ), (z' : ℝ)) ∧
      ∀ i, cyclicDiff (φ x', φ y', φ z') i =
        ((-1) ^ n * 2 ^ j : k) * cyclicDiff (φ x, φ y, φ z) (σ i)

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨a, b, c, j, σ, he, hd⟩ := h (k := R.{u}) phiTop (θ := top 2) rfl
    (top 5) (top 1) (top 2) 1
  change (faceStep 2)^[1] ((5 : ℝ), (1 : ℝ), (2 : ℝ)) = ((a : ℝ), (b : ℝ), (c : ℝ)) at he
  rw [step_five] at he
  have ha : (a : ℝ) = 2 := (congrArg Prod.fst he).symm
  have hb : (b : ℝ) = 2 := (congrArg (fun p => p.2.1) he).symm
  have hp : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 := hd 2
  generalize σ 2 = l at h2
  have h2' := congrArg ULift.down h2
  fin_cases l
  · change (a : ℝ) - b = (-1) ^ 1 * 2 ^ j * ((1 : ℝ) - 2) at h2'
    rw [ha, hb] at h2'
    exact hp (by linarith)
  · change (a : ℝ) - b = (-1) ^ 1 * 2 ^ j * ((2 : ℝ) - 5) at h2'
    rw [ha, hb] at h2'
    exact hp (by linarith)
  · change (a : ℝ) - b = (-1) ^ 1 * 2 ^ j * ((5 : ℝ) - 1) at h2'
    rw [ha, hb] at h2'
    exact hp (by linarith)

def source : Registration arena.{u} (type_of% @exists_cyclicDiff_eq.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using @exists_cyclicDiff_eq.{u},
    rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_cyclicDiff_eq.{u}) (Realization family.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.exists_cyclicDiff_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.NegOne.Differences.source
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
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Differences

namespace MirrorLine

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {k : Type u} [inst : CommRing k] {A : Subring ℝ} (φ : A →+* k),
    (∀ a : k, 2 * a = 0 → a = 0) → ∀ {θ : A}, r.readout () ⟨k, inst, A, φ⟩ θ = -1 →
    ∀ {x y z : A}, φ x ≠ φ y ∧ φ y ≠ φ z ∧ φ z ≠ φ x → ∀ (n : ℕ),
    ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).1 ≠
        ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.1 ∧
      ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.1 ≠
        ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.2 ∧
      ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).2.2 ≠
        ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ))).1

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  have := (h (k := R.{u}) phiTop two_mul_cancel (θ := top 2) rfl
    (x := top 5) (y := top 1) (z := top 2)
    ⟨top_ne (by norm_num), top_ne (by norm_num), top_ne (by norm_num)⟩ 1).1
  change ((faceStep 2)^[1] ((5 : ℝ), (1 : ℝ), (2 : ℝ))).1 ≠
    ((faceStep 2)^[1] ((5 : ℝ), (1 : ℝ), (2 : ℝ))).2.1 at this
  rw [step_five] at this
  exact this rfl

def source : Registration arena.{u}
    (type_of% @faceStep_coord_ne_of_residue_neg_one.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_coord_ne_of_residue_neg_one.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_coord_ne_of_residue_neg_one.{u}) (Realization family.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_coord_ne_of_residue_neg_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.NegOne.MirrorLine.source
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
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MirrorLine

namespace Centre

abbrev arena : Arena where
  signature := family.{u}
  Law r := ∀ {k : Type u} [inst : CommRing k] {A : Subring ℝ} (φ : A →+* k),
    (∀ a : k, 2 * a = 0 → a = 0) → ∀ {θ : A}, r.readout () ⟨k, inst, A, φ⟩ θ = -1 →
    ∀ {x y z : A}, ¬ (φ x = φ y ∧ φ y = φ z) → ∀ (n : ℕ),
    ¬ IsCentre ((faceStep θ)^[n] ((x : ℝ), (y : ℝ), (z : ℝ)))

theorem rejected_law : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  exact h (k := R.{u}) phiTop two_mul_cancel (θ := top 2) rfl
    (x := top 4) (y := top 1) (z := top 1) (fun e => top_ne (by norm_num) e.1) 1 centre_four

def source : Registration arena.{u}
    (type_of% @faceStep_not_isCentre_of_residue_neg_one.{u}) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_not_isCentre_of_residue_neg_one.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_not_isCentre_of_residue_neg_one.{u}) (Realization family.{u}) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_not_isCentre_of_residue_neg_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.NegOne.Centre.source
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
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Centre

/-! ### The forms with polynomial coordinates at residue `-1` -/

/-- The constant readout `1`, which no number other than `±1` divides. -/
private def intRejected : Realization polyFamily :=
  realize polyFamily (fun _ _ _ => 1) (fun e => nomatch e)

namespace IntegerMirrorLine

/-- Observation: the value `(z - x)(-1)` of the difference of the third and the first
coordinate at `-1`. -/
def actual : Realization polyFamily :=
  realize polyFamily (fun _ p z => (z - p.1).eval (-1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := polyFamily
  Law r := ∀ {θ : ℝ} {m : ℕ}, Odd m ∨ m = 0 →
    (∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval (-1)) →
    ∀ {x y z : ℤ[X]}, ¬ (m : ℤ) ∣ (x - y).eval (-1) ∧ ¬ (m : ℤ) ∣ (y - z).eval (-1) ∧
      ¬ (m : ℤ) ∣ r.readout () ⟨x, y⟩ z → ∀ (n : ℕ),
    ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).1 ≠
        ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.1 ∧
      ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.1 ≠
        ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.2 ∧
      ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).2.2 ≠
        ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z)).1

/-- For `θ = 4` and `m = 5`, the direction `(1, 2, 1)` has two equal coordinates at step `0`. -/
theorem rejected_law : ¬ arena.Law intRejected := by
  intro h
  exact (h (θ := ((4 : ℤ) : ℝ)) (m := 5) (Or.inl (by decide))
    (dvd_eval_of_aeval_int 4 (-1) 5 (by norm_num)) (x := 1) (y := C 2) (z := 1)
    ⟨by simp, by simp, show ¬ ((5 : ℕ) : ℤ) ∣ 1 by norm_num⟩ 0).2.2 rfl

theorem dependence : ObservationalDependence polyFamily actual := by
  intro _
  refine ⟨⟨0, 0⟩, 1, 0, ?_⟩
  change ((1 : ℤ[X]) - 0).eval (-1) ≠ ((0 : ℤ[X]) - 0).eval (-1)
  simp

def source : Registration arena (type_of% @faceStep_coord_ne_of_dvd_eval_neg_one) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_coord_ne_of_dvd_eval_neg_one, intRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual intRejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_coord_ne_of_dvd_eval_neg_one) (Realization polyFamily) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_coord_ne_of_dvd_eval_neg_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.NegOne.IntegerMirrorLine.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polyFamily actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg", "arg",
        "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegerMirrorLine

namespace IntegerCentre

/-- Observation: the value `(y - z)(-1)` of the difference of the second and the third
coordinate at `-1`. -/
def actual : Realization polyFamily :=
  realize polyFamily (fun _ p z => (p.2 - z).eval (-1)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := polyFamily
  Law r := ∀ {θ : ℝ} {m : ℕ}, Odd m ∨ m = 0 →
    (∀ g : ℤ[X], aeval θ g = 0 → (m : ℤ) ∣ g.eval (-1)) →
    ∀ {x y z : ℤ[X]}, ¬ ((m : ℤ) ∣ (x - y).eval (-1) ∧ (m : ℤ) ∣ r.readout () ⟨x, y⟩ z) →
    ∀ (n : ℕ), ¬ IsCentre ((faceStep θ)^[n] (aeval θ x, aeval θ y, aeval θ z))

/-- For `θ = 4` and `m = 5`, the direction `(1, 1, 1)` is the centre at step `0`. -/
theorem rejected_law : ¬ arena.Law intRejected := by
  intro h
  exact h (θ := ((4 : ℤ) : ℝ)) (m := 5) (Or.inl (by decide))
    (dvd_eval_of_aeval_int 4 (-1) 5 (by norm_num)) (x := 1) (y := 1) (z := 1)
    (fun hd => absurd hd.2 (show ¬ ((5 : ℕ) : ℤ) ∣ 1 by norm_num)) 0 ⟨rfl, rfl⟩

theorem dependence : ObservationalDependence polyFamily actual := by
  intro _
  refine ⟨⟨0, 0⟩, 1, 0, ?_⟩
  change ((0 : ℤ[X]) - 1).eval (-1) ≠ ((0 : ℤ[X]) - 0).eval (-1)
  simp

def source : Registration arena (type_of% @faceStep_not_isCentre_of_dvd_eval_neg_one) where
  actual := actual
  bridge := by simp only [actual, realize]
  variation := ⟨by simpa only [arena, actual, realize] using
    @faceStep_not_isCentre_of_dvd_eval_neg_one, intRejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual intRejected
    rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@faceStep_not_isCentre_of_dvd_eval_neg_one) (Realization polyFamily) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.faceStep_not_isCentre_of_dvd_eval_neg_one.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue.NegOne.IntegerCentre.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polyFamily actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
    definition := none
    coordinates := #[4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg", "arg",
        "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end IntegerCentre

end NegOne

end Reg.D5.S3.Quantum.AURICOmega.Subdivision.FaceResidue
