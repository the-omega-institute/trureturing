import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism
import Reg.Support.SingleDependentReadout

/-! The readout is the canonical bracket's frequency. Replacing it by zero
erases the canonical bracket, whereas the alternative bracket at frequency one
has nonzero bracket of the first sector generator with the third generator. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism
open Omega.PaisPoisson
open LeanInformationAudit

noncomputable section
namespace Reg.D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (_heven : Even n ∨ Even m) (Ω : ℝ),
    ∃ e : Paper n m ≃ₐ[ℝ] Paper n m,
      PreservesBracket e
        (paperPoisson n m hn hm Ω (-1)).bracket
        (paperPoisson n m hn hm (R.readout () () Ω) 1).bracket

private theorem canonical_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f g : Paper n m) :
    (paperPoisson n m hn hm 0 1).bracket.ham f g = 0 := by
  let b := (paperPoisson n m hn hm 0 1).bracket
  let gen (i : Fin 4) := quot n m (MvPolynomial.X i)
  have vanish (D : Derivation ℝ (Paper n m) (Paper n m)) (h : ∀ i, D (gen i) = 0)
      (p : Paper n m) : D p = 0 := by
    have hD : D.compAlgebraMap FourPolys = 0 :=
      MvPolynomial.derivation_ext (fun i => h i)
    obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := relationIdeal n m)) p
    exact DFunLike.congr_fun hD a
  have ht : PaperTable b 0 1 := quotientBracket_table n m hn hm 0 1
  have huv := ht.uv
  have hux := ht.ux
  have hvx := ht.vx
  have huy := ht.uy
  have hvy := ht.vy
  have hxy := ht.xy
  simp only [zero_smul] at hux hvx
  simp only [zero_smul, neg_zero] at huy hvy
  simp only [neg_zero, zero_div, zero_smul] at hxy
  have flip (i j : Fin 4) (h : b.ham (gen i) (gen j) = 0) :
      b.ham (gen j) (gen i) = 0 := by rw [b.skew (gen j) (gen i), h, neg_zero]
  have hgen (i j : Fin 4) : b.ham (gen i) (gen j) = 0 := by
    fin_cases i <;> fin_cases j
    exacts [b.self_zero _, huv, hux, huy, flip _ _ huv, b.self_zero _, hvx, hvy,
      flip _ _ hux, flip _ _ hvx, b.self_zero _, hxy, flip _ _ huy, flip _ _ hvy,
      flip _ _ hxy, b.self_zero _]
  apply vanish
  intro i
  rw [b.skew f (gen i), vanish (b.ham (gen i)) (hgen i) f, neg_zero]

private theorem qy_ne_zero : qy 2 2 ≠ 0 := by
  have hrel : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 ^ 2 * 1 ^ 2 := by norm_num
  let eval := (evaluate (n := 2) (m := 2) 1 1 0 1 hrel).comp (paperEquiv 2 2).toAlgHom
  have heval : eval (qy 2 2) = 1 := by simp [eval]
  intro hy
  rw [hy, map_zero] at heval
  exact zero_ne_one heval

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hpos : 0 < (2 : ℕ) := by decide
  obtain ⟨e, he⟩ := h 2 2 hpos hpos (Or.inl (by decide)) 1
  have hux := he (qu 2 2) (qx 2 2)
  change e ((paperPoisson 2 2 hpos hpos 1 (-1)).bracket.ham (qu 2 2) (qx 2 2)) =
    (paperPoisson 2 2 hpos hpos 0 1).bracket.ham (e (qu 2 2)) (e (qx 2 2)) at hux
  rw [canonical_zero hpos hpos] at hux
  have htable := (quotientBracket_table 2 2 hpos hpos 1 (-1)).ux
  change (paperPoisson 2 2 hpos hpos 1 (-1)).bracket.ham (qu 2 2) (qx 2 2) = _ at htable
  rw [htable, one_smul] at hux
  exact qy_ne_zero (e.injective (hux.trans (map_zero e).symm))

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    change ObservationalDependence signature actual
    intro i
    exact ⟨(), (0 : ℝ), (1 : ℝ), zero_ne_one⟩

def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@result) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism.canonical_frequency
  realizationName := `Reg.D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Geometry.Poisson.PaisPoissonEvenIsomorphism
