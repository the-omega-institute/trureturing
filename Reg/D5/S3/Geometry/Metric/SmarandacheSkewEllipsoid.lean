import Batteries.Tactic.OpenPrivate
import Reg.D5.S3.Geometry.Metric.SmarandacheVariableAnchor
import D5.S3.Geometry.Metric.SmarandacheSkewEllipsoid

/-! Interior observation of the strict skew ellipsoid secant-ratio locus. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Geometry.Metric.SmarandacheSkewEllipsoid

open _root_.D5.S3.Geometry.SmarandacheVariableAnchor (AffineQuadric AffineQuadric.quad
  AffineQuadric.eval AffineQuadric.normal)
open _root_.D5.S3.Geometry.SmarandacheSkewEllipsoid
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set
open private E signature actual erased f g e from
  Reg.D5.S3.Geometry.Metric.SmarandacheVariableAnchor

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (f g : AffineQuadric E) {k : ℝ}, 0 < k →
    ∀ {c₁ c₂ : E}, (f.normal c₁ = 0 ∧ g.normal c₂ = 0 ∧ c₁ ≠ c₂) →
    (∀ u ≠ 0, 0 < f.quad u) → (∀ u ≠ 0, 0 < g.quad u) →
    (¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u) →
    ∀ {a : E}, f.eval a = 0 → g.eval a = 0 →
    LinearIndependent ℝ ![f.normal a, g.normal a] →
    (R.readout () () {x | ∃ b, SkewAttainsAt f g c₁ c₂ k b x}).Nonempty

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let c₁ : E := (-1 / 2 : ℝ) • e 0
  let c₂ : E := (-1 / 2 : ℝ) • e 1
  have hfcenter : f.normal c₁ = 0 := by
    ext u
    change 2 * innerₗ E c₁ u + u 0 = 0
    simp only [c₁, e, innerₗ_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left,
      map_one, one_mul]
    ring
  have hgcenter : g.normal c₂ = 0 := by
    ext u
    change 2 * (innerₗ E c₂ u + c₂ 0 * u 0) + u 1 = 0
    norm_num [c₂, e, innerₗ_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left,
      PiLp.smul_apply, PiLp.single_apply]
    ring
  have hc : c₁ ≠ c₂ := by
    intro he
    have hcoord := congrArg (fun x : E => x 0) he
    norm_num [c₁, c₂, e, PiLp.smul_apply, PiLp.single_apply] at hcoord
  have fpos (u : E) (hu : u ≠ 0) : 0 < f.quad u := real_inner_self_pos.mpr hu
  have gpos (u : E) (hu : u ≠ 0) : 0 < g.quad u := by
    change 0 < innerₗ E u u + u 0 * u 0
    exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu) (mul_self_nonneg _)
  have hnonprop : ¬ ∃ c > 0, ∀ u, g.quad u = c * f.quad u := by
    rintro ⟨c, _, hc⟩
    have h (i : Fin 3) : 1 + (e i) 0 * (e i) 0 = c := by
      have hi := hc (e i)
      change innerₗ E (e i) (e i) + (e i) 0 * (e i) 0 = c * innerₗ E (e i) (e i) at hi
      simpa [EuclideanSpace.inner_single_left, PiLp.single_apply] using hi
    have h₀ := h 0
    have h₁ := h 1
    norm_num [PiLp.single_apply] at h₀ h₁
    linarith
  have hnorm_f : f.normal 0 = EuclideanSpace.projₗ 0 := by
    simp [AffineQuadric.normal, f]
  have hnorm_g : g.normal 0 = EuclideanSpace.projₗ 1 := by
    simp [AffineQuadric.normal, g]
  have htrans : LinearIndependent ℝ ![f.normal 0, g.normal 0] := by
    rw [hnorm_f, hnorm_g, Fintype.linearIndependent_iff]
    intro a ha i
    have h (j : Fin 3) := LinearMap.congr_fun ha (e j)
    fin_cases i
    · simpa [Fin.sum_univ_two, EuclideanSpace.projₗ, PiLp.single_apply] using h 0
    · simpa [Fin.sum_univ_two, EuclideanSpace.projₗ, PiLp.single_apply] using h 1
  have h := law f g (k := 1) zero_lt_one ⟨hfcenter, hgcenter, hc⟩
    fpos gpos hnonprop (a := 0)
    (by simp [AffineQuadric.eval, AffineQuadric.quad, f])
    (by simp [AffineQuadric.eval, AffineQuadric.quad, g]) htrans
  exact Set.not_nonempty_empty h

def family : Registration arena (type_of% (@interior_nonempty_euclidean)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@interior_nonempty_euclidean, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    refine ⟨(), ∅, univ, ?_⟩
    change interior (∅ : Set E) ≠ interior (univ : Set E)
    simpa only [interior_empty, interior_univ] using (Set.empty_ne_univ : (∅ : Set E) ≠ univ)

def interiorRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@interior_nonempty_euclidean) (Realization signature) Unit Unit where
  unitName := Lean.Name.str `D5.S3.Geometry.SmarandacheSkewEllipsoid.interior_nonempty_euclidean
    "__information_unit"
  realizationName := `Reg.D5.S3.Geometry.Metric.SmarandacheSkewEllipsoid.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => interior s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Metric.SmarandacheSkewEllipsoid
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Metric.SmarandacheSkewEllipsoid
