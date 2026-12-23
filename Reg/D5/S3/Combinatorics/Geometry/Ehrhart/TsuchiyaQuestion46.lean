import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Geometry.Ehrhart.TsuchiyaQuestion46

open PowerSeries
open scoped PowerSeries
open D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Geometry.Ehrhart.TsuchiyaQuestion46

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private def intervalVertices (n : ℤ) : Vertices 1 → ZPoint 1 :=
  ![0, fun _ => n]

private theorem interval_independent (n : ℤ) (hn : n ≠ 0) :
    AffineIndependent ℝ (castVector ∘ intervalVertices n) := by
  convert affineIndependent_of_ne ℝ (p₁ := (0 : RPoint 1))
      (p₂ := fun _ => (n : ℝ)) ?_ using 1
  · funext i
    fin_cases i <;> ext j <;> simp [intervalVertices, castVector]
  · intro h
    have : (n : ℝ) = 0 := (congrFun h 0).symm
    exact hn (Int.cast_eq_zero.mp this)

private def interval (n : ℤ) (hn : n ≠ 0) : LatticePolytope 1 where
  generators := Finset.univ.image (intervalVertices n)
  spans := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
    apply (interval_independent n hn).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp [Vertices]

private theorem interval_carrier (n : ℤ) (hn : n ≠ 0) :
    (interval n hn).carrier = simplexHull (intervalVertices n) := by
  simp [interval, LatticePolytope.carrier, simplexHull, ← Set.range_comp]

private theorem interval_volume (n : ℤ) (hn : n ≠ 0) :
    normalizedVolume (interval n hn).carrier = (n.natAbs : ℝ) := by
  have h : (interval n hn).carrier = simplexHull (intervalVertices n) := by
    simp [interval, LatticePolytope.carrier, simplexHull, ← Set.range_comp]
  rw [h, normalizedVolume_simplex]
  congr 2
  rw [Matrix.det_fin_two]
  change 1 * n - 1 * 0 = n
  ring

private def fakeNumerator : ℤ⟦X⟧ := 1 + C (1 : ℤ) * X ^ 2 + C (2 : ℤ) * X ^ 4

private theorem rejected_law : ¬ (∀ {d : ℕ} (P : LatticePolytope d) (a b k : ℕ),
    (2 ≤ k ∨ a = 0) →
    fakeNumerator = 1 + C (a : ℤ) * X ^ k + C (b : ℤ) * X ^ (2 * k) →
    normalizedVolume P.carrier = 1 + (a : ℝ) + (b : ℝ) ∧
      ((2 ≤ b ∨ a = 0) → normalizedVolume P.carrier ≤ 14 * ((b : ℝ) + 1))) := by
  intro h
  have hVolumeBound :=
    (h (interval 43 (by decide)) 1 2 2 (Or.inl (by decide)) rfl).2 (Or.inl (by decide))
  rw [interval_volume] at hVolumeBound
  norm_num at hVolumeBound

private theorem interval_coeff_sum (n : ℤ) (hn : n ≠ 0) :
    let numerator := hStar 1 (ehrhart (interval n hn).carrier)
    coeff 0 numerator + coeff 1 numerator = (n.natAbs : ℤ) := by
  classical
  dsimp only
  rw [interval_carrier, hStar_simplex_coeff _ (interval_independent n hn),
    hStar_simplex_coeff _ (interval_independent n hn)]
  let A := liftVertices (intervalVertices n)
  have hA := lift_det_ne_zero (intervalVertices n) (interval_independent n hn)
  haveI : Finite (Group A) := finite_group A hA
  have hheight (g : Group A) : height A g < 2 := by
    have h := cast_height A (liftVertices_zero (intervalVertices n)) g
    have h0 := (rep_mem (g.val 0)).2
    have h1 := (rep_mem (g.val 1)).2
    rw [Fin.sum_univ_two] at h
    exact_mod_cast (show (height A g : ℝ) < 2 by
      rw [h]
      change representative A g 0 + representative A g 1 < 2
      change representative A g 0 < 1 at h0
      change representative A g 1 < 1 at h1
      linarith)
  let e : {g : Group A // height A g ≠ 0} ≃ {g : Group A // height A g = 1} :=
    Equiv.subtypeEquivRight fun g => by have := hheight g; omega
  have hcard := Nat.card_congr (Equiv.sumCompl (fun g : Group A => height A g = 0))
  rw [Nat.card_sum, Nat.card_congr e, card_group A hA] at hcard
  have hdet : A.det = n := by
    rw [Matrix.det_fin_two]
    change 1 * n - 1 * 0 = n
    ring
  rw [hdet] at hcard
  exact_mod_cast hcard

private theorem numerator_dependence : ∃ P Q : LatticePolytope 1,
    hStar 1 (ehrhart P.carrier) ≠ hStar 1 (ehrhart Q.carrier) := by
  refine ⟨interval 1 (by decide), interval 2 (by decide), ?_⟩
  intro h
  have hOne := interval_coeff_sum 1 (by decide)
  have hTwo := interval_coeff_sum 2 (by decide)
  simp only at hOne hTwo
  rw [h, hTwo] at hOne
  norm_num at hOne

abbrev signature : Signature where
  Params := ℕ
  State := LatticePolytope
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ⟦X⟧
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ d P => hStar d (ehrhart P.carrier)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => fakeNumerator) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} (P : LatticePolytope d) (a b k : ℕ),
    (2 ≤ k ∨ a = 0) →
    R.readout () d P = 1 + C (a : ℤ) * X ^ k + C (b : ℤ) * X ^ (2 * k) →
    normalizedVolume P.carrier = 1 + (a : ℝ) + (b : ℝ) ∧
      ((2 ≤ b ∨ a = 0) → normalizedVolume P.carrier ≤ 14 * ((b : ℝ) + 1))

def family : Registration arena (type_of% (@tsuchiya_question_4_6)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@tsuchiya_question_4_6, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other different
      exact (different (Subsingleton.elim other role)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro _
    obtain ⟨P, Q, different⟩ := numerator_dependence
    exact ⟨1, P, Q, different⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@tsuchiya_question_4_6) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.tsuchiya_question_4_6.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Ehrhart.TsuchiyaQuestion46.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ d P => hStar d (ehrhart P.carrier)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Ehrhart.TsuchiyaQuestion46
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Geometry.Ehrhart.TsuchiyaQuestion46
