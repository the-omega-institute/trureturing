import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.Convex.MonochromaticEmptyTriangles

/-! The observation is the real-valued triangle count of a point set with a fixed coloring. -/

noncomputable section

open _root_.D5.S3.Geometry.Convex.MonochromaticEmptyTriangles
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.Geometry.Convex.MonochromaticEmptyTriangles

private abbrev Point := ℝ × ℝ
private abbrev Coloring := Point → Bool

private def triangleCount (X : Finset Point) (f : Coloring) : ℝ :=
  ({T : Finset Point | T ⊆ X ∧ T.card = 3 ∧
    (∃ b : Bool, ∀ x ∈ T, f x = b) ∧
    (X : Set Point) ∩ convexHull ℝ (T : Set Point) = (T : Set Point)} : Set (Finset Point)).ncard

abbrev signature : Signature where
  Params := Coloring
  State _ := Finset Point
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ f X => triangleCount X f) Empty.elim

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) Empty.elim

abbrev arena : Arena where
  signature := signature
  Law R := ∀ X : Finset Point, 65536 ≤ X.card →
    (∀ T : Finset Point, T ⊆ X → T.card = 3 → ¬ Collinear ℝ (T : Set Point)) →
    ∀ f : Coloring, (1 / 96 : ℝ) * (X.card : ℝ) ^ (5 / 4 : ℝ) ≤ R.readout () f X

private def parabola (n : ℕ) : Point := (n, (n : ℝ)^2)

private theorem parabola_injective : Function.Injective parabola := by
  intro a b h
  have hf : (a : ℝ) = (b : ℝ) := congrArg Prod.fst h
  exact_mod_cast hf

private theorem parabola_not_collinear {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Collinear ℝ ({parabola a, parabola b, parabola c} : Set Point) := by
  intro h
  have hl := h.mem_affineSpan_of_mem_of_ne (p₁ := parabola a) (p₂ := parabola b)
    (p₃ := parabola c) (by simp) (by simp) (by simp) (fun he => hab (parabola_injective he))
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hl
  obtain ⟨t, ht⟩ := hl
  rw [AffineMap.lineMap_apply_module] at ht
  have hx : (1 - t) * (a : ℝ) + t * (b : ℝ) = c := congrArg Prod.fst ht
  have hy : (1 - t) * (a : ℝ)^2 + t * (b : ℝ)^2 = (c : ℝ)^2 := congrArg Prod.snd ht
  have ha : (c : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hac.symm)
  have hb : (c : ℝ) - (b : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hbc.symm)
  apply (mul_ne_zero ha hb)
  linear_combination ((a : ℝ) + (b : ℝ)) * hx - hy

private def sample : Finset Point := (Finset.range 65536).image parabola

private theorem sample_card : sample.card = 65536 := by
  rw [sample, Finset.card_image_of_injective _ parabola_injective, Finset.card_range]

private theorem sample_general (T : Finset Point) (hT : T ⊆ sample) (hn : T.card = 3) :
    ¬ Collinear ℝ (T : Set Point) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hn
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hT (by simp : x ∈ ({x, y, z} : Finset Point)))
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hT (by simp : y ∈ ({parabola a, y, z} : Finset Point)))
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp
    (hT (by simp : z ∈ ({parabola a, parabola b, z} : Finset Point)))
  simpa using parabola_not_collinear (fun he => hxy (congrArg parabola he))
    (fun he => hxz (congrArg parabola he)) (fun he => hyz (congrArg parabola he))

private theorem sample_bound_pos : 0 < (1 / 96 : ℝ) * (sample.card : ℝ) ^ (5 / 4 : ℝ) := by
  rw [sample_card]
  positivity

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hb := h sample sample_card.ge sample_general (fun _ => false)
  change (1 / 96 : ℝ) * (sample.card : ℝ) ^ (5 / 4 : ℝ) ≤ 0 at hb
  exact sample_bound_pos.not_ge hb

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨fun _ => false, sample, ∅, ?_⟩
  intro heq
  change triangleCount sample (fun _ => false) = triangleCount ∅ (fun _ => false) at heq
  have h0 : triangleCount ∅ (fun _ => false) = 0 := by
    have empty_set : ({T : Finset Point | T ⊆ ∅ ∧ T.card = 3 ∧
        (∃ b : Bool, ∀ x ∈ T, false = b) ∧
        ((∅ : Finset Point) : Set Point) ∩ convexHull ℝ (T : Set Point) = (T : Set Point)}
          : Set (Finset Point)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro T h
      have hT : T = ∅ := Finset.subset_empty.mp h.1
      simp [hT] at h
    unfold triangleCount
    rw [empty_set, Set.ncard_empty, Nat.cast_zero]
  rw [h0] at heq
  have hb := monochromatic_empty_triangles_five_fourths sample sample_card.ge sample_general
    (fun _ => false)
  change (1 / 96 : ℝ) * (sample.card : ℝ) ^ (5 / 4 : ℝ) ≤
    triangleCount sample (fun _ => false) at hb
  exact sample_bound_pos.not_ge (heq ▸ hb)

def family : Registration arena (type_of% monochromatic_empty_triangles_five_fourths) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨monochromatic_empty_triangles_five_fourths, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim, rfl, rejected_law⟩,
    fun i => nomatch i⟩
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    monochromatic_empty_triangles_five_fourths (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.unit
  realizationName := `Reg.D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ f X => triangleCount X f) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Convex.MonochromaticEmptyTriangles
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Convex.MonochromaticEmptyTriangles
