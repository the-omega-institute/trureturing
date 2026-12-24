/- GID: D5/S3/Geometry/Projective/NormalizedProjectionWords
   generality: G
   mirror-B: D5/B/S3/Geometry/Projective/NormalizedProjectionWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed words at each coordinate base generate the difference group. -/

import D5.S3.FiniteGroups.Projective.FiniteDifferenceGroup
import D5.S3.Geometry.Projective.SkewPlaneCoordinates
import Mathlib.LinearAlgebra.Projectivization.Action

/-! Projective matrix differences generate the group of closed projection words. -/

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace SkewPlaneProjections

section Words

variable {ι G : Type*} [Group G]

/-- Source, target, center, and projective label in normalized graph coordinates.
`none` represents the vertical plane. -/
inductive NormalizedEdge (D : ∀ i j : ι, i ≠ j → G) :
    Option ι → Option ι → Option ι → G → Prop
  | graphGraph {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      NormalizedEdge D (some i) (some j) (some k) ((D j k hjk)⁻¹ * D i k hik)
  | verticalCenter {i j : ι} (hij : i ≠ j) :
      NormalizedEdge D (some i) (some j) none 1
  | toVertical {i k : ι} (hik : i ≠ k) :
      NormalizedEdge D (some i) none (some k) (D i k hik)
  | fromVertical {j k : ι} (hjk : j ≠ k) :
      NormalizedEdge D none (some j) (some k) ((D j k hjk)⁻¹)

private theorem NormalizedEdge.reverse {D : ∀ i j : ι, i ≠ j → G}
    {i j k : Option ι} {g : G} (h : NormalizedEdge D i j k g) :
    NormalizedEdge D j i k g⁻¹ := by
  cases h with
  | graphGraph hij hik hjk =>
    simpa only [_root_.mul_inv_rev, inv_inv] using
      NormalizedEdge.graphGraph (D := D) hij.symm hjk hik
  | verticalCenter hij => simpa only [inv_one] using NormalizedEdge.verticalCenter (D := D) hij.symm
  | toVertical hik => exact NormalizedEdge.fromVertical hik
  | fromVertical hjk => simpa only [inv_inv] using NormalizedEdge.toVertical (D := D) hjk

inductive NormalizedWord (D : ∀ i j : ι, i ≠ j → G) : Option ι → Option ι → G → Prop
  | empty (i) : NormalizedWord D i i 1
  | edge {i j k g} : NormalizedEdge D i j k g → NormalizedWord D i j g
  | comp {i j k g h} : NormalizedWord D i j g → NormalizedWord D j k h →
      NormalizedWord D i k (h * g)

private theorem NormalizedWord.reverse {D : ∀ i j : ι, i ≠ j → G}
    {i j : Option ι} {g : G} (h : NormalizedWord D i j g) :
    NormalizedWord D j i g⁻¹ := by
  induction h with
  | empty i => simpa only [inv_one] using NormalizedWord.empty (D := D) i
  | edge h => exact .edge h.reverse
  | comp _ _ ih₁ ih₂ => simpa only [_root_.mul_inv_rev] using ih₂.comp ih₁

def normalizedWordGroup (D : ∀ i j : ι, i ≠ j → G) (base : Option ι) : Subgroup G where
  carrier := {g | NormalizedWord D base base g}
  one_mem' := .empty _
  mul_mem' hg hh := NormalizedWord.comp hh hg
  inv_mem' hg := NormalizedWord.reverse hg

def projectionDifferences (D : ∀ i j : ι, i ≠ j → G) : Set G :=
  {g | ∃ (i j : ι) (h : i ≠ j), D i j h = g}

theorem normalizedWordGroup_eq_closure_differences (D : ∀ i j : ι, i ≠ j → G)
    (z e : ι) (hze : z ≠ e) (hz : D z e hze = 1) (base : Option ι) :
    normalizedWordGroup D base = Subgroup.closure (projectionDifferences D) := by
  classical
  let H := Subgroup.closure (projectionDifferences D)
  have hd i j (h : i ≠ j) : D i j h ∈ H := Subgroup.subset_closure ⟨i, j, h, rfl⟩
  have hall {i j : Option ι} {g : G} (h : NormalizedWord D i j g) : g ∈ H := by
    induction h with
    | empty => exact H.one_mem
    | edge h =>
      cases h with
      | graphGraph _ hik hjk => exact H.mul_mem (H.inv_mem (hd _ _ hjk)) (hd _ _ hik)
      | verticalCenter => exact H.one_mem
      | toVertical hik => exact hd _ _ hik
      | fromVertical hjk => exact H.inv_mem (hd _ _ hjk)
    | comp _ _ ih₁ ih₂ => exact H.mul_mem ih₂ ih₁
  apply le_antisymm
  · intro g hg
    exact hall hg
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, h, rfl⟩
    change NormalizedWord D base base (D i j h)
    have hzero : NormalizedWord D none (some z) 1 := by
      simpa only [hz, inv_one] using NormalizedWord.edge (NormalizedEdge.fromVertical (D := D) hze)
    have hpath (b : Option ι) : NormalizedWord D none b 1 := by
      cases b with
      | none => exact .empty _
      | some a =>
        by_cases h : z = a
        · subst a
          exact hzero
        · simpa only [mul_one] using hzero.comp (.edge (NormalizedEdge.verticalCenter h))
    have hstart : NormalizedWord D base (some i) 1 := by
      simpa only [inv_one, mul_one] using (hpath base).reverse.comp (hpath (some i))
    simpa only [mul_one, one_mul] using
      (hstart.comp (.edge (NormalizedEdge.toVertical h))).comp (hpath base)

end Words

section DifferenceGroup

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ

private theorem finite_normalizedWordGroup_isCyclic {ι : Type*} (M : ι → Mat)
    (z e : ι) (hze : z ≠ e) (h0 : M z = 0) (h1 : M e = 1)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (hodd : Odd (Fintype.card d)) (base : Option ι)
    [Finite (normalizedWordGroup (fun i j h => ProjGenLinGroup.mk (hu i j h).unit) base)] :
    IsCyclic (normalizedWordGroup (fun i j h => ProjGenLinGroup.mk (hu i j h).unit) base) := by
  have : Nonempty d := Fintype.card_pos_iff.mp hodd.pos
  have hz : ProjGenLinGroup.mk (hu z e hze).unit = 1 := by
    apply mk_eq_one_of_scalar_val (a := -1)
    rw [(hu z e hze).unit_spec, h0, h1, zero_sub, neg_one_smul]
  have he := normalizedWordGroup_eq_closure_differences
    (fun i j h => ProjGenLinGroup.mk (hu i j h).unit) z e hze hz base
  change normalizedWordGroup _ base = Subgroup.closure (differenceClasses M hu) at he
  have : Finite (Subgroup.closure (differenceClasses M hu)) := he ▸ inferInstance
  exact he.symm ▸ finite_difference_group_isCyclic M z e h0 h1 hu hodd

end DifferenceGroup

section CoordinateEdges

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)

omit [DecidableEq d] in
private theorem graphGraph_projection_iff {ι : Type*} (M : ι → Mat) (i j k : ι) (x y : Vec) :
    coordinateProjection M (some i) (some j) (some k) x y ↔
    (M j - M k) *ᵥ y = (M i - M k) *ᵥ x := by
  simp only [coordinateProjection, planeVector, Prod.mk_sub_mk, Prod.mk.injEq,
    Matrix.sub_mulVec]
  constructor
  · rintro ⟨v, rfl, h⟩
    rw [Matrix.mulVec_sub] at h
    calc
      _ = (M j *ᵥ y - M i *ᵥ x) + (M i *ᵥ x - M k *ᵥ y) := by abel
      _ = _ := by rw [h]; abel
  · intro h
    refine ⟨y - x, rfl, ?_⟩
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mp (by
      have hz := sub_eq_zero.mpr h
      rw [show (M j *ᵥ y - M i *ᵥ x) - (M k *ᵥ y - M k *ᵥ x) =
        (M j *ᵥ y - M k *ᵥ y) - (M i *ᵥ x - M k *ᵥ x) by abel]
      exact hz)

omit [DecidableEq d] in
private theorem verticalCenter_projection_iff {ι : Type*} (M : ι → Mat) (i j : ι) (x y : Vec) :
    coordinateProjection M (some i) (some j) none x y ↔ y = x := by
  simp [coordinateProjection, planeVector, sub_eq_zero]

omit [DecidableEq d] in
private theorem toVertical_projection_iff {ι : Type*} (M : ι → Mat) (i k : ι) (x y : Vec) :
    coordinateProjection M (some i) none (some k) x y ↔ y = (M i - M k) *ᵥ x := by
  simp only [coordinateProjection, planeVector, Prod.mk_sub_mk, Prod.mk.injEq,
    zero_sub, Matrix.sub_mulVec]
  constructor
  · rintro ⟨v, rfl, h⟩
    rw [Matrix.mulVec_neg] at h
    exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  · intro h
    refine ⟨-x, rfl, ?_⟩
    rw [h, Matrix.mulVec_neg]
    abel

omit [DecidableEq d] in
private theorem fromVertical_projection_iff {ι : Type*} (M : ι → Mat) (j k : ι) (x y : Vec) :
    coordinateProjection M none (some j) (some k) x y ↔ (M j - M k) *ᵥ y = x := by
  simp only [coordinateProjection, planeVector, Prod.mk_sub_mk, Prod.mk.injEq,
    sub_zero, Matrix.sub_mulVec]
  constructor
  · rintro ⟨v, rfl, h⟩
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
  · intro h
    exact ⟨y, rfl, sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))⟩

private theorem mulVec_unit_iff_eq_inv (g : GL d ℂ) (y x : Vec) :
    g.val *ᵥ y = x ↔ y = (g⁻¹).val *ᵥ x := by
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

private theorem normalizedEdge_is_centerProjection {ι : Type*} (M : ι → Mat)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) {i j k : Option ι} {g : PGL(d, ℂ)}
    (h : NormalizedEdge (fun a b hab => ProjGenLinGroup.mk (hu a b hab).unit) i j k g) :
    ∃ A : GL d ℂ, ProjGenLinGroup.mk A = g ∧
      ∀ x y, coordinateProjection M i j k x y ↔ y = A.val *ᵥ x := by
  cases h with
  | graphGraph hij hik hjk =>
    rename_i i j k
    let B := (hu j k hjk).unit
    let C := (hu i k hik).unit
    refine ⟨B⁻¹ * C, by simp [B, C], fun x y => ?_⟩
    rw [graphGraph_projection_iff, ← (hu j k hjk).unit_spec, ← (hu i k hik).unit_spec]
    simpa only [Units.val_mul, ← Matrix.mulVec_mulVec] using
      mulVec_unit_iff_eq_inv B y (C.val *ᵥ x)
  | verticalCenter hij =>
    exact ⟨1, map_one _, fun x y => by simpa using verticalCenter_projection_iff M _ _ x y⟩
  | toVertical hik =>
    refine ⟨(hu _ _ hik).unit, rfl, fun x y => ?_⟩
    rw [(hu _ _ hik).unit_spec]
    exact toVertical_projection_iff M _ _ x y
  | fromVertical hjk =>
    refine ⟨((hu _ _ hjk).unit)⁻¹, map_inv _ _, fun x y => ?_⟩
    rw [fromVertical_projection_iff]
    have hv := mulVec_unit_iff_eq_inv ((hu _ _ hjk).unit) y x
    conv at hv => lhs; rw [(hu _ _ hjk).unit_spec]
    exact hv

theorem normalizedEdge_exists {ι : Type*} (D : ∀ i j : ι, i ≠ j → PGL(d, ℂ))
    {i j k : Option ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ g, NormalizedEdge D i j k g := by
  cases i <;> cases j <;> cases k <;> simp_all only [ne_eq, not_true_eq_false, Option.some.injEq,
    reduceCtorEq, not_false_eq_true]
  · exact ⟨_, .fromVertical hjk⟩
  · exact ⟨_, .toVertical hik⟩
  · exact ⟨_, .verticalCenter hij⟩
  · exact ⟨_, .graphGraph hij hik hjk⟩

private theorem pgl_projectivization_faithful :
    Function.Injective (MulAction.toPermHom PGL(d, ℂ) (ℙ ℂ Vec)) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨a, ha⟩ := pgl_has_sl_lift g
  have hm : Projectivization.PSLAction.toPermHom (K := ℂ) (ι := d) (QuotientGroup.mk a) = 1 := by
    apply Equiv.ext
    intro x
    have he := DFunLike.congr_fun hg x
    rw [← ha] at he
    change (ProjGenLinGroup.mk (SpecialLinearGroup.toGL a) : PGL(d, ℂ)) • x = x at he
    exact he
  have ha0 := ProjectiveSpecialLinearGroup.toPermHom_injective (hm.trans (map_one _).symm)
  calc
    g = ProjectiveSpecialLinearGroup.toPGL (QuotientGroup.mk a) := ha.symm
    _ = 1 := by rw [ha0, map_one]

end CoordinateEdges

section ProjectiveWords

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)
local notation "Pts" => ℙ ℂ Vec

def projectiveEdge {ι : Type*} (M : ι → Mat)
    (i j k : Option ι) (p : Equiv.Perm Pts) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ A : GL d ℂ,
    (∀ x y, coordinateProjection M i j k x y ↔ y = A.val *ᵥ x) ∧
    p = MulAction.toPermHom PGL(d, ℂ) Pts (ProjGenLinGroup.mk A)

theorem normalizedEdge_projective_iff {ι : Type*} (M : ι → Mat)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (i j k : Option ι) (p : Equiv.Perm Pts) :
    projectiveEdge M i j k p ↔
    ∃ g, NormalizedEdge (fun a b h => ProjGenLinGroup.mk (hu a b h).unit) i j k g ∧
      p = MulAction.toPermHom PGL(d, ℂ) Pts g := by
  constructor
  · rintro ⟨hij, hik, hjk, A, hA, rfl⟩
    obtain ⟨g, hg⟩ := normalizedEdge_exists
      (fun a b h => ProjGenLinGroup.mk (hu a b h).unit) hij hik hjk
    obtain ⟨B, hB, hc⟩ := normalizedEdge_is_centerProjection M hu hg
    have he : A = B := by
      apply Units.ext
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro x
      exact (hc x _).mp ((hA x _).mpr rfl)
    exact ⟨g, hg, by rw [he, hB]⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨A, hA, he⟩ := normalizedEdge_is_centerProjection M hu hg
    refine ⟨?_, ?_, ?_, A, he, by rw [hA]⟩ <;> cases hg <;> simp_all

inductive GeometricWord {ι : Type*} (M : ι → Mat) :
    Option ι → Option ι → Equiv.Perm Pts → Prop
  | empty (i) : GeometricWord M i i 1
  | edge {i j k p} : projectiveEdge M i j k p → GeometricWord M i j p
  | comp {i j k p q} : GeometricWord M i j p → GeometricWord M j k q →
      GeometricWord M i k (q * p)

private theorem geometricWord_iff {ι : Type*} (M : ι → Mat)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) {i j : Option ι} {p : Equiv.Perm Pts} :
    GeometricWord M i j p ↔
    ∃ g, NormalizedWord (fun a b h => ProjGenLinGroup.mk (hu a b h).unit) i j g ∧
      p = MulAction.toPermHom PGL(d, ℂ) Pts g := by
  let f := MulAction.toPermHom PGL(d, ℂ) Pts
  constructor
  · intro h
    induction h with
    | empty i => exact ⟨1, .empty i, (map_one f).symm⟩
    | edge h =>
      obtain ⟨g, hg, rfl⟩ := (normalizedEdge_projective_iff M hu _ _ _ _).mp h
      exact ⟨g, .edge hg, rfl⟩
    | comp _ _ ih₁ ih₂ =>
      obtain ⟨g, hg, rfl⟩ := ih₁
      obtain ⟨h, hh, rfl⟩ := ih₂
      exact ⟨h * g, hg.comp hh, (map_mul f h g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    induction hg with
    | empty i =>
      rw [map_one]
      exact .empty i
    | edge h =>
      exact .edge ((normalizedEdge_projective_iff M hu _ _ _ _).mpr ⟨_, h, rfl⟩)
    | comp _ _ ih₁ ih₂ =>
      rw [map_mul]
      exact ih₁.comp ih₂

noncomputable def geometricWordGroup {ι : Type*} (M : ι → Mat)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (base : Option ι) : Subgroup (Equiv.Perm Pts) :=
  (normalizedWordGroup (fun a b h => ProjGenLinGroup.mk (hu a b h).unit) base).map
    (MulAction.toPermHom PGL(d, ℂ) Pts)

theorem mem_geometricWordGroup_iff {ι : Type*} (M : ι → Mat)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (base : Option ι) (p : Equiv.Perm Pts) :
    p ∈ geometricWordGroup M hu base ↔ GeometricWord M base base p := by
  rw [geometricWord_iff M hu]
  change (∃ g, _ ∧ _ = p) ↔ _
  exact exists_congr fun g => and_congr_right fun _ => eq_comm

theorem finite_geometricWordGroup_isCyclic {ι : Type*} (M : ι → Mat)
    (z e : ι) (hze : z ≠ e) (h0 : M z = 0) (h1 : M e = 1)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (hodd : Odd (Fintype.card d)) (base : Option ι)
    [Finite (geometricWordGroup M hu base)] : IsCyclic (geometricWordGroup M hu base) := by
  let T := normalizedWordGroup (fun a b h => ProjGenLinGroup.mk (hu a b h).unit) base
  let eT := Subgroup.equivMapOfInjective T (MulAction.toPermHom PGL(d, ℂ) Pts)
    pgl_projectivization_faithful
  have : Finite (T.map (MulAction.toPermHom PGL(d, ℂ) Pts)) :=
    ‹Finite (geometricWordGroup M hu base)›
  have : Finite T := Finite.of_injective _ eT.injective
  have : IsCyclic T := finite_normalizedWordGroup_isCyclic M z e hze h0 h1 hu hodd base
  exact isCyclic_of_surjective eT.toMonoidHom eT.surjective

end ProjectiveWords

end SkewPlaneProjections
