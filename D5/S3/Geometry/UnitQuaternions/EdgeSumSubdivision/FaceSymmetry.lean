/- GID: D5/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/FaceSymmetry
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/EdgeSumSubdivision/FaceSymmetry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A coordinate permutation preserves the vertex set of an iterated edge-sum face exactly when it fixes every corner label of the address, so the symmetry group is a symmetric group on the absent labels. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.ReduceOption

/-!
# Coordinate symmetries of iterated edge-sum faces

Permuting the coordinates of `ℤ^ι` permutes the faces of the subdivision: it relabels a face and
the corner letters of its address. A permutation that fixes the corner labels of an address
therefore preserves the vertex set of the face. For the converse, a permutation `σ` of the
coordinates that preserves the vertex set permutes the labels by some `ρ`. Coordinate permutations
preserve lengths, and by the edge law a vertex whose label occurs in the address is the only vertex
of its length. So `ρ` fixes the labels in the address, and `σ` and `ρ` agree on all vertices of
the face. These vertices determine the root, which gives `σ = ρ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry

open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw
open D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.IntegralEdgeLaw

open private face_cons face_map map_eq_zero_of_face from
  D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.GapLaw

variable {ι : Type*}

/-- The coordinate permutation `eᵢ ↦ e_{σ i}` of `ℤ^ι`. -/
private def permute (σ : Equiv.Perm ι) : (ι → ℤ) →+ (ι → ℤ) where
  toFun x := x ∘ σ.symm
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma permute_standardRoot [DecidableEq ι] (σ : Equiv.Perm ι) (i : ι) :
    permute σ (standardRoot i) = standardRoot (σ i) := by
  funext k
  simp only [permute, standardRoot, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

variable [Fintype ι]

private lemma form_permute (t : ℕ) (σ : Equiv.Perm ι) (x y : ι → ℤ) :
    form t (permute σ x) (permute σ y) = form t x y := by
  simp only [form, permute, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply]
  rw [Equiv.sum_comp σ.symm x, Equiv.sum_comp σ.symm y, Equiv.sum_comp σ.symm fun i => x i * y i]

variable [DecidableEq ι]

private lemma child_relabel {M : Type*} [AddCommGroup M] (σ : Equiv.Perm ι) (v : ι → M)
    (a : Option ι) (i : ι) :
    child (fun k => v (σ.symm k)) (a.map σ) (σ i) = child v a i := by
  cases a with
  | none => simp [child, Equiv.sum_comp σ.symm v]
  | some j => simp [child]

private lemma face_relabel {M : Type*} [AddCommGroup M] (σ : Equiv.Perm ι) (v : ι → M)
    (w : List (Option ι)) (i : ι) :
    face (fun k => v (σ.symm k)) (w.map (Option.map σ)) (σ i) = face v w i := by
  induction w generalizing v with
  | nil => simp [face]
  | cons a w ih =>
    have h : child (fun k => v (σ.symm k)) (a.map σ) = fun k => child v a (σ.symm k) := by
      funext k
      obtain ⟨l, rfl⟩ := σ.surjective k
      rw [child_relabel, σ.symm_apply_apply]
    rw [List.map_cons, face_cons, face_cons, h, ih]

/-- Permuting the coordinates of a face permutes its labels and the letters of its address. -/
private lemma permute_face (σ : Equiv.Perm ι) (w : List (Option ι)) (i : ι) :
    permute σ (face standardRoot w i) = face standardRoot (w.map (Option.map σ)) (σ i) := by
  have h : (standardRoot : ι → ι → ℤ) =
      fun k => (fun l => permute σ (standardRoot l)) (σ.symm k) := by
    funext k
    change _ = permute σ (standardRoot (σ.symm k))
    rw [permute_standardRoot, σ.apply_symm_apply]
  conv_rhs => rw [h]
  rw [face_relabel σ fun l => permute σ (standardRoot l), face_map]

private lemma permute_face_of_fixes {σ : Equiv.Perm ι} {w : List (Option ι)}
    (h : ∀ k, some k ∈ w → σ k = k) (i : ι) :
    permute σ (face standardRoot w i) = face standardRoot w (σ i) := by
  have hw : w.map (Option.map σ) = w := by
    conv_rhs => rw [← List.map_id w]
    refine List.map_congr_left fun a ha => ?_
    cases a with
    | none => rfl
    | some k => simp [h k ha]
  rw [permute_face, hw]

private lemma face_injective (w : List (Option ι)) :
    Function.Injective (face (standardRoot : ι → ι → ℤ) w) := by
  intro i j h
  by_contra hij
  have h1 := ((form_edge_law 0 w hij).2.2.1 (by rw [h])).1
  rw [h, sub_self] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ (by decide))
  have := congrFun h2 i
  simp [standardRoot, hij] at this

private lemma image_face_iff (w : List (Option ι)) (σ : Equiv.Perm ι) :
    permute σ '' Set.range (face standardRoot w) = Set.range (face standardRoot w) ↔
      ∀ k, some k ∈ w → σ k = k := by
  rw [← Set.range_comp]
  constructor
  · intro hσ
    rcases subsingleton_or_nontrivial ι with hι | hι
    · exact fun k _ => Subsingleton.elim _ _
    have hex : ∀ i, ∃ j, face standardRoot w j = permute σ (face standardRoot w i) :=
      fun i => by
        have : permute σ (face standardRoot w i) ∈
            Set.range (face (standardRoot : ι → ι → ℤ) w) := hσ ▸ Set.mem_range_self i
        exact this
    choose τ hτ using hex
    have hinj : Function.Injective τ := by
      intro i j hij
      have h := (hτ i).symm.trans ((congrArg _ hij).trans (hτ j))
      apply face_injective w
      funext k
      simpa [permute] using congrFun h (σ k)
    let ρ : Equiv.Perm ι := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
    have hfix : ∀ k, some k ∈ w → ρ k = k := by
      intro k hk
      by_contra hne
      have hN := (form_edge_law 0 w (i := ρ k) (j := k) hne).2.1.mp (by
        change form 0 (face standardRoot w (τ k)) (face standardRoot w (τ k)) = _
        rw [hτ, form_permute])
      exact hN.2 hk
    have hzero := map_eq_zero_of_face (permute σ - permute ρ) w
      (v := standardRoot) (fun i => by
        rw [AddMonoidHom.sub_apply, permute_face_of_fixes hfix, ← hτ]
        exact sub_self _)
    have hσρ : ∀ i, σ i = ρ i := by
      intro i
      have h := hzero i
      rw [AddMonoidHom.sub_apply, permute_standardRoot, permute_standardRoot, sub_eq_zero] at h
      by_contra hne
      have := congrFun h (σ i)
      simp [standardRoot, hne] at this
    exact fun k hk => (hσρ k).trans (hfix k hk)
  · intro h
    have : (permute σ ∘ face standardRoot w) = face standardRoot w ∘ σ :=
      funext fun i => permute_face_of_fixes h i
    rw [this, σ.surjective.range_comp]

/-- **Symmetry of a face.** The coordinate permutation `eᵢ ↦ e_{σ i}` maps the vertex set of the
face at the address `w` onto itself exactly when `σ` fixes every corner label that occurs in `w`.
If `r` different corner labels occur, there are `(|ι| - r)!` such permutations. For a triangle the
number is `6` for `r = 0`, `2` for `r = 1`, and `1` for `r = 2` and `r = 3`. -/
theorem face_symmetry (w : List (Option ι)) :
    let F : Set (ι → ℤ) := Set.range (face standardRoot w)
    (∀ σ : Equiv.Perm ι, (fun x : ι → ℤ => x ∘ σ.symm) '' F = F ↔ ∀ k, some k ∈ w → σ k = k) ∧
      Nat.card {σ : Equiv.Perm ι // (fun x : ι → ℤ => x ∘ σ.symm) '' F = F} =
        (Fintype.card ι - w.reduceOption.toFinset.card).factorial := by
  intro F
  refine ⟨image_face_iff w, ?_⟩
  have e : {σ : Equiv.Perm ι // (fun x : ι → ℤ => x ∘ σ.symm) '' F = F} ≃
      {f : Equiv.Perm ι // ∀ a, ¬ a ∉ w.reduceOption.toFinset → f a = a} :=
    Equiv.subtypeEquivRight fun σ => by
      refine (image_face_iff w σ).trans ?_
      simp [List.mem_toFinset, List.reduceOption_mem_iff]
  rw [Nat.card_congr (e.trans (Equiv.Perm.subtypeEquivSubtypePerm _).symm),
    Nat.card_eq_fintype_card, Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

end D5.S3.Geometry.UnitQuaternions.EdgeSumSubdivision.FaceSymmetry
