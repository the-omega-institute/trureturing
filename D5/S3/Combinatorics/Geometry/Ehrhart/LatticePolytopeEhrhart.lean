/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries]
   utility: none
   digest: The first Ehrhart numerator coefficient detects when a lattice polytope is an empty simplex. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.SimplexEhrhartSeries
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
open Finset PowerSeries
open scoped BigOperators PowerSeries Pointwise
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

abbrev ZPoint (d : ℕ) := Fin d → ℤ
abbrev RPoint (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- A lattice polytope in coordinates of its own affine lattice. -/
structure LatticePolytope (d : ℕ) where
  generators : Finset (ZPoint d)
  spans : affineSpan ℝ (castVector '' (generators : Set (ZPoint d))) = ⊤

def LatticePolytope.carrier (P : LatticePolytope d) : Set (RPoint d) :=
  convexHull ℝ (castVector '' (P.generators : Set (ZPoint d)))

def DilatePoints (S : Set (RPoint d)) (m : ℕ) :=
  {z : ZPoint d // castVector z ∈ (m : ℝ) • S}

def ehrhart (S : Set (RPoint d)) (m : ℕ) : ℕ :=
  Nat.card (DilatePoints S m)

private theorem castVector_injective : Function.Injective (castVector (ι := Fin d)) :=
  fun _ _ e => funext fun i => Int.cast_injective (α := ℝ) (congrFun e i)

private theorem finite_dilatePoints (S : Set (RPoint d)) (hS : IsCompact S) (m : ℕ) :
    Finite (DilatePoints S m) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : RPoint d)).mp
    (hS.smul (m : ℝ)).isBounded
  obtain ⟨N, hN⟩ := exists_nat_gt r
  let f (z : DilatePoints S m) (i : Fin d) : Set.Icc (-(N : ℤ)) (N : ℤ) :=
    ⟨z.val i, by
      have hn : ‖castVector z.val‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr z.property
      have hc : |(z.val i : ℝ)| ≤ (N : ℝ) := (norm_le_pi_norm (castVector z.val) i).trans (hn.trans hN.le)
      obtain ⟨hl, hu⟩ := abs_le.mp hc
      exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩⟩
  exact Finite.of_injective f (fun z w e => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun e i)))

private theorem ehrhart_zero (S : Set (RPoint d)) (hne : S.Nonempty) : ehrhart S 0 = 1 := by
  have hs : (0 : ℝ) • S = {0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp
    · intro hx
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, by simpa using hx.symm⟩
  have hz : castVector (0 : ZPoint d) = 0 := by ext i; simp [castVector]
  have : Unique (DilatePoints S 0) :=
    { default := ⟨0, by simp [hs, hz]⟩
      uniq := fun z => Subtype.ext (castVector_injective (by
        rw [hz]
        simpa [hs] using z.property)) }
  exact Nat.card_unique

private theorem hStar_one (S : Set (RPoint d)) (hne : S.Nonempty) :
    coeff 1 (hStar d (ehrhart S)) = (ehrhart S 1 : ℤ) - (d + 1 : ℕ) := by
  have hc : constantCoeff (1 - X : ℤ⟦X⟧) = 1 := by simp
  have hp : constantCoeff ((1 - X : ℤ⟦X⟧) ^ (d + 1)) = 1 := by rw [map_pow, hc, one_pow]
  rw [hStar, coeff_one_mul, coeff_one_pow, hp, hc, ← coeff_zero_eq_constantCoeff,
    coeff_mk, coeff_mk, ehrhart_zero S hne]
  simp [coeff_X]
  ring

/-- The degree-one numerator coefficient vanishes exactly when the polytope
    is a simplex whose vertices are all of its integral points. -/
theorem simplex_of_hStar_one_zero (P : LatticePolytope d) :
    coeff 1 (hStar d (ehrhart P.carrier)) = 0 ↔
      ∃ v : Vertices d → ZPoint d, AffineIndependent ℝ (castVector ∘ v) ∧
        P.carrier = convexHull ℝ (Set.range (castVector ∘ v)) ∧
        {z : ZPoint d | castVector z ∈ P.carrier} = Set.range v := by
  classical
  constructor
  · intro h₁
    let R := castVector '' (P.generators : Set (ZPoint d))
    obtain ⟨s, hsR, hsSpan, hsInd⟩ := exists_affineIndependent ℝ (RPoint d) R
    have hSpan : affineSpan ℝ s = ⊤ := hsSpan.trans P.spans
    have : Finite s := ((P.generators.finite_toSet.image castVector).subset hsR).to_subtype
    let := Fintype.ofFinite s
    have hsRange : Set.range (Subtype.val : s → RPoint d) = s := Subtype.range_coe
    have hsCard : Fintype.card s = d + 1 := by
      have ht : affineSpan ℝ (Set.range (Subtype.val : s → RPoint d)) = ⊤ := by
        rwa [hsRange]
      have h := (hsInd.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp ht
      simpa [RPoint] using h
    have hne : P.carrier.Nonempty := by
      have : Nonempty s := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x⟩ := this
      exact ⟨x.val, subset_convexHull ℝ R (hsR x.property)⟩
    have hcard : ehrhart P.carrier 1 = d + 1 := by
      rw [hStar_one P.carrier hne] at h₁
      exact_mod_cast (sub_eq_zero.mp h₁)
    have hcompact : IsCompact P.carrier :=
      (P.generators.finite_toSet.image castVector).isCompact_convexHull ℝ
    have := finite_dilatePoints P.carrier hcompact 1
    let f : s → DilatePoints P.carrier 1 := fun x =>
      ⟨(hsR x.property).choose, by
        have hx := (hsR x.property).choose_spec
        change (hsR x.property).choose ∈ P.generators ∧ _ at hx
        change castVector (hsR x.property).choose ∈ ((1 : ℕ) : ℝ) • convexHull ℝ R
        rw [Nat.cast_one, one_smul, hx.2]
        exact subset_convexHull ℝ R (hsR x.property)⟩
    have hf (x : s) : castVector (f x).val = x.val := (hsR x.property).choose_spec.2
    have hinj : Function.Injective f := fun x y e =>
      Subtype.ext ((hf x).symm.trans ((congrArg (fun p : DilatePoints P.carrier 1 => castVector p.val) e).trans (hf y)))
    have hsurj : Function.Surjective f := by
      let := Fintype.ofFinite (DilatePoints P.carrier 1)
      apply (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, hsCard.trans ((Nat.card_eq_fintype_card.symm.trans hcard).symm)⟩ |>.2
    have hsEq : s = R := by
      apply Set.Subset.antisymm hsR
      rintro _ ⟨z, hz, rfl⟩
      have hp : castVector z ∈ ((1 : ℕ) : ℝ) • P.carrier := by
        change castVector z ∈ ((1 : ℕ) : ℝ) • convexHull ℝ R
        rw [Nat.cast_one, one_smul]
        exact subset_convexHull ℝ R ⟨z, hz, rfl⟩
      obtain ⟨x, hx⟩ := hsurj ⟨z, hp⟩
      have he := hf x
      rw [hx] at he
      exact he.symm ▸ x.property
    let e : Vertices d ≃ s := (Fintype.equivFinOfCardEq hsCard).symm
    let v : Vertices d → ZPoint d := fun i => (f (e i)).val
    have he : castVector ∘ v = Subtype.val ∘ e := funext fun i => hf (e i)
    have hr : Set.range (castVector ∘ v) = s := by
      rw [he, Set.range_comp, e.surjective.range_eq, Set.image_univ, hsRange]
    refine ⟨v, he ▸ hsInd.comp_embedding e.toEmbedding, ?_, ?_⟩
    · rw [hr, hsEq]
      rfl
    · ext z
      constructor
      · intro hz
        have hp : castVector z ∈ ((1 : ℕ) : ℝ) • P.carrier := by simpa using hz
        obtain ⟨x, hx⟩ := hsurj ⟨z, hp⟩
        exact ⟨e.symm x, by simpa [v] using congrArg Subtype.val hx⟩
      · rintro ⟨i, rfl⟩
        simpa [v] using (f (e i)).property
  · rintro ⟨v, hv, hP, hpoints⟩
    have hmem (i : Vertices d) : castVector (v i) ∈ P.carrier := by
      have hi : v i ∈ ({z : ZPoint d | castVector z ∈ P.carrier} : Set (ZPoint d)) := by
        rw [hpoints]
        exact ⟨i, rfl⟩
      exact hi
    let f : Vertices d → DilatePoints P.carrier 1 := fun i => ⟨v i, by simpa using hmem i⟩
    have hinj : Function.Injective f := fun i j hij =>
      hv.injective (congrArg (fun z : DilatePoints P.carrier 1 => castVector z.val) hij)
    have hsurj : Function.Surjective f := by
      intro z
      have hz : z.val ∈ ({z : ZPoint d | castVector z ∈ P.carrier} : Set (ZPoint d)) := by
        simpa using z.property
      rw [hpoints] at hz
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, Subtype.ext hi⟩
    have hcard : ehrhart P.carrier 1 = d + 1 :=
      (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm).trans (Nat.card_fin _)
    have hne : P.carrier.Nonempty := ⟨castVector (v 0), hmem 0⟩
    rw [hStar_one P.carrier hne, hcard]
    exact sub_self _

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
