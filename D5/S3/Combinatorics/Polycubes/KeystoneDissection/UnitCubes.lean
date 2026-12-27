/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/UnitCubes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unit cubes in any position filling a region with integral boundary are lattice cubes. -/

/-
admission_basis: escape-witness
exists_eq_int_cube: content.  escape_witness: a generic line in the direction of a facet normal
  would never leave the region.  The two steps of its proof are used by CongruentChairs.
box_filled_by_cubes: content.  escape_witness: a generic line parallel to an axis meets the box in a
  segment composed of unit segments.  Its form for framed cubes is used by CongruentScales.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic

/-!
# Unit cubes in arbitrary position that fill a region without lines

A set of unit cubes of `ℝ^d` in arbitrary position, with disjoint interiors, fills a region that
contains no straight line. If two classes of cubes meet in a set that is null for a generic line
of some direction, such a line stays in one class; as it leaves the region, one class is empty.

* `exists_eq_int_cube`: if every boundary point of the region has an integer coordinate, all cubes
  are lattice cubes.
* `box_filled_by_cubes`: a box filled by unit cubes has integer sides, and the cubes are lattice
  cubes.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Isometric copies of unit cubes -/

section Geometry

open MeasureTheory Metric
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The unit cube with frame `A` and offset `t`. -/
private def frameCube (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (t : Fin d → ℝ) : Set 𝔼 :=
  {p | ∀ i, t i ≤ A p i ∧ A p i ≤ t i + 1}

/-- The normal vector of the `i`-th pair of facets of a cube with frame `A`. -/
private noncomputable def normal (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (i : Fin d) : 𝔼 :=
  A.symm (EuclideanSpace.single i 1)

private theorem inner_normal (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (i : Fin d) (p : 𝔼) : ⟪normal A i, p⟫ = A p i := by
  rw [normal, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
    EuclideanSpace.inner_single_left]
  simp

private theorem apply_normal (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (i j : Fin d) :
    A (normal A i) j = if j = i then 1 else 0 := by
  simp [normal]

private theorem norm_normal (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (i : Fin d) : ‖normal A i‖ = 1 := by
  simp [normal]

private theorem ball_subset_frameCube (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (t : Fin d → ℝ) :
    ball (A.symm (WithLp.toLp 2 fun i => t i + 1 / 2)) (1 / 2) ⊆ frameCube A t := by
  intro p hp i
  rw [mem_ball, dist_eq_norm, ← A.norm_map] at hp
  have h := (PiLp.norm_apply_le _ i).trans_lt hp
  rw [map_sub, A.apply_symm_apply, PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h
  dsimp only at h
  constructor <;> linarith [h.1, h.2]

/-- A unit cube has interior points. -/
private theorem interior_frameCube_nonempty (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (t : Fin d → ℝ) :
    (interior (frameCube A t)).Nonempty :=
  ⟨_, interior_maximal (ball_subset_frameCube A t) isOpen_ball (mem_ball_self (by norm_num))⟩

/-- The coordinates of a point in a frame depend continuously on the point. -/
private theorem continuous_frame (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (i : Fin d) : Continuous fun p => A p i := by
  simp only [← inner_normal]
  exact continuous_const.inner continuous_id

private theorem isClosed_frameCube (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (t : Fin d → ℝ) : IsClosed (frameCube A t) := by
  simp only [frameCube, ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_frame A i)).inter
    (isClosed_le (continuous_frame A i) continuous_const)

private theorem convex_frameCube (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (t : Fin d → ℝ) : Convex ℝ (frameCube A t) := by
  intro p hp q hq a b ha hb hab i
  have h1 := hp i
  have h2 := hq i
  rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have h3 := mul_nonneg ha (sub_nonneg.2 h1.1)
  have h4 := mul_nonneg ha (sub_nonneg.2 h1.2)
  have h5 := mul_nonneg hb (sub_nonneg.2 h2.1)
  have h6 := mul_nonneg hb (sub_nonneg.2 h2.2)
  obtain rfl : b = 1 - a := by linarith
  constructor <;> nlinarith

private theorem frameCube_subset_closure_interior (A : 𝔼 ≃ₗᵢ[ℝ] 𝔼) (t : Fin d → ℝ) :
    frameCube A t ⊆ closure (interior (frameCube A t)) := by
  rw [(convex_frameCube A t).closure_interior_eq_closure_of_nonempty_interior
    (interior_frameCube_nonempty A t)]
  exact subset_closure

/-- A point of a cube that is not an interior point lies on a facet. -/
private theorem exists_face {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {t : Fin d → ℝ} {p : 𝔼} (hp : p ∈ frameCube A t)
    (hi : p ∉ interior (frameCube A t)) : ∃ i, A p i = t i ∨ A p i = t i + 1 := by
  by_contra hcon
  push Not at hcon
  refine hi (interior_maximal (t := {q | ∀ i, t i < A q i ∧ A q i < t i + 1}) ?_ ?_ ?_)
  · exact fun q hq i => ⟨(hq i).1.le, (hq i).2.le⟩
  · simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_frame A i)).inter
      (isOpen_lt (continuous_frame A i) continuous_const)
  · exact fun i => ⟨lt_of_le_of_ne (hp i).1 (hcon i).1.symm, lt_of_le_of_ne (hp i).2 (hcon i).2⟩

private theorem notMem_interior_of_disjoint {S T : Set 𝔼} (hT : T ⊆ closure (interior T))
    (h : Disjoint (interior S) (interior T)) {p : 𝔼} (hp : p ∈ T) : p ∉ interior S := by
  intro hS
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (hT hp) _ isOpen_interior hS
  exact Set.disjoint_left.1 h hq hq'

private theorem norm_sub_le_of_mem_frameCube {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {t : Fin d → ℝ} {p q : 𝔼}
    (hp : p ∈ frameCube A t) (hq : q ∈ frameCube A t) : ‖p - q‖ ≤ d + 1 := by
  rw [← A.norm_map]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖A (p - q) i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hp i
        have h2 := hq i
        rw [map_sub, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [h1.1, h1.2, h2.1, h2.2]
    _ = d := by simp
    _ ≤ (d + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Unit cubes with disjoint interiors: only finitely many of them meet a ball. -/
private theorem finite_meet_ball {𝒞 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) (p : 𝔼) :
    {C ∈ 𝒞 | (C ∩ ball p 1).Nonempty}.Finite := by
  let B : Set 𝔼 := closedBall p (d + 2)
  let I := {C : Set 𝔼 // C ∈ 𝒞 ∧ C ⊆ B}
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion (volume : Measure 𝔼)
    (ε := volume (ball (0 : 𝔼) (1 / 2))) (measure_ball_pos _ _ (by norm_num))
    (As := fun C : I => interior C.1) (fun C => isOpen_interior.measurableSet)
    (fun C C' hne => hdis C.2.1 C'.2.1 fun h => hne (Subtype.ext h))
    (ne_top_of_le_ne_top (isCompact_closedBall p (d + 2 : ℝ)).measure_ne_top
      (measure_mono (iUnion_subset fun C => interior_subset.trans C.2.2)))
  have hall : {C : I | volume (ball (0 : 𝔼) (1 / 2)) ≤ volume (interior C.1)} = univ := by
    refine eq_univ_of_forall fun C => ?_
    obtain ⟨A, t, hC⟩ := h𝒞 C.1 C.2.1
    have h1 := measure_mono (μ := (volume : Measure 𝔼))
      (interior_maximal (ball_subset_frameCube A t) isOpen_ball)
    rw [Measure.addHaar_ball_center] at h1
    rw [mem_ofPred_eq, hC]
    exact h1
  rw [hall] at hfin
  refine (hfin.image Subtype.val).subset ?_
  rintro C ⟨hC, q, hqC, hq⟩
  refine ⟨⟨C, hC, fun r hr => ?_⟩, mem_univ _, rfl⟩
  obtain ⟨A, t, rfl⟩ := h𝒞 C hC
  have h1 := norm_sub_le_of_mem_frameCube hr hqC
  rw [mem_ball, dist_eq_norm] at hq
  rw [mem_closedBall, dist_eq_norm]
  calc ‖r - p‖ = ‖(r - q) + (q - p)‖ := by congr 1; abel
    _ ≤ ‖r - q‖ + ‖q - p‖ := norm_add_le _ _
    _ ≤ d + 2 := by linarith

private theorem isClosed_sUnion_cubes {𝒞 𝒰 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) (h𝒰 : 𝒰 ⊆ 𝒞) :
    IsClosed (⋃₀ 𝒰) := by
  rw [sUnion_eq_iUnion]
  refine LocallyFinite.isClosed_iUnion (fun p => ?_) fun C => ?_
  · refine ⟨ball p 1, ball_mem_nhds p one_pos, ?_⟩
    refine Set.Finite.of_finite_image ((finite_meet_ball h𝒞 hdis p).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨h𝒰 C.2, hC⟩
  · obtain ⟨A, t, h⟩ := h𝒞 C.1 (h𝒰 C.2)
    rw [h]
    exact isClosed_frameCube A t

private theorem countable_cubes {𝒞 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) : 𝒞.Countable := by
  have : 𝒞.PairwiseDisjoint interior := hdis
  refine this.countable_of_isOpen (fun _ _ => isOpen_interior) fun C hC => ?_
  obtain ⟨A, t, rfl⟩ := h𝒞 C hC
  exact interior_frameCube_nonempty A t

/-! ### Generic lines -/

private theorem hyperplane_null {w : 𝔼} (hw : w ≠ 0) (c : ℝ) :
    volume {p : 𝔼 | ⟪w, p⟫ = c} = 0 := by
  by_cases h : ∃ q : 𝔼, ⟪w, q⟫ = c
  · obtain ⟨q, hq⟩ := h
    have h1 : {p : 𝔼 | ⟪w, p⟫ = c} =
        (fun p => p + -q) ⁻¹' ((innerSL ℝ w).toLinearMap.ker : Set 𝔼) := by
      ext p
      change ⟪w, p⟫ = c ↔ ⟪w, p + -q⟫ = 0
      rw [inner_add_right, inner_neg_right, hq]
      constructor <;> intro h <;> linarith
    rw [h1, measure_preimage_add_right]
    refine Measure.addHaar_submodule _ _ fun h2 => hw ?_
    have : w ∈ (innerSL ℝ w).toLinearMap.ker := h2 ▸ Submodule.mem_top
    simpa using this
  · convert measure_empty (μ := (volume : Measure 𝔼))
    exact eq_empty_of_forall_notMem fun p hp => h ⟨p, hp⟩

/-- The points from which direction `n` leads into the intersection of two hyperplanes form a null
set, unless both hyperplanes are transversal to `n` and parallel. -/
private theorem shadow_null {n a a' : 𝔼} (c c' : ℝ)
    (h : (⟪a, n⟫ = 0 ∧ a ≠ 0) ∨ ⟪a, n⟫ • a' ≠ ⟪a', n⟫ • a) :
    volume {p : 𝔼 | ∃ s : ℝ, ⟪a, p + s • n⟫ = c ∧ ⟪a', p + s • n⟫ = c'} = 0 := by
  rcases h with ⟨h0, ha⟩ | h
  · refine measure_mono_null ?_ (hyperplane_null ha c)
    rintro p ⟨s, h1, -⟩
    simpa [inner_add_right, inner_smul_right, h0] using h1
  · refine measure_mono_null ?_ (hyperplane_null (sub_ne_zero.2 h) (⟪a, n⟫ * c' - ⟪a', n⟫ * c))
    rintro p ⟨s, h1, h2⟩
    simp only [inner_add_right, inner_smul_right] at h1 h2
    simp only [mem_ofPred_eq, inner_sub_left, inner_smul_left, ← h1, ← h2]
    simp only [RCLike.conj_to_real]
    ring

/-- A line covered by two closed sets without a common point on it lies in one of them. -/
private theorem line_dichotomy {U V : Set 𝔼} (hU : IsClosed U) (hV : IsClosed V) {p n : 𝔼}
    (hc : ∀ s : ℝ, p + s • n ∈ U ∨ p + s • n ∈ V)
    (hd : ∀ s : ℝ, ¬ (p + s • n ∈ U ∧ p + s • n ∈ V)) :
    (∀ s : ℝ, p + s • n ∈ U) ∨ ∀ s : ℝ, p + s • n ∈ V := by
  have hcont : Continuous fun s : ℝ => p + s • n := by fun_prop
  have h1 := hU.preimage hcont
  have h2 := hV.preimage hcont
  have h3 : ((fun s : ℝ => p + s • n) ⁻¹' U)ᶜ = (fun s : ℝ => p + s • n) ⁻¹' V := by
    ext s
    simp only [mem_compl_iff, mem_preimage]
    exact ⟨(hc s).resolve_left, fun h h' => hd s ⟨h', h⟩⟩
  have h4 : IsClopen ((fun s : ℝ => p + s • n) ⁻¹' U) :=
    ⟨h1, by rw [← isClosed_compl_iff, h3]; exact h2⟩
  rcases isClopen_iff.1 h4 with h | h
  · right
    intro s
    refine (hc s).resolve_left fun hs => ?_
    have : s ∈ (fun s : ℝ => p + s • n) ⁻¹' U := hs
    rw [h] at this
    exact this
  · left
    intro s
    have : s ∈ (fun s : ℝ => p + s • n) ⁻¹' U := h ▸ mem_univ s
    exact this

/-- A nonempty open set contains a point outside a given null set. -/
private theorem exists_generic {N W : Set 𝔼} (hN : volume N = 0) (hW : IsOpen W)
    (hne : W.Nonempty) :
    ∃ p ∈ W, p ∉ N := by
  by_contra h
  push Not at h
  exact (hW.measure_pos volume hne).ne' (measure_mono_null h hN)

end Geometry

/-! ### Cubes that fill a region without lines are lattice cubes -/

section Lattice

open MeasureTheory Metric
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- A subset of `R` has no interior point on the boundary of `R`. -/
private theorem notMem_interior_of_closure_compl {R C : Set 𝔼} (hC : C ⊆ R) {q : 𝔼}
    (hq : q ∈ closure Rᶜ) : q ∉ interior C := by
  intro h
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.1 hq _ isOpen_interior h
  exact hr' (hC (interior_subset hr))

private theorem inner_single_one (j : Fin d) (p : 𝔼) :
    ⟪(EuclideanSpace.single j 1 : 𝔼), p⟫ = p j := by
  rw [EuclideanSpace.inner_single_left]; simp

/-- All facets of the cubes are perpendicular to coordinate axes. -/
private theorem axes_aligned {𝒞 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {R : Set 𝔼}
    (hcov : ⋃₀ 𝒞 = R) (hline : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ R) {S : Set ℝ}
    (hS : S.Countable) (hfr : ∀ p ∈ R, p ∈ closure Rᶜ → ∃ i, p i ∈ S) {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼}
    {t : Fin d → ℝ} (hA : frameCube A t ∈ 𝒞) (i : Fin d) :
    ∃ j, normal A i = EuclideanSpace.single j 1 ∨ normal A i = -EuclideanSpace.single j 1 := by
  by_contra hcon
  push Not at hcon
  set n := normal A i with hn
  have hn1 : ‖n‖ = 1 := norm_normal A i
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn1
  let 𝒰 : Set (Set 𝔼) := {C ∈ 𝒞 | ∃ B s, C = frameCube B s ∧ ∃ k, normal B k = n ∨ normal B k = -n}
  have h𝒰 : 𝒰 ⊆ 𝒞 := fun C hC => hC.1
  choose B s hBC k hk using fun C : 𝒰 => C.2.2
  choose B' s' hBC' using fun C : ↥(𝒞 \ 𝒰) => h𝒞 C.1 C.2.1
  have hcount := countable_cubes h𝒞 hdis
  have : Countable 𝒰 := (hcount.mono h𝒰).to_subtype
  have : Countable ↥(𝒞 \ 𝒰) := (hcount.mono sdiff_subset).to_subtype
  have : Countable S := hS.to_subtype
  let ι := 𝒰 × Fin d × Bool
  let κ := (↥(𝒞 \ 𝒰) × Fin d × Bool) ⊕ (Fin d × S)
  let a : ι → 𝔼 := fun x => normal (B x.1) x.2.1
  let c : ι → ℝ := fun x => if x.2.2 then s x.1 x.2.1 + 1 else s x.1 x.2.1
  let a' : κ → 𝔼 := Sum.elim (fun x => normal (B' x.1) x.2.1)
    fun x => EuclideanSpace.single x.1 1
  let c' : κ → ℝ := Sum.elim (fun x => if x.2.2 then s' x.1 x.2.1 + 1 else s' x.1 x.2.1)
    fun x => x.2.1
  have ha' : ∀ y, ‖a' y‖ = 1 ∧ a' y ≠ n ∧ a' y ≠ -n := by
    rintro (⟨C, j, b⟩ | ⟨j, x⟩)
    · refine ⟨norm_normal _ _, fun h => ?_, fun h => ?_⟩
      · exact C.2.2 ⟨C.2.1, _, _, hBC' C, j, Or.inl h⟩
      · exact C.2.2 ⟨C.2.1, _, _, hBC' C, j, Or.inr h⟩
    · refine ⟨by simp [a'], fun h => (hcon j).1 h.symm, fun h => (hcon j).2 ?_⟩
      simp only [a', Sum.elim_inr] at h
      rw [h, neg_neg]
  have hgood : ∀ x y, (⟪a x, n⟫ = 0 ∧ a x ≠ 0) ∨ ⟪a x, n⟫ • a' y ≠ ⟪a' y, n⟫ • a x := by
    rintro ⟨C, j, b⟩ y
    by_cases hj : j = k C
    · right
      obtain ⟨h1, h2, h3⟩ := ha' y
      have key : a' y ≠ ⟪a' y, n⟫ • n := by
        intro h
        have h4 := congrArg norm h
        rw [norm_smul, hn1, h1, mul_one, Real.norm_eq_abs] at h4
        rcases eq_or_eq_neg_of_abs_eq h4.symm with h5 | h5
        · rw [h5, one_smul] at h; exact h2 h
        · rw [h5, neg_one_smul] at h; exact h3 h
      subst hj
      have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
      rcases hk C with h4 | h4
      · simp only [a, h4, hnn, one_smul]
        exact key
      · simp only [a, h4, inner_neg_left, hnn, smul_neg, neg_smul, one_smul]
        exact fun h => key (neg_injective h)
    · left
      have h0 : ⟪normal (B C) j, normal (B C) (k C)⟫ = 0 := by
        rw [inner_normal, apply_normal, ite_eq_right hj]
      refine ⟨?_, fun h => ?_⟩
      · rcases hk C with h4 | h4
        · rw [← h4]; exact h0
        · rw [← neg_eq_iff_eq_neg.2 h4, inner_neg_right]
          simp only [a, h0, neg_zero]
      · have := norm_normal (B C) j
        simp only [a] at h
        rw [h, norm_zero] at this
        exact zero_ne_one this
  let N : Set 𝔼 := ⋃ x : ι, ⋃ y : κ,
    {p : 𝔼 | ∃ s : ℝ, ⟪a x, p + s • n⟫ = c x ∧ ⟪a' y, p + s • n⟫ = c' y}
  have hN : volume N = 0 :=
    measure_iUnion_null fun x => measure_iUnion_null fun y => shadow_null _ _ (hgood x y)
  obtain ⟨p, hpA, hpN⟩ := exists_generic hN isOpen_interior (interior_frameCube_nonempty A t)
  have hA𝒰 : frameCube A t ∈ 𝒰 := ⟨hA, A, t, rfl, i, Or.inl rfl⟩
  have hd : ∀ s : ℝ, ¬ (p + s • n ∈ ⋃₀ 𝒰 ∧ p + s • n ∈ ⋃₀ (𝒞 \ 𝒰) ∪ closure Rᶜ) := by
    rintro r ⟨⟨C, hC, hqC⟩, hq⟩
    apply hpN
    have h1 : p + r • n ∉ interior C := by
      rcases hq with ⟨C', hC', hqC'⟩ | hq
      · obtain ⟨A', t', rfl⟩ := h𝒞 C' hC'.1
        exact notMem_interior_of_disjoint (frameCube_subset_closure_interior A' t')
          (hdis hC.1 hC'.1 fun h => hC'.2 (h ▸ hC)) hqC'
      · exact notMem_interior_of_closure_compl (hcov ▸ subset_sUnion_of_mem hC.1) hq
    have h2 : ∃ x : ι, ⟪a x, p + r • n⟫ = c x := by
      rw [show C = _ from hBC ⟨C, hC⟩] at hqC h1
      obtain ⟨j, h3 | h3⟩ := exists_face hqC h1
      · exact ⟨(⟨C, hC⟩, j, false), by simpa [a, c, inner_normal] using h3⟩
      · exact ⟨(⟨C, hC⟩, j, true), by simpa [a, c, inner_normal] using h3⟩
    have h3 : ∃ y : κ, ⟪a' y, p + r • n⟫ = c' y := by
      rcases hq with ⟨C', hC', hqC'⟩ | hq
      · have h4 : p + r • n ∉ interior C' := by
          obtain ⟨A', t', rfl⟩ := h𝒞 C hC.1
          exact notMem_interior_of_disjoint (frameCube_subset_closure_interior A' t')
            (hdis hC'.1 hC.1 fun h => hC'.2 (h ▸ hC)) hqC
        rw [show C' = _ from hBC' ⟨C', hC'⟩] at hqC' h4
        obtain ⟨j, h3 | h3⟩ := exists_face hqC' h4
        · exact ⟨Sum.inl (⟨C', hC'⟩, j, false), by simpa [a', c', inner_normal] using h3⟩
        · exact ⟨Sum.inl (⟨C', hC'⟩, j, true), by simpa [a', c', inner_normal] using h3⟩
      · obtain ⟨j, hj⟩ := hfr _ (hcov ▸ mem_sUnion_of_mem hqC hC.1) hq
        exact ⟨Sum.inr (j, ⟨_, hj⟩), by simp only [a', c', Sum.elim_inr, inner_single_one]⟩
    obtain ⟨x, hx⟩ := h2
    obtain ⟨y, hy⟩ := h3
    exact mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨y, r, hx, hy⟩⟩
  have hp0 : p + (0 : ℝ) • n ∈ ⋃₀ 𝒰 := by
    rw [zero_smul, add_zero]
    exact mem_sUnion_of_mem (interior_subset hpA) hA𝒰
  rcases line_dichotomy (isClosed_sUnion_cubes h𝒞 hdis h𝒰)
    ((isClosed_sUnion_cubes h𝒞 hdis (sdiff_subset (s := 𝒞) (t := 𝒰))).union isClosed_closure)
    (p := p) (n := n) (fun r => by
      by_cases hr : p + r • n ∈ R
      · rw [← hcov] at hr
        obtain ⟨C, hC, hq⟩ := hr
        by_cases hC𝒰 : C ∈ 𝒰
        · exact Or.inl ⟨C, hC𝒰, hq⟩
        · exact Or.inr (Or.inl ⟨C, ⟨hC, hC𝒰⟩, hq⟩)
      · exact Or.inr (Or.inr (subset_closure hr))) hd with h | h
  · obtain ⟨r, hr⟩ := hline p n hn0
    exact hr (hcov ▸ sUnion_mono h𝒰 (h r))
  · exact hd 0 ⟨hp0, h 0⟩

/-- A frame along the coordinate axes is a signed permutation. -/
private theorem signed_perm {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼}
    (h : ∀ i, ∃ j, normal A i = EuclideanSpace.single j 1 ∨
      normal A i = -EuclideanSpace.single j 1) :
    ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → Bool), ∀ p i,
      A p i = if ε i then -p (σ i) else p (σ i) := by
  choose σ hσ using h
  have hinj : Function.Injective σ := by
    intro i i' hi
    by_contra hne
    have h1 : A (normal A i) i = 1 := by rw [apply_normal, ite_eq_left rfl]
    have h2 : A (normal A i') i = 0 := by rw [apply_normal, ite_eq_right hne]
    have h3 : normal A i = normal A i' ∨ normal A i = -normal A i' := by
      rcases hσ i with h | h <;> rcases hσ i' with h' | h' <;> rw [h, h', hi] <;> simp
    rcases h3 with h3 | h3
    · rw [h3, h2] at h1; exact zero_ne_one h1
    · rw [h3, map_neg, PiLp.neg_apply, h2, neg_zero] at h1; exact zero_ne_one h1
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj),
    fun i => decide (normal A i = -EuclideanSpace.single (σ i) 1), fun p i => ?_⟩
  rw [← inner_normal]
  simp only [Equiv.ofBijective_apply, decide_eq_true_eq]
  split_ifs with h
  · rw [h, inner_neg_left, inner_single_one]
  · rw [(hσ i).resolve_right h, inner_single_one]

/-- The unit cube with sides along the coordinate axes and smallest corner `u`. -/
private def axisCube (u : Fin d → ℝ) : Set 𝔼 := {p | ∀ i, u i ≤ p i ∧ p i ≤ u i + 1}

/-- A cube with sides along the coordinate axes is a cube with the standard frame. -/
private theorem axisCube_eq_frameCube (u : Fin d → ℝ) :
    axisCube u = frameCube (LinearIsometryEquiv.refl ℝ 𝔼) u := rfl

/-- A cube with sides along the axes determines its smallest corner. -/
private theorem axisCube_injective : Function.Injective (axisCube (d := d)) := by
  have key : ∀ u u' : Fin d → ℝ, axisCube u = axisCube u' → ∀ i, u' i ≤ u i := by
    intro u u' h i
    have h1 : (WithLp.toLp 2 u : 𝔼) ∈ axisCube u := fun j => ⟨le_rfl, by simp⟩
    rw [h] at h1
    exact (h1 i).1
  intro u u' h
  exact funext fun i => (key u' u h.symm i).antisymm (key u u' h i)

/-- A cube whose frame is a signed permutation has its sides along the axes. -/
private theorem frameCube_eq_axisCube {A : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {t : Fin d → ℝ} {σ : Equiv.Perm (Fin d)}
    {ε : Fin d → Bool} (h : ∀ p i, A p i = if ε i then -p (σ i) else p (σ i)) :
    frameCube A t =
      axisCube fun j => if ε (σ.symm j) then -(t (σ.symm j) + 1) else t (σ.symm j) := by
  ext p
  constructor
  · intro hp j
    have := hp (σ.symm j)
    rw [h, Equiv.apply_symm_apply] at this
    dsimp only
    split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]
  · intro hp i
    have := hp (σ i)
    rw [h]
    simp only [Equiv.symm_apply_apply] at this
    split_ifs at this ⊢ <;> constructor <;> linarith [this.1, this.2]

/-- For almost all points no coordinate lies in a given countable set. -/
private theorem coord_null {Z : Set ℝ} (hZ : Z.Countable) :
    volume {p : 𝔼 | ∃ j, p j ∈ Z} = 0 := by
  have : {p : 𝔼 | ∃ j, p j ∈ Z} ⊆
      ⋃ j : Fin d, ⋃ z ∈ Z, {p : 𝔼 | ⟪(EuclideanSpace.single j 1 : 𝔼), p⟫ = z} := by
    rintro p ⟨j, hj⟩
    exact mem_iUnion.2 ⟨j, mem_iUnion₂.2 ⟨_, hj, inner_single_one j p⟩⟩
  refine measure_mono_null this (measure_iUnion_null fun j => ?_)
  exact (measure_biUnion_null_iff hZ).2 fun z _ => hyperplane_null (by simp) z

end Lattice

section Offsets

open MeasureTheory Metric
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

private theorem add_smul_single (p : 𝔼) (s : ℝ) (i j : Fin d) :
    (p + s • (EuclideanSpace.single i 1 : 𝔼)) j = if j = i then p j + s else p j := by
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
  split_ifs <;> simp

/-- The countable set of all facet coordinates of a countable family of cubes. -/
private theorem countable_faces {𝒞 : Set (Set 𝔼)} (h : 𝒞.Countable) (w : Set 𝔼 → Fin d → ℝ) :
    ((⋃ C ∈ 𝒞, ⋃ j : Fin d, {w C j, w C j + 1}) ∪ range ((↑) : ℤ → ℝ)).Countable :=
  (h.biUnion fun _ _ => countable_iUnion fun _ => (toFinite _).countable).union (countable_range _)

/-- The coordinate in a direction `i` of a boundary point, if the other coordinates avoid all
facets. -/
private theorem face_coord {𝒞 : Set (Set 𝔼)} {w : Set 𝔼 → Fin d → ℝ}
    (hw : ∀ C ∈ 𝒞, C = axisCube (w C))
    {q : 𝔼} {i : Fin d}
    (hq : ∀ j, j ≠ i →
      q j ∉ (⋃ C ∈ 𝒞, ⋃ j : Fin d, {w C j, w C j + 1}) ∪ range ((↑) : ℤ → ℝ))
    {C : Set 𝔼} (hC : C ∈ 𝒞) (hqC : q ∈ C) (hi : q ∉ interior C) :
    q i = w C i ∨ q i = w C i + 1 := by
  rw [hw C hC, axisCube_eq_frameCube] at hqC hi
  obtain ⟨j, hj⟩ := exists_face hqC hi
  by_cases hji : j = i
  · subst hji; exact hj
  · exact absurd (Or.inl (mem_iUnion₂.2 ⟨C, hC, mem_iUnion.2 ⟨j, hj⟩⟩)) (hq j hji)

private theorem notMem_interior_of_ne {𝒞 : Set (Set 𝔼)} {w : Set 𝔼 → Fin d → ℝ}
    (hw : ∀ C ∈ 𝒞, C = axisCube (w C))
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {q : 𝔼}
    {C C' : Set 𝔼} (hC : C ∈ 𝒞) (hC' : C' ∈ 𝒞) (hne : C ≠ C') (hq : q ∈ C') : q ∉ interior C := by
  refine notMem_interior_of_disjoint ?_ (hdis hC hC' hne) hq
  rw [hw C' hC', axisCube_eq_frameCube]
  exact frameCube_subset_closure_interior _ _

/-- **Integer offsets.** Let a region without lines, whose boundary points have an integer
coordinate, be filled by unit cubes with sides along the axes and disjoint interiors. Then the
corners of the cubes are integral. -/
private theorem offsets_integral {𝒞 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ u, C = axisCube u)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {R : Set 𝔼}
    (hcov : ⋃₀ 𝒞 = R) (hline : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ R)
    (hfr : ∀ p ∈ R, p ∈ closure Rᶜ → ∃ i, ∃ z : ℤ, p i = z) {u : Fin d → ℝ} (hu : axisCube u ∈ 𝒞)
    (i : Fin d) : ∃ z : ℤ, u i = z := by
  by_contra hcon
  have h𝒞' : ∀ C, ∃ u, C ∈ 𝒞 → C = axisCube u := fun C => by
    by_cases hC : C ∈ 𝒞
    · obtain ⟨u, h⟩ := h𝒞 C hC; exact ⟨u, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose w hw using h𝒞'
  have hF : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t := fun C hC =>
    ⟨_, _, (hw C hC).trans (axisCube_eq_frameCube _)⟩
  have hwu : w (axisCube u) = u := (axisCube_injective (hw _ hu)).symm
  let 𝒰 : Set (Set 𝔼) := {C ∈ 𝒞 | ∃ z : ℤ, w C i = u i + z}
  have h𝒰 : 𝒰 ⊆ 𝒞 := fun C hC => hC.1
  have hu𝒰 : axisCube u ∈ 𝒰 := ⟨hu, 0, by rw [hwu]; simp⟩
  have hcount := countable_faces (countable_cubes hF hdis) w
  obtain ⟨p, hpu, hpN⟩ := exists_generic (coord_null hcount) isOpen_interior
    (interior_frameCube_nonempty (LinearIsometryEquiv.refl ℝ 𝔼) u)
  rw [← axisCube_eq_frameCube] at hpu
  have hq : ∀ s : ℝ, ∀ j, j ≠ i → (p + s • (EuclideanSpace.single i 1 : 𝔼)) j ∉
      (⋃ C ∈ 𝒞, ⋃ j : Fin d, {w C j, w C j + 1}) ∪ range ((↑) : ℤ → ℝ) := by
    intro s j hj h
    rw [add_smul_single, ite_eq_right hj] at h
    exact hpN ⟨j, h⟩
  have hd : ∀ s : ℝ, ¬ (p + s • (EuclideanSpace.single i 1 : 𝔼) ∈ ⋃₀ 𝒰 ∧
      p + s • (EuclideanSpace.single i 1 : 𝔼) ∈ ⋃₀ (𝒞 \ 𝒰) ∪ closure Rᶜ) := by
    rintro s ⟨⟨C, hC, hqC⟩, hV⟩
    obtain ⟨z, hz⟩ := hC.2
    rcases hV with ⟨C', hC', hqC'⟩ | hV
    · have hne : C ≠ C' := fun h => hC'.2 (h ▸ hC)
      have h1 := face_coord hw (hq s) hC.1 hqC (notMem_interior_of_ne hw hdis hC.1 hC'.1 hne hqC')
      have h2 := face_coord hw (hq s) hC'.1 hqC'
        (notMem_interior_of_ne hw hdis hC'.1 hC.1 hne.symm hqC)
      apply hC'.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨hC'.1, z, by linarith⟩
      · exact ⟨hC'.1, z - 1, by push_cast; linarith⟩
      · exact ⟨hC'.1, z + 1, by push_cast; linarith⟩
      · exact ⟨hC'.1, z, by linarith⟩
    · have hCR : C ⊆ R := hcov ▸ subset_sUnion_of_mem hC.1
      have h1 := face_coord hw (hq s) hC.1 hqC (notMem_interior_of_closure_compl hCR hV)
      obtain ⟨j, z', hz'⟩ := hfr _ (hCR hqC) hV
      by_cases hj : j = i
      · subst hj
        apply hcon
        rcases h1 with h1 | h1
        · exact ⟨z' - z, by push_cast; linarith⟩
        · exact ⟨z' - z - 1, by push_cast; linarith⟩
      · exact hq s j hj (Or.inr ⟨z', hz'.symm⟩)
  have hp0 : p + (0 : ℝ) • (EuclideanSpace.single i 1 : 𝔼) ∈ ⋃₀ 𝒰 := by
    rw [zero_smul, add_zero]
    exact mem_sUnion_of_mem (interior_subset hpu) hu𝒰
  rcases line_dichotomy (isClosed_sUnion_cubes hF hdis h𝒰)
    ((isClosed_sUnion_cubes hF hdis (sdiff_subset (s := 𝒞) (t := 𝒰))).union isClosed_closure)
    (p := p) (n := EuclideanSpace.single i 1) (fun r => by
      by_cases hr : p + r • (EuclideanSpace.single i 1 : 𝔼) ∈ R
      · rw [← hcov] at hr
        obtain ⟨C, hC, hq⟩ := hr
        by_cases hC𝒰 : C ∈ 𝒰
        · exact Or.inl ⟨C, hC𝒰, hq⟩
        · exact Or.inr (Or.inl ⟨C, ⟨hC, hC𝒰⟩, hq⟩)
      · exact Or.inr (Or.inr (subset_closure hr))) hd with h | h
  · obtain ⟨r, hr⟩ := hline p (EuclideanSpace.single i 1) (by simp)
    exact hr (hcov ▸ sUnion_mono h𝒰 (h r))
  · exact hd 0 ⟨hp0, h 0⟩

/-- A box that is filled by unit cubes with sides along the axes has integer sides. -/
private theorem sides_integral {𝒞 : Set (Set 𝔼)} (h𝒞 : ∀ C ∈ 𝒞, ∃ u, C = axisCube u)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {n : Fin d → ℝ}
    (hn : ∀ i, 0 < n i) (hcov : ⋃₀ 𝒞 = {p : 𝔼 | ∀ i, 0 ≤ p i ∧ p i ≤ n i}) (i : Fin d) :
    ∃ z : ℤ, n i = z := by
  by_contra hcon
  have h𝒞' : ∀ C, ∃ u, C ∈ 𝒞 → C = axisCube u := fun C => by
    by_cases hC : C ∈ 𝒞
    · obtain ⟨u, h⟩ := h𝒞 C hC; exact ⟨u, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hC⟩
  choose w hw using h𝒞'
  have hF : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t := fun C hC =>
    ⟨_, _, (hw C hC).trans (axisCube_eq_frameCube _)⟩
  let 𝒰 : Set (Set 𝔼) := {C ∈ 𝒞 | ∃ z : ℤ, w C i = z}
  have h𝒰 : 𝒰 ⊆ 𝒞 := fun C hC => hC.1
  have hcount := countable_faces (countable_cubes hF hdis) w
  have hrange : ∀ C ∈ 𝒞, 0 ≤ w C i ∧ w C i + 1 ≤ n i := by
    intro C hC
    have hsub : C ⊆ {p : 𝔼 | ∀ i, 0 ≤ p i ∧ p i ≤ n i} := hcov ▸ subset_sUnion_of_mem hC
    rw [hw C hC] at hsub
    have h1 := hsub (show (WithLp.toLp 2 (w C) : 𝔼) ∈ axisCube (w C) from
      fun j => ⟨le_rfl, by simp⟩) i
    have h2 := hsub (show (WithLp.toLp 2 (fun j => w C j + 1) : 𝔼) ∈ axisCube (w C) from
      fun j => ⟨by simp, le_rfl⟩) i
    exact ⟨h1.1, h2.2⟩
  have hO : IsOpen {p : 𝔼 | ∀ j, 0 < p j ∧ p j < n j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt continuous_const
      (continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) j)).inter
      (isOpen_lt (continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) j) continuous_const)
  obtain ⟨p, hpO, hpN⟩ := exists_generic (coord_null hcount) hO
    ⟨WithLp.toLp 2 fun j => n j / 2, fun j => ⟨half_pos (hn j), half_lt_self (hn j)⟩⟩
  have hq : ∀ s : ℝ, ∀ j, j ≠ i → (p + s • (EuclideanSpace.single i 1 : 𝔼)) j ∉
      (⋃ C ∈ 𝒞, ⋃ j : Fin d, {w C j, w C j + 1}) ∪ range ((↑) : ℤ → ℝ) := by
    intro s j hj h
    rw [add_smul_single, ite_eq_right hj] at h
    exact hpN ⟨j, h⟩
  have hd : ∀ s : ℝ, ¬ (p + s • (EuclideanSpace.single i 1 : 𝔼) ∈ ⋃₀ 𝒰 ∪ {q : 𝔼 | q i ≤ 0} ∧
      p + s • (EuclideanSpace.single i 1 : 𝔼) ∈ ⋃₀ (𝒞 \ 𝒰) ∪ {q : 𝔼 | n i ≤ q i}) := by
    rintro s ⟨⟨C, hC, hqC⟩ | hU, ⟨C', hC', hqC'⟩ | hV⟩
    · obtain ⟨z, hz⟩ := hC.2
      have hne : C ≠ C' := fun h => hC'.2 (h ▸ hC)
      have h1 := face_coord hw (hq s) hC.1 hqC (notMem_interior_of_ne hw hdis hC.1 hC'.1 hne hqC')
      have h2 := face_coord hw (hq s) hC'.1 hqC'
        (notMem_interior_of_ne hw hdis hC'.1 hC.1 hne.symm hqC)
      apply hC'.2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨hC'.1, z, by linarith⟩
      · exact ⟨hC'.1, z - 1, by push_cast; linarith⟩
      · exact ⟨hC'.1, z + 1, by push_cast; linarith⟩
      · exact ⟨hC'.1, z, by linarith⟩
    · obtain ⟨z, hz⟩ := hC.2
      have h1 := (hrange C hC.1).2
      rw [hw C hC.1] at hqC
      have h2 := (hqC i).2
      have h3 : n i ≤ (p + s • (EuclideanSpace.single i 1 : 𝔼)) i := hV
      exact hcon ⟨z + 1, by push_cast; linarith⟩
    · have h1 := (hrange C' hC'.1).1
      rw [hw C' hC'.1] at hqC'
      have h2 := (hqC' i).1
      have h3 : (p + s • (EuclideanSpace.single i 1 : 𝔼)) i ≤ 0 := hU
      exact hC'.2 ⟨hC'.1, 0, by push_cast; linarith⟩
    · have h3 : (p + s • (EuclideanSpace.single i 1 : 𝔼)) i ≤ 0 := hU
      have h4 : n i ≤ (p + s • (EuclideanSpace.single i 1 : 𝔼)) i := hV
      have := hn i
      linarith
  have hci := continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) i
  rcases line_dichotomy
    ((isClosed_sUnion_cubes hF hdis h𝒰).union (isClosed_le hci continuous_const))
    ((isClosed_sUnion_cubes hF hdis (sdiff_subset (s := 𝒞) (t := 𝒰))).union
      (isClosed_le continuous_const hci))
    (p := p) (n := EuclideanSpace.single i 1) (fun r => by
      by_cases h0 : (p + r • (EuclideanSpace.single i 1 : 𝔼)) i ≤ 0
      · exact Or.inl (Or.inr h0)
      by_cases h1 : n i ≤ (p + r • (EuclideanSpace.single i 1 : 𝔼)) i
      · exact Or.inr (Or.inr h1)
      have hr : p + r • (EuclideanSpace.single i 1 : 𝔼) ∈ ⋃₀ 𝒞 := by
        rw [hcov]
        intro j
        by_cases hj : j = i
        · subst hj; exact ⟨(not_le.1 h0).le, (not_le.1 h1).le⟩
        · rw [add_smul_single, ite_eq_right hj]
          exact ⟨(hpO j).1.le, (hpO j).2.le⟩
      obtain ⟨C, hC, hq⟩ := hr
      by_cases hC𝒰 : C ∈ 𝒰
      · exact Or.inl (Or.inl ⟨C, hC𝒰, hq⟩)
      · exact Or.inr (Or.inl ⟨C, ⟨hC, hC𝒰⟩, hq⟩)) hd with h | h
  · refine hd (n i - p i) ⟨h _, Or.inr ?_⟩
    rw [mem_ofPred_eq, add_smul_single, ite_eq_left rfl]
    linarith
  · refine hd (-p i) ⟨Or.inr ?_, h _⟩
    rw [mem_ofPred_eq, add_smul_single, ite_eq_left rfl]
    linarith

/-- The linear part of the inverse of an isometry. -/
private noncomputable def frame (φ : 𝔼 ≃ᵢ 𝔼) : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := φ.toRealLinearIsometryEquiv.symm

/-- The image of a lattice cube under an isometry is a unit cube with a frame. -/
private theorem image_axisCube (φ : 𝔼 ≃ᵢ 𝔼) (u : Fin d → ℝ) :
    φ '' axisCube u = frameCube (frame φ) fun i => u i + frame φ (φ 0) i := by
  have h : ∀ p, φ.symm p = frame φ p - frame φ (φ 0) := by
    intro p
    rw [← map_sub, frame, IsometryEquiv.toRealLinearIsometryEquiv_symm_apply, sub_add_cancel]
  ext p
  rw [← IsometryEquiv.preimage_symm, mem_preimage]
  refine forall_congr' fun i => ?_
  rw [h, PiLp.sub_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem exists_frameCube {𝒞 : Set (Set 𝔼)}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ φ : 𝔼 ≃ᵢ 𝔼, C = φ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1}) :
    ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t := by
  intro C hC
  obtain ⟨φ, rfl⟩ := h𝒞 C hC
  have h := image_axisCube φ 0
  simp only [axisCube, Pi.zero_apply, zero_add] at h
  exact ⟨_, _, h⟩

private theorem lattice_cubes_of_frames {𝒞 : Set (Set 𝔼)} (h1 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T))
    (hline : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ ⋃₀ 𝒞)
    (hfr : ∀ p ∈ frontier (⋃₀ 𝒞), ∃ i, ∃ z : ℤ, p i = z) :
    ∀ C ∈ 𝒞, ∃ x : Fin d → ℤ, C = {p | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1} := by
  have hfr' : ∀ p ∈ ⋃₀ 𝒞, p ∈ closure (⋃₀ 𝒞)ᶜ → ∃ i, ∃ z : ℤ, p i = z := fun p hp hc =>
    hfr p (by rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure hp, hc⟩)
  have h2 : ∀ C ∈ 𝒞, ∃ u, C = axisCube u := by
    intro C hC
    obtain ⟨A, t, rfl⟩ := h1 C hC
    obtain ⟨σ, ε, hσ⟩ := signed_perm (axes_aligned h1 hdis rfl hline
      (countable_range ((↑) : ℤ → ℝ)) (fun p hp hc => by
        obtain ⟨i, z, hz⟩ := hfr' p hp hc
        exact ⟨i, z, hz.symm⟩) hC)
    exact ⟨_, frameCube_eq_axisCube hσ⟩
  intro C hC
  obtain ⟨u, rfl⟩ := h2 C hC
  choose x hx using offsets_integral h2 hdis rfl hline hfr' hC
  exact ⟨x, by simp only [axisCube, hx]⟩

/-- **Unit cubes in arbitrary position are lattice cubes.** Let `𝒞` be a set of isometric copies of
the unit cube `[0,1]^d` with pairwise disjoint interiors. Suppose that their union contains no
complete straight line and that every boundary point of the union has an integer coordinate. Then
every member of `𝒞` is a cube `x + [0,1]^d` with `x ∈ ℤ^d`. -/
theorem exists_eq_int_cube {𝒞 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      C = φ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1})
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T))
    (hline : ∀ p v : EuclideanSpace ℝ (Fin d), v ≠ 0 → ∃ s : ℝ, p + s • v ∉ ⋃₀ 𝒞)
    (hfr : ∀ p ∈ frontier (⋃₀ 𝒞), ∃ i, ∃ z : ℤ, p i = z) :
    ∀ C ∈ 𝒞, ∃ x : Fin d → ℤ, C = {p | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1} :=
  lattice_cubes_of_frames (exists_frameCube h𝒞) hdis hline hfr

private theorem box_line {n : Fin d → ℝ} (p v : 𝔼) (hv : v ≠ 0) :
    ∃ s : ℝ, p + s • v ∉ {p : 𝔼 | ∀ i, 0 ≤ p i ∧ p i ≤ n i} := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (by ext i; exact h i)
  refine ⟨((-1 : ℝ) - p i) / v i, fun h => ?_⟩
  have h1 := (h i).1
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi] at h1
  linarith

private theorem box_frontier {n : Fin d → ℝ} {p : 𝔼} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ n i)
    (hc : p ∈ closure {p : 𝔼 | ∀ i, 0 ≤ p i ∧ p i ≤ n i}ᶜ) :
    ∃ i, p i ∈ insert (0 : ℝ) (range n) := by
  by_contra hcon
  push Not at hcon
  have hO : IsOpen {p : 𝔼 | ∀ j, 0 < p j ∧ p j < n j} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun j => (isOpen_lt continuous_const
      (continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) j)).inter
      (isOpen_lt (continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) j) continuous_const)
  obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hc _ hO fun i =>
    ⟨lt_of_le_of_ne (hp i).1 fun h => hcon i (Or.inl h.symm),
      lt_of_le_of_ne (hp i).2 fun h => hcon i (Or.inr ⟨i, h.symm⟩)⟩
  exact hq' fun i => ⟨(hq i).1.le, (hq i).2.le⟩

private theorem isClosed_box {n : Fin d → ℝ} :
    IsClosed {p : 𝔼 | ∀ i, 0 ≤ p i ∧ p i ≤ n i} := by
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const
    (continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) i)).inter
    (isClosed_le (continuous_frame (LinearIsometryEquiv.refl ℝ 𝔼) i) continuous_const)

private theorem box_of_frames {𝒞 : Set (Set 𝔼)} (h1 : ∀ C ∈ 𝒞, ∃ A t, C = frameCube A t)
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {n : Fin d → ℝ}
    (hn : ∀ i, 0 < n i) (hcov : ⋃₀ 𝒞 = {p | ∀ i, 0 ≤ p i ∧ p i ≤ n i}) :
    (∀ i, ∃ z : ℤ, n i = z) ∧
      ∀ C ∈ 𝒞, ∃ x : Fin d → ℤ, C = {p | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1} := by
  have hline : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ {p : 𝔼 | ∀ i, 0 ≤ p i ∧ p i ≤ n i} :=
    box_line
  have h2 : ∀ C ∈ 𝒞, ∃ u, C = axisCube u := by
    intro C hC
    obtain ⟨A, t, rfl⟩ := h1 C hC
    obtain ⟨σ, ε, hσ⟩ := signed_perm (axes_aligned h1 hdis hcov hline
      ((countable_range n).insert 0) (fun p hp hc => box_frontier hp hc) hC)
    exact ⟨_, frameCube_eq_axisCube hσ⟩
  have h3 := sides_integral h2 hdis hn hcov
  refine ⟨h3, lattice_cubes_of_frames h1 hdis (hcov ▸ hline) ?_⟩
  rw [hcov]
  intro p hp
  rw [frontier_eq_closure_inter_closure, isClosed_box.closure_eq] at hp
  obtain ⟨i, h | ⟨j, h⟩⟩ := box_frontier hp.1 hp.2
  · exact ⟨i, 0, by rw [h, Int.cast_zero]⟩
  · obtain ⟨z, hz⟩ := h3 j
    exact ⟨i, z, by rw [← h, hz]⟩

/-- **Boxes filled by unit cubes.** If a box with positive real sides `n i` is filled by isometric
copies of the unit cube with pairwise disjoint interiors, then all sides are integers and every cube
is a lattice cube. -/
theorem box_filled_by_cubes {𝒞 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒞 : ∀ C ∈ 𝒞, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      C = φ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ 1})
    (hdis : 𝒞.Pairwise fun S T => Disjoint (interior S) (interior T)) {n : Fin d → ℝ}
    (hn : ∀ i, 0 < n i) (hcov : ⋃₀ 𝒞 = {p | ∀ i, 0 ≤ p i ∧ p i ≤ n i}) :
    (∀ i, ∃ z : ℤ, n i = z) ∧
      ∀ C ∈ 𝒞, ∃ x : Fin d → ℤ, C = {p | ∀ i, (x i : ℝ) ≤ p i ∧ p i ≤ (x i : ℝ) + 1} :=
  box_of_frames (exists_frameCube h𝒞) hdis hn hcov

end Offsets

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
