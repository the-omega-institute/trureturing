/- GID: D5/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/KeystoneDissection/CongruentScales
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scaled chairs have one dissection into congruent chairs, and most boxes have none. -/

/-
admission_basis: escape-witness
IsHierarchicalChairDissection: definition.  Consumer: `isHierarchicalChairDissection_iff`.
isDissection_scaledChairs_iff: content.  escape_witness: a dilation reduces the pieces to lattice
  chairs, for which the tiling is known.
isHierarchicalChairDissection_iff: content.  escape_witness: the pieces of every level come from a
  tiling of an enlarged chair, so the levels form a step-by-step dissection of cells.
not_isChairDissection_image_box: content.  escape_witness: the sides are even integers, and the box
  of half the size has a dissection as well.
-/

module

public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
public import D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs
public import Mathlib.Tactic
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitChairs
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedPiece
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.Doubling
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.ForcedTilings
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.UnitCubes
import all D5.S3.Combinatorics.Polycubes.KeystoneDissection.CongruentChairs

/-!
# Dissections of scaled chairs and boxes into congruent chairs

The pieces are images of a closed chair under isometries of `ℝ^d`, so they may be rotated,
reflected and translated by arbitrary real vectors.

* `isDissection_scaledChairs_iff`: for `d ≠ 2`, or for one step, the chair `2^k K_o` has exactly one
  dissection into congruent copies of the chair of scale `2^j`.
* `isHierarchicalChairDissection_iff`: for every `d ≥ 1` the step-by-step dissection of `2^k K_o`
  through all scales is unique.
* `not_isChairDissection_image_box`: for `d ≥ 3` no rectangular box can be dissected into congruent
  chairs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open Set
open scoped Pointwise

namespace D5.S3.Combinatorics.Polycubes.KeystoneDissection

variable {d : ℕ}

/-! ### Dilations -/

section Scales

open Metric

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

private theorem halfBounded_iterate_double {F : Set (Cell d)}
    (hF : ∀ i, BddBelow ((fun z : Cell d => z i) '' F) ∨ BddAbove ((fun z : Cell d => z i) '' F))
    (k : ℕ) : ∀ i, BddBelow ((fun z : Cell d => z i) '' double^[k] F) ∨
      BddAbove ((fun z : Cell d => z i) '' double^[k] F) := by
  induction k generalizing F with
  | zero => exact hF
  | succ k ih => exact ih (halfBounded_double hF)

private theorem solid_double (X : Set (Cell d)) : solid (double X) = (2 : ℝ) • solid X := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
  constructor
  · intro hp
    obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨z, hz, hb⟩ := mem_double.1 hx
    refine mem_iUnion₂.2 ⟨z, hz, fun i => ?_⟩
    have h1 := hp i
    rw [PiLp.smul_apply, smul_eq_mul]
    rcases hb i with h2 | h2 <;> rw [h2] at h1 <;>
      simp only [Pi.smul_apply, smul_eq_mul] at h1 <;> push_cast at h1 <;>
      constructor <;> linarith
  · intro hp
    obtain ⟨z, hz, hp⟩ := mem_iUnion₂.1 hp
    refine mem_iUnion₂.2 ⟨fun i => if p i ≤ 2 * z i + 1 then 2 * z i else 2 * z i + 1,
      mem_double.2 ⟨z, hz, fun i => ?_⟩, fun i => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h1 := hp i
      rw [PiLp.smul_apply, smul_eq_mul] at h1
      dsimp only
      split_ifs with h2
      · push_cast
        constructor <;> linarith
      · push_cast
        constructor <;> linarith

private theorem solid_iterate_double (j : ℕ) (X : Set (Cell d)) :
    solid (double^[j] X) = (2 ^ j : ℝ) • solid X := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', solid_double, ih, smul_smul, pow_succ']

/-- Isometries can be moved past a dilation. -/
private theorem exists_conj (φ : 𝔼 ≃ᵢ 𝔼) {c : ℝ} (hc : c ≠ 0) :
    ∃ ψ : 𝔼 ≃ᵢ 𝔼, ∀ A : Set 𝔼, ψ '' (c • A) = c • φ '' A := by
  refine ⟨IsometryEquiv.mk' (fun p => c • φ (c⁻¹ • p)) (fun p => c • φ.symm (c⁻¹ • p))
    (fun p => ?_) (Isometry.of_dist_eq fun p q => ?_), fun A => ?_⟩
  · simp only [smul_smul, inv_mul_cancel₀ hc, one_smul, IsometryEquiv.apply_symm_apply,
      mul_inv_cancel₀ hc]
  · rw [dist_smul₀, φ.dist_eq, dist_smul₀, ← mul_assoc, ← norm_mul, mul_inv_cancel₀ hc, norm_one,
      one_mul]
  · ext p
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine smul_mem_smul_set (mem_image_of_mem _ ?_)
      dsimp only
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul]
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨c • a, smul_mem_smul_set ha, ?_⟩
      change c • φ (c⁻¹ • c • a) = c • φ a
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Dissections into congruent chairs of scale `2^j` come from tilings by unit chairs. -/
private theorem exists_tiling_of_scale {𝒟 : Set (Set 𝔼)} {j : ℕ} {Y : Set (Cell d)}
    (hY : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ solid Y)
    (h : IsDissection 𝒟 (solid (double^[j] Y)))
    (hc : ∀ T ∈ 𝒟, ∃ φ : 𝔼 ≃ᵢ 𝔼, T = φ '' solid (double^[j] (notched (1 : Cell d)))) :
    ∃ τ, IsTiling τ Y ∧ 𝒟 = solid '' (double^[j] '' τ) := by
  have h2 : (2 ^ j : ℝ) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 ^ j : ℝ)⁻¹ ≠ 0 := inv_ne_zero h2
  have h3 : IsChairDissection ((fun T : Set 𝔼 => (2 ^ j : ℝ)⁻¹ • T) '' 𝒟) (solid Y) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
      dsimp only
      rw [interior_smul₀ h2', interior_smul₀ h2']
      exact (disjoint_image_iff (smul_right_injective 𝔼 h2')).2
        (h.interiors hS hT fun e => hne (by rw [e]))
    · have h4 : solid Y = (2 ^ j : ℝ)⁻¹ • ⋃₀ 𝒟 := by
        rw [h.cover, solid_iterate_double, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [h4]
      exact image_sUnion.symm
    · rintro _ ⟨T, hT, rfl⟩
      obtain ⟨φ, rfl⟩ := hc T hT
      obtain ⟨ψ, hψ⟩ := exists_conj φ h2'
      refine ⟨ψ, ?_⟩
      dsimp only
      rw [← hψ, solid_iterate_double, smul_smul, inv_mul_cancel₀ h2, one_smul]
  obtain ⟨τ, h4, h5⟩ := (isChairDissection_solid_iff hY).1 h3
  refine ⟨τ, h4, ?_⟩
  ext T
  rw [image_image]
  constructor
  · intro hT
    obtain ⟨t, ht, h6⟩ := h5 ▸ mem_image_of_mem (fun T : Set 𝔼 => (2 ^ j : ℝ)⁻¹ • T) hT
    refine ⟨t, ht, ?_⟩
    dsimp only
    rw [solid_iterate_double, h6, smul_smul, mul_inv_cancel₀ h2, one_smul]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨T, hT, h6⟩ := h5.symm ▸ mem_image_of_mem solid ht
    dsimp only at h6 ⊢
    rwa [solid_iterate_double, ← h6, smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- A tiling by unit chairs, scaled by `2^j`, is a dissection into congruent chairs of scale
`2^j`. -/
private theorem dissection_of_tiling {τ : Set (Set (Cell d))} {Y : Set (Cell d)}
    (h : IsTiling τ Y) (j : ℕ) :
    IsDissection (solid '' (double^[j] '' τ)) (solid (double^[j] Y)) ∧
      ∀ T ∈ solid '' (double^[j] '' τ), ∃ φ : 𝔼 ≃ᵢ 𝔼,
        T = φ '' ((2 ^ j : ℝ) • solid (notched (1 : Cell d))) := by
  refine ⟨⟨?_, by rw [← solid_sUnion, ← iterate_double_sUnion, h.cover]⟩, ?_⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ _ ⟨_, ⟨t', ht', rfl⟩, rfl⟩ hne
    exact disjoint_interior_solid.2 ((disjoint_iterate_double j).2
      (h.disjoint ht ht' fun e => hne (by rw [e])))
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨s, v, hs⟩ := exists_mirror_eq (h.chair t ht)
    obtain ⟨ψ, hψ⟩ := exists_conj (mirrorIso s v) (pow_ne_zero j (two_ne_zero (α := ℝ)))
    exact ⟨ψ, by rw [hψ, mirrorIso_image_solid, hs, solid_iterate_double]⟩

/-- **Congruent chairs of one scale.** Let `d ≥ 1` and `j ≤ k`, and let `d ≠ 2` or `k ≤ j + 1`. The
closed chair `2^k K_o` has exactly one dissection into congruent copies of the closed chair `2^j K`,
where rotations, reflections and arbitrary real translations are allowed. It is the result of
`k - j` keystone dissections, scaled by `2^j`. For `j = 0` the pieces are unit chairs. -/
theorem isDissection_scaledChairs_iff (hd : 0 < d) {j k : ℕ} (hjk : j ≤ k)
    (hk : d ≠ 2 ∨ k ≤ j + 1) {o : Cell d} (ho : o ∈ block d)
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    (IsDissection 𝒟 (solid (double^[k] (notched o))) ∧
      ∀ T ∈ 𝒟, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        T = φ '' ((2 ^ j : ℝ) • solid (notched (1 : Cell d)))) ↔
      𝒟 = solid '' (double^[j] '' (dissect^[k - j] {notched o})) := by
  have hsplit : double^[k] (notched o) = double^[j] (double^[k - j] (notched o)) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hjk]
  have hiff := @isTiling_iterate_double_notched_iff d hd (k - j)
    (hk.imp_right fun h => by omega) o ho
  rw [hsplit]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨τ, h3, rfl⟩ := exists_tiling_of_scale (exists_notMem_solid_of_halfBounded
      (halfBounded_iterate_double (halfBounded_notched o) (k - j))) h1 (by
        simpa only [solid_iterate_double] using h2)
    rw [hiff.1 h3]
  · rintro rfl
    exact dissection_of_tiling (hiff.2 rfl) j

/-- A step-by-step dissection of the closed region `2^k K_o` into chairs in arbitrary position. The
level `𝒯 j` is a dissection into congruent copies of the closed chair of scale `2^j`; the level
`𝒯 k` has the single piece `2^k K_o`; every piece of level `j + 1` is split into pieces of level
`j`. -/
structure IsHierarchicalChairDissection (k : ℕ) (o : Cell d)
    (𝒯 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop where
  /-- the coarsest level is the whole chair -/
  top : 𝒯 k = {solid (double^[k] (notched o))}
  /-- every level is a dissection of the whole chair -/
  dissection : ∀ j ≤ k, IsDissection (𝒯 j) (solid (double^[k] (notched o)))
  /-- the pieces of level `j` are congruent to the chair of scale `2^j` -/
  congruent : ∀ j ≤ k, ∀ T ∈ 𝒯 j, ∃ φ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
    T = φ '' ((2 ^ j : ℝ) • solid (notched (1 : Cell d)))
  /-- every piece of level `j + 1` is a union of pieces of level `j` -/
  refine : ∀ j < k, ∀ T ∈ 𝒯 (j + 1), ∃ 𝒮 ⊆ 𝒯 j, ⋃₀ 𝒮 = T

/-- **Step-by-step dissections into congruent chairs are unique.** For all `d ≥ 1`, `k ≥ 0` and `o ∈
Q` the step-by-step dissection of `2^k K_o` is unique, even if rotated, reflected and arbitrarily
translated pieces are allowed. -/
theorem isHierarchicalChairDissection_iff (hd : 0 < d) (k : ℕ) {o : Cell d} (ho : o ∈ block d)
    {𝒯 : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))} :
    IsHierarchicalChairDissection k o 𝒯 ↔
      ∀ j ≤ k, 𝒯 j = solid '' (double^[j] '' (dissect^[k - j] {notched o})) := by
  constructor
  · intro h
    have h1 : ∀ j, ∃ τ, j ≤ k → IsTiling τ (double^[k - j] (notched o)) ∧
        𝒯 j = solid '' (double^[j] '' τ) := by
      intro j
      by_cases hj : j ≤ k
      · have h2 := h.dissection j hj
        rw [← Nat.add_sub_cancel' hj, Function.iterate_add_apply] at h2
        obtain ⟨τ, h3⟩ := exists_tiling_of_scale (exists_notMem_solid_of_halfBounded
          (halfBounded_iterate_double (halfBounded_notched o) (k - j))) h2 (by
            simpa only [solid_iterate_double] using h.congruent j hj)
        exact ⟨τ, fun _ => h3⟩
      · exact ⟨∅, fun h => absurd h hj⟩
    choose τ hτ using h1
    have h2 : IsHierarchicalDissection k o fun j => double^[j] '' τ j := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h3 := (hτ k le_rfl).2
        rw [h.top, ← image_singleton] at h3
        exact (image_injective.2 solid_injective h3).symm
      · rintro j hj _ ⟨t, ht, rfl⟩
        exact ⟨t, (hτ j hj).1.chair t ht, rfl⟩
      · rintro j hj _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ hne
        exact (disjoint_iterate_double j).2 ((hτ j hj).1.disjoint ht ht' fun e => hne (by rw [e]))
      · intro j hj
        rw [← iterate_double_sUnion, (hτ j hj).1.cover, ← Function.iterate_add_apply,
          Nat.add_sub_cancel' hj]
      · intro j hj P hP
        obtain ⟨𝒮, hS, h3⟩ := h.refine j hj (solid P) ((hτ (j + 1) hj).2 ▸ mem_image_of_mem _ hP)
        rw [(hτ j hj.le).2] at hS
        obtain ⟨S, hS', rfl⟩ := subset_image_iff.1 hS
        exact ⟨S, hS', solid_injective (by rw [solid_sUnion, h3])⟩
    intro j hj
    rw [(hτ j hj).2, (isHierarchicalDissection_iff hd k ho).1 h2 j hj]
  · intro h
    obtain ⟨h1, -, -, -, h5⟩ := (isHierarchicalDissection_iff hd k ho
      (T := fun j => double^[j] '' (dissect^[k - j] {notched o}))).2 fun j _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h k le_rfl, h1, image_singleton]
    · intro j hj
      have h6 := (dissection_of_tiling (isTiling_iterate hd (isTiling_singleton
        (isChair_notched ho)) (k - j)) j).1
      rwa [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, ← h j hj] at h6
    · intro j hj
      rw [h j hj]
      exact (dissection_of_tiling (isTiling_iterate hd (isTiling_singleton
        (isChair_notched ho)) (k - j)) j).2
    · intro j hj T hT
      rw [h (j + 1) hj] at hT
      obtain ⟨P, hP, rfl⟩ := hT
      obtain ⟨S, hS, rfl⟩ := h5 j hj P hP
      exact ⟨solid '' S, h j hj.le ▸ image_mono hS, (solid_sUnion S).symm⟩

/-! ### Boxes -/

/-- An isometry of the space carries dissections into congruent chairs to such dissections. -/
private theorem IsChairDissection.image {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))}
    {R : Set (EuclideanSpace ℝ (Fin d))} (h : IsChairDissection 𝒟 R)
    (ψ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)) :
    IsChairDissection (image ψ '' 𝒟) (ψ '' R) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩ hne
    have h1 := fun A : Set 𝔼 => (ψ.toHomeomorph.image_interior A).symm
    simp only [IsometryEquiv.coe_toHomeomorph] at h1
    rw [h1, h1]
    exact (disjoint_image_iff ψ.injective).2 (h.interiors hS hT fun e => hne (by rw [e]))
  · rw [← image_sUnion, h.cover]
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨φ, rfl⟩ := h.congruent T hT
    exact ⟨φ.trans ψ, by rw [← image_comp]; rfl⟩

/-- The box `∏ [0, n i]` with `d ≥ 3` and real sides cannot be dissected into congruent chairs. -/
private theorem not_isChairDissection_box (hd : 3 ≤ d) {n : Fin d → ℝ} (hn : ∀ i, 0 < n i)
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    ¬ IsChairDissection 𝒟 {p | ∀ i, 0 ≤ p i ∧ p i ≤ n i} := by
  intro h
  set R : Set 𝔼 := {p | ∀ i, 0 ≤ p i ∧ p i ≤ n i} with hR
  have h1 : ∀ T : Set 𝔼, ∃ φ : 𝔼 ≃ᵢ 𝔼, T ∈ 𝒟 → T = φ '' solid (notched (1 : Cell d)) := by
    intro T
    by_cases hT : T ∈ 𝒟
    · obtain ⟨φ, h⟩ := h.congruent T hT; exact ⟨φ, fun _ => h⟩
    · exact ⟨IsometryEquiv.refl _, fun h => absurd h hT⟩
  choose φ hφ using h1
  obtain ⟨h2, h3, h4⟩ := split_cubes (P := fun _ => notched (1 : Cell d)) h.interiors hφ
  have h4 := h4.trans h.cover
  have hline : ∀ p v : 𝔼, v ≠ 0 → ∃ s : ℝ, p + s • v ∉ R := box_line
  have hint := (box_of_frames h2 h3 hn h4).1
  choose z hz using hint
  have hz0 : ∀ i, 0 < z i := fun i => by
    have := hn i
    rw [hz i] at this
    exact_mod_cast this
  have hRs : R = solid {x : Cell d | ∀ i, 0 ≤ x i ∧ x i < z i} := by
    ext p
    constructor
    · intro hp
      refine mem_iUnion₂.2 ⟨fun i => min ⌊p i⌋ (z i - 1), fun i => ?_, fun i => ?_⟩
      · have h5 := Int.floor_nonneg.2 (hp i).1
        have h6 := hz0 i
        dsimp only
        omega
      · have h5 := (hp i).2
        rw [hz i] at h5
        dsimp only
        rcases le_or_gt ⌊p i⌋ (z i - 1) with h6 | h6
        · rw [min_eq_left h6]
          exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
        · rw [min_eq_right h6.le]
          have h7 : (z i : ℝ) ≤ ⌊p i⌋ := by exact_mod_cast (by omega : z i ≤ ⌊p i⌋)
          have h8 := Int.floor_le (p i)
          push_cast
          constructor <;> linarith
    · intro hp i
      obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
      have h5 : (0 : ℝ) ≤ x i := by exact_mod_cast (hx i).1
      have h6 : (x i : ℝ) + 1 ≤ z i := by exact_mod_cast (hx i).2
      rw [hz i]
      exact ⟨h5.trans (hp i).1, (hp i).2.trans h6⟩
  rw [hRs] at h hline
  obtain ⟨τ, hτ, -⟩ := (isChairDissection_solid_iff hline).1 h
  exact not_isTiling_box hd hz0 hτ

/-- **Boxes have no chair dissection.** For `d ≥ 3` no rectangular box, with positive real sides and
in any position, can be dissected into congruent copies of the closed unit chair. -/
theorem not_isChairDissection_image_box (hd : 3 ≤ d) {n : Fin d → ℝ} (hn : ∀ i, 0 < n i)
    (ψ : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d))
    {𝒟 : Set (Set (EuclideanSpace ℝ (Fin d)))} :
    ¬ IsChairDissection 𝒟 (ψ '' {p | ∀ i, 0 ≤ p i ∧ p i ≤ n i}) := by
  intro h
  have h1 := h.image ψ.symm
  rw [← image_comp, IsometryEquiv.symm_comp_self, image_id] at h1
  exact not_isChairDissection_box hd hn h1

end Scales

end D5.S3.Combinatorics.Polycubes.KeystoneDissection
