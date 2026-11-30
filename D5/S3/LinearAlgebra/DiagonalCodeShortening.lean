/- GID: D5/S3/LinearAlgebra/DiagonalCodeShortening
   generality: G
   mirror-B: none(waiver:covered-by-q9-transverse-overlap-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Shortening and puncturing exchange orthogonality for a diagonal coordinate pairing. -/

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Card

/-!
# Shortening duality for a diagonal coordinate pairing

For a self-dual code with a diagonal coordinate pairing, shortening and
puncturing exchange orthogonal complements. Restrictions to the common
coordinates of two covering supports are orthogonal complements there.
-/

set_option autoImplicit false

open Module
open scoped BigOperators

namespace D5.S3.LinearAlgebra.DiagonalCodeShortening

variable {K ι : Type*} [Field K]

/-- The pairing with diagonal entries \(d_i\). -/
def diagonalPairing [Fintype ι] (d : ι → K) : LinearMap.BilinForm K (ι → K) :=
  LinearMap.mk₂ K (fun x y => ∑ i, d i * x i * y i)
    (by intros; simp [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])
    (by intros; simp [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (by intros; simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm, mul_assoc])

@[simp]
theorem diagonalPairing_apply [Fintype ι] (d x y : ι → K) :
    diagonalPairing d x y = ∑ i, d i * x i * y i := rfl

theorem diagonalPairing_isSymm [Fintype ι] (d : ι → K) :
    (diagonalPairing d).IsSymm := by
  constructor
  intro x y
  simp only [diagonalPairing_apply]
  exact Finset.sum_congr rfl (fun i _ => mul_right_comm (d i) (x i) (y i))

theorem diagonalPairing_nondegenerate [Fintype ι] (d : ι → K) (hd : ∀ i, d i ≠ 0) :
    (diagonalPairing d).Nondegenerate := by
  classical
  apply (diagonalPairing_isSymm d).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro x hx
  funext i
  have h := hx (Pi.single i 1)
  rw [diagonalPairing_apply, Finset.sum_eq_single i] at h
  · simpa [hd i] using h
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Restriction to the coordinates in S. -/
def restrict (S : Finset ι) : (ι → K) →ₗ[K] (S → K) :=
  LinearMap.pi fun i : S => LinearMap.proj (R := K) (φ := fun _ : ι => K) i.val

@[simp]
theorem restrict_apply (S : Finset ι) (x : ι → K) (i : S) :
    restrict S x i = x i := rfl

/-- Project a code onto the coordinates in S. -/
def puncture (C : Submodule K (ι → K)) (S : Finset ι) : Submodule K (S → K) :=
  C.map (restrict S)

section Shortening

variable [Fintype ι] [DecidableEq ι]

/-- The ambient subspace of codewords supported on S. -/
def shorten (C : Submodule K (ι → K)) (S : Finset ι) : Submodule K (ι → K) :=
  C ⊓ (restrict Sᶜ).ker

theorem mem_shorten {C : Submodule K (ι → K)} {S : Finset ι} {x : ι → K} :
    x ∈ shorten C S ↔ x ∈ C ∧ ∀ i ∉ S, x i = 0 := by
  change (x ∈ C ∧ restrict Sᶜ x = 0) ↔ _
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h i hi
    exact congrFun h (⟨i, Finset.mem_compl.mpr hi⟩ : ↥(Sᶜ))
  · intro h
    funext i
    exact h i (Finset.mem_compl.mp i.property)

omit [DecidableEq ι] in
private theorem diagonalPairing_eq_restrict {d x y : ι → K} {S : Finset ι}
    (h : ∀ i ∉ S, x i = 0 ∨ y i = 0) :
    diagonalPairing d x y = diagonalPairing (restrict S d) (restrict S x) (restrict S y) := by
  simp only [diagonalPairing_apply, restrict_apply]
  rw [Finset.sum_coe_sort S (fun i => d i * x i * y i)]
  apply (Finset.sum_subset (Finset.subset_univ S) _).symm
  intro i _ hi
  rcases h i hi with hx | hy
  · simp [hx]
  · simp [hy]

/-- Puncturing a code and taking the orthogonal complement is equivalent to shortening
its dual on the same coordinates and projecting to those coordinates. -/
theorem orthogonal_puncture (d : ι → K) (C : Submodule K (ι → K)) (S : Finset ι) :
    (diagonalPairing (restrict S d)).orthogonal (puncture C S) =
      puncture (shorten ((diagonalPairing d).orthogonal C) S) S := by
  ext u
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  change (∀ v ∈ puncture C S, diagonalPairing (restrict S d) v u = 0) ↔
    u ∈ (shorten ((diagonalPairing d).orthogonal C) S).map (restrict S)
  rw [Submodule.mem_map]
  constructor
  · intro hu
    let y : ι → K := fun i => if hi : i ∈ S then u ⟨i, hi⟩ else 0
    have hy : restrict S y = u := by
      funext i
      simp [y, i.property]
    have hy₀ : ∀ i ∉ S, y i = 0 := fun i hi => dite_eq_right hi
    refine ⟨y, mem_shorten.mpr ⟨?_, hy₀⟩, hy⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro x hx
    rw [diagonalPairing_eq_restrict (S := S) (fun i hi => Or.inr (hy₀ i hi)), hy]
    exact hu (restrict S x) (Submodule.mem_map_of_mem hx)
  · rintro ⟨y, hy, rfl⟩ v hv
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨hyC, hy₀⟩ := mem_shorten.mp hy
    rw [← diagonalPairing_eq_restrict (S := S) (fun i hi => Or.inr (hy₀ i hi))]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hyC) x hx

/-- Rank–nullity for restriction, with the kernel represented in the ambient code space. -/
theorem finrank_puncture_add_finrank_shorten_compl (C : Submodule K (ι → K)) (S : Finset ι) :
    finrank K (puncture C S) + finrank K (shorten C Sᶜ) = finrank K C := by
  have h := ((restrict S).domRestrict C).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hk := Submodule.finrank_map_subtype_eq C ((restrict S).ker.comap C.subtype)
  rw [Submodule.map_comap_subtype] at hk
  rw [puncture, shorten, compl_compl, hk]
  exact h

/-- Restricting a shortened code to T has kernel given by shortening to S \ T. -/
theorem finrank_puncture_shorten_add_finrank_shorten_sdiff
    (C : Submodule K (ι → K)) (S T : Finset ι) :
    finrank K (puncture (shorten C S) T) + finrank K (shorten C (S \ T)) =
      finrank K (shorten C S) := by
  have hk : shorten (shorten C S) Tᶜ = shorten C (S \ T) := by
    ext x
    simp only [mem_shorten, Finset.mem_sdiff, Finset.mem_compl, not_not]
    constructor
    · rintro ⟨⟨hx, hS⟩, hT⟩
      refine ⟨hx, fun i hi => ?_⟩
      by_cases h : i ∈ S
      · exact hT i (by simpa [h] using hi)
      · exact hS i h
    · rintro ⟨hx, hzero⟩
      exact ⟨⟨hx, fun i hi => hzero i (fun h => hi h.1)⟩,
        fun i hi => hzero i (fun h => h.2 hi)⟩
  rw [← hk, finrank_puncture_add_finrank_shorten_compl]

private theorem finrank_puncture_shorten_self (C : Submodule K (ι → K)) (S : Finset ι) :
    finrank K (puncture (shorten C S) S) = finrank K (shorten C S) := by
  have h := finrank_puncture_shorten_add_finrank_shorten_sdiff C S S
  have h₀ : shorten C ∅ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    exact funext fun i => (mem_shorten.mp hx).2 i (Finset.notMem_empty i)
  rwa [Finset.sdiff_self, h₀, finrank_bot, add_zero] at h

private theorem finrank_add_finrank_orthogonal {V : Type*}
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (W : Submodule K V) :
    finrank K W + finrank K (B.orthogonal W) = finrank K V := by
  have h := B.finrank_add_finrank_orthogonal' W
  have hker : LinearMap.ker B = ⊥ := hB.ker_eq_bot
  rwa [hker, inf_bot_eq, finrank_bot, add_zero] at h

/-- The additive form of the shortening dimension law for a self-dual code. -/
theorem finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl
    (d : ι → K) (hd : ∀ i, d i ≠ 0) (C : Submodule K (ι → K))
    (hC : C = (diagonalPairing d).orthogonal C) (S : Finset ι) :
    finrank K (shorten C S) + finrank K C = S.card + finrank K (shorten C Sᶜ) := by
  have h := finrank_add_finrank_orthogonal
    (diagonalPairing_nondegenerate (restrict S d) (fun i => hd i)) (puncture C S)
  rw [orthogonal_puncture, ← hC, finrank_puncture_shorten_self, Module.finrank_pi,
    Fintype.card_coe] at h
  have hr := finrank_puncture_add_finrank_shorten_compl C S
  omega

/-- The shortening dimension law, with both differences taken in the integers. -/
theorem finrank_shorten_sub_finrank_shorten_compl
    (d : ι → K) (hd : ∀ i, d i ≠ 0) (C : Submodule K (ι → K))
    (hC : C = (diagonalPairing d).orthogonal C) (S : Finset ι) :
    (finrank K (shorten C S) : ℤ) - finrank K (shorten C Sᶜ) = (S.card : ℤ) - finrank K C := by
  have h := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl d hd C hC S
  omega

/-- The allowed restriction of words supported on S to the coordinates in T. -/
abbrev shortenedRestriction (C : Submodule K (ι → K)) (S T : Finset ι) :
    Submodule K (T → K) :=
  puncture (shorten C S) T

/-- The two allowed restriction dimensions add up to the size of the overlap. -/
theorem finrank_overlap_add
    (d : ι → K) (hd : ∀ i, d i ≠ 0) (C : Submodule K (ι → K))
    (hC : C = (diagonalPairing d).orthogonal C)
    (R B : Finset ι) (hcover : R ∪ B = Finset.univ) :
    finrank K (shortenedRestriction C R (R ∩ B)) +
      finrank K (shortenedRestriction C B (R ∩ B)) = (R ∩ B).card := by
  have sdiff_eq_compl {S T : Finset ι} (h : S ∪ T = Finset.univ) :
      S \ (S ∩ T) = Tᶜ := by
    rw [Finset.sdiff_inter_self_left]
    ext i
    have hi : i ∈ S ∪ T := h ▸ Finset.mem_univ i
    simp only [Finset.mem_union] at hi
    simp only [Finset.mem_sdiff, Finset.mem_compl]
    exact ⟨And.right, fun hn => ⟨hi.resolve_right hn, hn⟩⟩
  have hr := finrank_puncture_shorten_add_finrank_shorten_sdiff C R (R ∩ B)
  have hb := finrank_puncture_shorten_add_finrank_shorten_sdiff C B (R ∩ B)
  rw [sdiff_eq_compl hcover] at hr
  rw [Finset.inter_comm R B, sdiff_eq_compl (Finset.union_comm B R ▸ hcover),
    Finset.inter_comm B R] at hb
  have hshortR := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl d hd C hC R
  have hshortB := finrank_shorten_add_finrank_eq_card_add_finrank_shorten_compl d hd C hC B
  have hhalf := finrank_add_finrank_orthogonal (diagonalPairing_nondegenerate d hd) C
  rw [← hC, Module.finrank_pi] at hhalf
  have hcard := Finset.card_union_add_card_inter R B
  rw [hcover, Finset.card_univ] at hcard
  change finrank K (puncture (shorten C R) (R ∩ B)) +
    finrank K (puncture (shorten C B) (R ∩ B)) = (R ∩ B).card
  omega

/-- Orthogonality on the overlap follows from orthogonality in the full code. -/
theorem overlap_le_orthogonal
    (d : ι → K) (C : Submodule K (ι → K)) (hC : C ≤ (diagonalPairing d).orthogonal C)
    (R B : Finset ι) :
    shortenedRestriction C B (R ∩ B) ≤
      (diagonalPairing (restrict (R ∩ B) d)).orthogonal (shortenedRestriction C R (R ∩ B)) := by
  intro v hv
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro u hu
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
  obtain ⟨hxC, hx₀⟩ := mem_shorten.mp hx
  obtain ⟨hyC, hy₀⟩ := mem_shorten.mp hy
  have hzero (i : ι) (hi : i ∉ R ∩ B) : x i = 0 ∨ y i = 0 := by
    by_cases hiR : i ∈ R
    · exact Or.inr (hy₀ i (fun hiB => hi (Finset.mem_inter.mpr ⟨hiR, hiB⟩)))
    · exact Or.inl (hx₀ i hiR)
  rw [← diagonalPairing_eq_restrict hzero]
  exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (hC hyC)) x hxC

/-- On a covering overlap the two allowed restriction spaces are exact orthogonal complements. -/
theorem overlap_eq_orthogonal
    (d : ι → K) (hd : ∀ i, d i ≠ 0) (C : Submodule K (ι → K))
    (hC : C = (diagonalPairing d).orthogonal C)
    (R B : Finset ι) (hcover : R ∪ B = Finset.univ) :
    shortenedRestriction C B (R ∩ B) =
      (diagonalPairing (restrict (R ∩ B) d)).orthogonal (shortenedRestriction C R (R ∩ B)) := by
  apply Submodule.eq_of_le_of_finrank_le (overlap_le_orthogonal d C (le_of_eq hC) R B)
  have hsum := finrank_overlap_add d hd C hC R B hcover
  have horth := finrank_add_finrank_orthogonal
    (diagonalPairing_nondegenerate (restrict (R ∩ B) d) (fun i => hd i))
    (shortenedRestriction C R (R ∩ B))
  rw [Module.finrank_pi, Fintype.card_coe] at horth
  omega

/-- On a three-coordinate covering overlap, nonzero restrictions give a line and its
orthogonal plane, with the two dimensions in either order. -/
theorem overlap_line_plane
    (d : ι → K) (hd : ∀ i, d i ≠ 0) (C : Submodule K (ι → K))
    (hC : C = (diagonalPairing d).orthogonal C)
    (R B : Finset ι) (hcover : R ∪ B = Finset.univ) (hthree : (R ∩ B).card = 3)
    (hR : shortenedRestriction C R (R ∩ B) ≠ ⊥)
    (hB : shortenedRestriction C B (R ∩ B) ≠ ⊥) :
    (finrank K (shortenedRestriction C R (R ∩ B)) = 1 ∧
      finrank K (shortenedRestriction C B (R ∩ B)) = 2) ∨
    (finrank K (shortenedRestriction C R (R ∩ B)) = 2 ∧
      finrank K (shortenedRestriction C B (R ∩ B)) = 1) := by
  have hsum := finrank_overlap_add d hd C hC R B hcover
  have hnR : finrank K (shortenedRestriction C R (R ∩ B)) ≠ 0 :=
    fun h => hR (Submodule.finrank_eq_zero.mp h)
  have hnB : finrank K (shortenedRestriction C B (R ∩ B)) ≠ 0 :=
    fun h => hB (Submodule.finrank_eq_zero.mp h)
  omega

end Shortening

end D5.S3.LinearAlgebra.DiagonalCodeShortening
