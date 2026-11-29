/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeFreeParityGram
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: The signed free flips partition the Gram identity across parity rows. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9MaskedSpectrum
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OppositeFibreSlots

/-! Restrict the ambient weighted Clifford identity to one parity half-fibre.
The mask gives unit weight to the free axes. The missing and occupied row
blocks on the opposite occupied columns give the split Gram identity. -/

set_option autoImplicit false

noncomputable section

namespace FiveCubeFreeParityGram

open scoped BigOperators Matrix
open Finset

/-- Restrict the columns of a Gram identity and split its rows into a subset
and its complement within the original row set. The indices of each block
are the actual retained elements of the ambient types. -/
theorem split_gram_restrict {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : Matrix X Y ℝ) (F : Finset X) (G : Finset Y)
    (L H : Finset X) (R : Finset Y) (hdisj : Disjoint L H) (hpart : L ∪ H = F)
    (hR : R ⊆ G)
    (μ : ℝ)
    (hgram : let D := M.submatrix (fun x : ↥F => x.val) (fun y : ↥G => y.val)
             Dᵀ * D = μ • 1) :
    let B := M.submatrix (fun x : ↥L => x.val) (fun y : ↥R => y.val)
    let C := M.submatrix (fun x : ↥H => x.val) (fun y : ↥R => y.val)
    Bᵀ * B + Cᵀ * C = μ • 1 := by
  dsimp only at hgram ⊢
  ext i j
  let i' : ↥G := ⟨i.val, hR i.property⟩
  let j' : ↥G := ⟨j.val, hR j.property⟩
  let f : X → ℝ := fun x => M x i.val * M x j.val
  have he := congrArg (fun N : Matrix (↥G) (↥G) ℝ => N i' j') hgram
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul] at he
  change (∑ x : ↥F, f x.val) = μ * (1 : Matrix (↥G) (↥G) ℝ) i' j' at he
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  change (∑ x : ↥L, f x.val) + (∑ x : ↥H, f x.val) =
    μ * (1 : Matrix (↥R) (↥R) ℝ) i j
  have hij : i' = j' ↔ i = j := by
    constructor
    · intro h
      exact Subtype.ext (congrArg (fun x : ↥G => x.val) h)
    · intro h
      exact Subtype.ext (congrArg (fun x : ↥R => x.val) h)
  rw [Finset.sum_coe_sort L f, Finset.sum_coe_sort H f, ← Finset.sum_union hdisj,
    hpart, ← Finset.sum_coe_sort F f, he] <;> simp only [Matrix.one_apply, hij]

open D5.S3.Combinatorics.Graph.HypercubeCritical
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open BalancedCriticalSpectrum (Q flip)
open Q9IsotropicHuang (parity)
open Q9WeightedBoundaryGram (signed signed_transpose)
open Q9MaskedGram (maskedBlock maskWeight)
open Q9FibreTransverseDegree (parityBank)
open private signed_square from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private maskedBlock_eq_signed from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9MaskedGram
open private mask_weight_sq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9MaskedSpectrum
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

private theorem bank_subset_full (S : Finset (Q 9)) (A : Finset (Fin 9))
    (z : Q 9) (b : Bool) :
    parityBank S A z b ⊆ parityBank univ A z b := by
  intro x hx
  exact mem_parityBank.mpr ⟨mem_univ _, (mem_parityBank.mp hx).2⟩

private theorem flip_mem_full_bank {A : Finset (Fin 9)} {z y : Q 9} {b : Bool}
    (hy : y ∈ parityBank univ A z b) {a : Fin 9} (ha : a ∈ A) :
    flip y a ∈ parityBank univ A z (!b) := by
  obtain ⟨_, hf, hp⟩ := mem_parityBank.mp hy
  exact mem_parityBank.mpr ⟨mem_univ _,
    fun k hk => (flip_same_fibre (z := y) ha k hk).trans (hf k hk),
    by rw [parity_flip, hp]⟩

/-- A column based in one full bank has support in the other full bank. -/
private theorem signed_zero_off_bank {A : Finset (Fin 9)} {z x y : Q 9} {b : Bool}
    (hy : y ∈ parityBank univ A z (!b)) (hx : x ∉ parityBank univ A z b) :
    signed (maskWeight A) x y = 0 := by
  have hsym : signed (maskWeight A) x y = signed (maskWeight A) y x :=
    congrFun (congrFun (signed_transpose (maskWeight A)) y) x
  rw [hsym]
  unfold signed
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a ∈ A
  · have hne : flip y a ≠ x := by
      intro h
      have hm : flip y a ∈ parityBank univ A z b := by
        simpa only [Bool.not_not] using flip_mem_full_bank (b := !b) hy ha
      exact hx (h ▸ hm)
    simp [hne]
  · simp [maskWeight, ha]

/-- The full signed incidence between the two parity banks of an arbitrary
free-axis fibre is a scaled isometry on its columns. Here the scale is the
number of free axes, specializing to five for a five-axis fibre. -/
theorem full_bank_gram (A : Finset (Fin 9)) (z : Q 9) (b : Bool) :
    let D := maskedBlock A (parityBank univ A z b) (parityBank univ A z (!b))
    Dᵀ * D = (A.card : ℝ) • 1 := by
  classical
  dsimp only
  simp only [maskedBlock_eq_signed]
  let F := parityBank univ A z b
  let G := parityBank univ A z (!b)
  let M := signed (maskWeight A)
  change (M.submatrix (fun x : ↥F => x.val) (fun y : ↥G => y.val))ᵀ *
    M.submatrix (fun x : ↥F => x.val) (fun y : ↥G => y.val) =
    (A.card : ℝ) • 1
  have hfull : Mᵀ * M = (A.card : ℝ) • 1 := by
    dsimp only [M]
    rw [signed_transpose, signed_square, mask_weight_sq]
  ext i j
  let f : Q 9 → ℝ := fun x => M x i.val * M x j.val
  have hsum : (∑ x ∈ F, f x) = ∑ x, f x := by
    apply Finset.sum_subset (Finset.subset_univ F)
    intro x _ hx
    have hz : M x i.val = 0 := signed_zero_off_bank (A := A) (z := z) (b := b) i.property hx
    simp only [f, hz, zero_mul]
  have he := congrArg (fun N : Matrix (Q 9) (Q 9) ℝ => N i.val j.val) hfull
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at he
  change (∑ x : Q 9, f x) = (A.card : ℝ) * (1 : Matrix (Q 9) (Q 9) ℝ) i.val j.val at he
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  change (∑ x : ↥F, f x.val) = (A.card : ℝ) * (1 : Matrix (↥G) (↥G) ℝ) i j
  rw [Finset.sum_coe_sort F f, hsum, he] <;>
    simp only [Matrix.one_apply, Subtype.val_injective.eq_iff]

/-- The full five-axis incidence has orthogonal columns of squared norm five. -/
theorem five_axis_full_bank_gram (A : Finset (Fin 9)) (hA : A.card = 5)
    (z : Q 9) (b : Bool) :
    let D := maskedBlock A (parityBank univ A z b) (parityBank univ A z (!b))
    Dᵀ * D = (5 : ℝ) • 1 := by
  simpa only [hA, Nat.cast_ofNat] using full_bank_gram A z b

/-- The set difference of the full and retained banks is exactly the set of
holes in the chosen parity. -/
theorem holes_eq_sdiff (S : Finset (Q 9)) (A : Finset (Fin 9))
    (z : Q 9) (b : Bool) :
    (parityBank univ A z b).filter (fun x => x ∉ S) =
      parityBank univ A z b \ parityBank S A z b := by
  ext x
  simp only [mem_filter, mem_sdiff, mem_parityBank, mem_univ, true_and]
  tauto

/-- The occupied and missing row blocks on the actual occupied opposite bank
inherit the ambient Clifford Gram identity. -/
theorem split_bank_gram (S : Finset (Q 9)) (A : Finset (Fin 9)) (z : Q 9) (b : Bool) :
    let L := parityBank S A z b
    let H := (parityBank univ A z b).filter (fun x => x ∉ S)
    let R := parityBank S A z (!b)
    let B := maskedBlock A L R
    let C := maskedBlock A H R
    Bᵀ * B + Cᵀ * C = (A.card : ℝ) • 1 := by
  classical
  dsimp only
  let F := parityBank univ A z b
  let L := parityBank S A z b
  let H := F.filter (fun x => x ∉ S)
  have hL : L ⊆ F := bank_subset_full S A z b
  have hH : H = F \ L := holes_eq_sdiff S A z b
  have hdisj : Disjoint L H := by
    rw [hH]
    exact disjoint_sdiff
  have hpart : L ∪ H = F := by
    rw [hH, Finset.union_comm, Finset.sdiff_union_of_subset hL]
  simp only [maskedBlock_eq_signed]
  refine split_gram_restrict (signed (maskWeight A)) F (parityBank univ A z (!b))
    L H (parityBank S A z (!b)) hdisj hpart
    (bank_subset_full S A z (!b)) (A.card : ℝ) ?_
  simpa only [maskedBlock_eq_signed] using full_bank_gram A z b

/-- The five-axis specialization used by the compression argument. -/
theorem five_axis_split_gram (S : Finset (Q 9)) (A : Finset (Fin 9))
    (hA : A.card = 5) (z : Q 9) (b : Bool) :
    let L := parityBank S A z b
    let H := (parityBank univ A z b).filter (fun x => x ∉ S)
    let R := parityBank S A z (!b)
    let B := maskedBlock A L R
    let C := maskedBlock A H R
    Bᵀ * B + Cᵀ * C = (5 : ℝ) • 1 := by
  simpa only [hA, Nat.cast_ofNat] using split_bank_gram S A z b

/-- Each full parity bank on five free axes contains sixteen vertices. -/
theorem full_bank_card (A : Finset (Fin 9)) (hA : A.card = 5) (z : Q 9) (b : Bool) :
    (parityBank univ A z b).card = 16 := by
  classical
  let e : Fin 5 ↪ Fin 9 := (Finset.equivFinOfCardEq hA).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  have he : (univ : Finset (Fin 5)).map e = A := by
    ext j
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Finset.equivFinOfCardEq hA).symm i).property
    · intro hj
      refine ⟨Finset.equivFinOfCardEq hA ⟨j, hj⟩, ?_⟩
      exact congrArg Subtype.val ((Finset.equivFinOfCardEq hA).symm_apply_apply ⟨j, hj⟩)
  rw [← he]
  exact five_axis_parity_fibre_card e z b

/-- The row-cardinality hypothesis of the compression lemma on the same
occupied and missing rows. -/
theorem five_axis_row_card (S : Finset (Q 9)) (A : Finset (Fin 9))
    (hA : A.card = 5) (z : Q 9) (b : Bool) :
    let L := parityBank S A z b
    let H := (parityBank univ A z b).filter (fun x => x ∉ S)
    Fintype.card (↥L) + Fintype.card (↥H) = 16 := by
  dsimp only
  simp only [Fintype.card_coe]
  rw [holes_eq_sdiff, add_comm,
    Finset.card_sdiff_add_card_eq_card (bank_subset_full S A z b),
    full_bank_card A hA z b]

end FiveCubeFreeParityGram
