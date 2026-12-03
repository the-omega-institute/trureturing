/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiColumnRelations
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiColumnRelations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Quotient.Basic]
   utility: none
   digest: Column filtration relations in the reduced integer Laplacian quotient. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiPathColumns
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

private theorem sum_kernel_squares (k : ℕ) :
    (∑ x ∈ Finset.range (3 * k + 2), pathKernelEntry x ^ 2) = 2 * (k : ℤ) + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have ha : (3 * k + 2) % 3 = 2 := by omega
    have hb : (3 * k + 2 + 1) % 3 = 0 := by omega
    have hc : (3 * k + 2 + 1 + 1) % 3 = 1 := by omega
    simp [pathKernelEntry, ha, hb, hc]
    ring

/-- The weighted pairing of the primitive kernel vector is twice the width. -/
theorem pathKernel_weighted_pairing {n : ℕ} (h : (n + 1) % 3 = 2) :
    pathKernelVector (n + 1) ⬝ᵥ
      (fun x => pathWeight x * pathKernelVector (n + 1) x) = 2 * (n + 1 : ℕ) := by
  have hs : (∑ x : Fin (n + 1), pathKernelVector (n + 1) x ^ 2) =
      2 * ((n + 1) / 3 : ℕ) + 2 := by
    change (∑ x : Fin (n + 1), pathKernelEntry x.val ^ 2) = _
    rw [← Finset.sum_range (fun x => pathKernelEntry x ^ 2)]
    exact (show ∑ x ∈ Finset.range (n + 1), pathKernelEntry x ^ 2 =
        2 * (((n + 1) / 3 : ℕ) : ℤ) + 2 from by
      conv_lhs => rw [show n + 1 = 3 * ((n + 1) / 3) + 2 by omega]
      exact sum_kernel_squares _)
  have hl : pathKernelVector (n + 1) (Fin.last n) = -1 := by
    have hm : n % 3 = 1 := by omega
    simp [pathKernelEntry, hm]
  have hp (x : Fin (n + 1)) :
      pathWeight x = 3 - (if x = 0 then 1 else 0) -
        (if x = Fin.last n then 1 else 0) := by
    rw [pathWeight_eq]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
    split_ifs <;> omega
  simp only [dotProduct, hp]
  have expand (x : Fin (n + 1)) :
      pathKernelVector (n + 1) x *
        ((3 - (if x = 0 then 1 else 0) - (if x = Fin.last n then 1 else 0)) *
          pathKernelVector (n + 1) x) =
      3 * pathKernelVector (n + 1) x ^ 2 -
        (if x = 0 then pathKernelVector (n + 1) x ^ 2 else 0) -
        (if x = Fin.last n then pathKernelVector (n + 1) x ^ 2 else 0) := by
    split_ifs <;> ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  have hz : pathKernelVector (n + 1) 0 = 1 := rfl
  simp [hl, hz]
  omega

/-- Extend a row vector by zero outside the selected grid column. -/
def putColumn {i j : ℕ} (b : Fin j) (f : Fin i → ℤ) (v : Fin i × Fin j) : ℤ :=
  if v.2 = b then f v.1 else 0

theorem laplacian_putColumn {i j : ℕ} (b : Fin j) (f : Fin i → ℤ) (x : Fin i) (c : Fin j) :
    (laplacian i j *ᵥ putColumn b f) (x, c) =
      (if c = b then pathWeight x * pathWeight b * f x else 0) -
      (if b ∈ closedPath c then (pathBlock i *ᵥ f) x else 0) := by
  rw [laplacian_apply, pathBlock_mulVec]
  simp only [putColumn]
  simp only [Finset.sum_ite_eq']
  by_cases hc : c = b
  · subst c
    simp
  · by_cases hb : b ∈ closedPath c <;> simp [hc, hb]

def corner (n m : ℕ) : Fin (n + 1) × Fin (m + 1) := (0, 0)

abbrev OffCorner (n m : ℕ) := {v : Fin (n + 1) × Fin (m + 1) // v ≠ corner n m}

abbrev CornerGroup (n m : ℕ) :=
  (OffCorner n m → ℤ) ⧸ LinearMap.range (reducedLaplacian (corner n m)).mulVecLin

noncomputable def columnClass {n m : ℕ} (b : Fin (m + 1)) :
    (Fin (n + 1) → ℤ) →ₗ[ℤ] CornerGroup n m :=
  (LinearMap.range (reducedLaplacian (corner n m)).mulVecLin).mkQ.comp ({
    toFun := fun f v => putColumn b f v.val
    map_add' := fun f g => funext fun v => by by_cases h : v.val.2 = b <;> simp [putColumn, h]
    map_smul' := fun a f => funext fun v => by by_cases h : v.val.2 = b <;> simp [putColumn, h]
  } : (Fin (n + 1) → ℤ) →ₗ[ℤ] (OffCorner n m → ℤ))

private theorem reduced_full_image {n m : ℕ} (f : Fin (n + 1) × Fin (m + 1) → ℤ) :
    (fun v : OffCorner n m => (laplacian (n + 1) (m + 1) *ᵥ f) v.val) ∈
      LinearMap.range (reducedLaplacian (corner n m)).mulVecLin := by
  let s := corner n m
  let g : Fin (n + 1) × Fin (m + 1) → ℤ := f - f s • (1 : Fin (n + 1) × Fin (m + 1) → ℤ)
  have hg : g s = 0 := by simp [g]
  have hL : laplacian (n + 1) (m + 1) *ᵥ g = laplacian (n + 1) (m + 1) *ᵥ f := by
    dsimp only [g]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul,
      (kingGraph (n + 1) (m + 1)).lapMatrix_mulVec_one_eq_zero ℤ, smul_zero, sub_zero]
  refine ⟨fun v => g v.val, funext fun v => ?_⟩
  rw [← hL]
  change _ = ∑ w, laplacian (n + 1) (m + 1) v.val w * g w
  rw [Fintype.sum_eq_add_sum_subtype_ne _ s, hg, mul_zero, zero_add]
  rfl

/-- Summing the full Laplacian relations against the singular kernel vector
kills the weighted column in the grounded integer cokernel. -/
theorem weighted_column_relation {n m : ℕ} (hn : 1 ≤ n) (h : (n + 1) % 3 = 2)
    (b : Fin (m + 1)) :
    columnClass (n := n) b
      (fun x => pathWeight b * (pathWeight x * pathKernelVector (n + 1) x)) = 0 := by
  change (LinearMap.range (reducedLaplacian (corner n m)).mulVecLin).mkQ
      (fun v => putColumn b
        (fun x => pathWeight b * (pathWeight x * pathKernelVector (n + 1) x)) v.val) = 0
  change Submodule.Quotient.mk _ = (0 : CornerGroup n m)
  rw [Submodule.Quotient.mk_eq_zero]
  have he : (fun v : OffCorner n m => putColumn b
        (fun x => pathWeight b * (pathWeight x * pathKernelVector (n + 1) x)) v.val) =
      (fun v : OffCorner n m => (laplacian (n + 1) (m + 1) *ᵥ
        putColumn b (pathKernelVector (n + 1))) v.val) := by
    ext v
    rcases v with ⟨⟨x, c⟩, _⟩
    rw [laplacian_putColumn, pathBlock_periodic_kernel hn h]
    simp only [Pi.zero_apply, ite_self, sub_zero, putColumn]
    split_ifs <;> ring
  rw [he]
  exact reduced_full_image _

/-- The image of all earlier columns in the grounded integer cokernel. -/
noncomputable def earlierColumns {n m : ℕ} (b : ℕ) : Submodule ℤ (CornerGroup n m) :=
  ⨆ c : {c : Fin (m + 1) // c.val < b}, LinearMap.range (columnClass c.val)

theorem column_mem_earlier {n m b : ℕ} (c : Fin (m + 1)) (hc : c.val < b)
    (f : Fin (n + 1) → ℤ) :
    columnClass c f ∈ earlierColumns b :=
  (le_iSup (fun c : {c : Fin (m + 1) // c.val < b} => LinearMap.range (columnClass c.val))
    ⟨c, hc⟩) (LinearMap.mem_range_self _ f)

/-- The preceding column kills the closed adjacency image modulo earlier columns.
The full relation includes the corner column even though the corner row is deleted. -/
theorem pathBlock_column_mem_earlier {n m : ℕ} (b : Fin (m + 1)) (hb : 0 < b.val)
    (f : Fin (n + 1) → ℤ) :
    columnClass b (pathBlock (n + 1) *ᵥ f) ∈ earlierColumns b.val := by
  let p : Fin (m + 1) := ⟨b.val - 1, by omega⟩
  let q : Fin (n + 1) → ℤ := pathBlock (n + 1) *ᵥ f
  let earlierPart (c : Fin (m + 1)) (x : Fin (n + 1)) : ℤ :=
    (if c = p then pathWeight x * pathWeight p * f x else 0) -
      (if p ∈ closedPath c then q x else 0)
  have hsupport (c : Fin (m + 1)) (hc : ¬c.val < b.val) :
      earlierPart c = if c = b then -q else 0 := by
    have hcp : c ≠ p := by intro h; have := congrArg Fin.val h; dsimp [p] at this; omega
    have hmem : p ∈ closedPath c ↔ c = b := by
      rw [mem_closedPath_iff, abs_le, Fin.ext_iff]
      dsimp [p]
      omega
    ext x
    simp [earlierPart, hcp, hmem]
    split_ifs <;> rfl
  have hl : (∑ c : Fin (m + 1), columnClass c (earlierPart c)) = 0 := by
    let N := LinearMap.range (reducedLaplacian (corner n m)).mulVecLin
    change (∑ c : Fin (m + 1), N.mkQ (fun v => putColumn c (earlierPart c) v.val)) = 0
    rw [← map_sum]
    have he : (∑ c : Fin (m + 1), fun v : OffCorner n m => putColumn c (earlierPart c) v.val) =
        (fun v : OffCorner n m => (laplacian (n + 1) (m + 1) *ᵥ putColumn p f) v.val) := by
      ext v
      rw [Finset.sum_apply, laplacian_putColumn]
      simp [putColumn, earlierPart, q]
    rw [he]
    exact (Submodule.Quotient.mk_eq_zero N).mpr (reduced_full_image _)
  have he : (∑ c : Fin (m + 1), columnClass c (earlierPart c)) =
      (∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) => c.val < b.val),
        columnClass c (earlierPart c)) - columnClass b q := by
    classical
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun c : Fin (m + 1) => c.val < b.val)]
    rw [sub_eq_add_neg]
    congr 1
    rw [Finset.sum_eq_single_of_mem b (by simp)]
    · rw [hsupport b (by simp), ite_eq_left rfl, map_neg]
    · intro c hc hcb
      simp only [mem_filter] at hc
      rw [hsupport c hc.2, ite_eq_right hcb, map_zero]
  rw [he, sub_eq_zero] at hl
  rw [← hl]
  exact Submodule.sum_mem _ fun c hc => column_mem_earlier c (Finset.mem_filter.mp hc).2 _

end GaoLiStrongPath
