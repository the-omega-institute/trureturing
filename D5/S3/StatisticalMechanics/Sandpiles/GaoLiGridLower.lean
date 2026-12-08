/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiGridLower
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiGridLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient]
   utility: none
   digest: Independent earlier-parent choices bound the corner critical group order from below. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiMatrixTreeLower
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiColumnRelations
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

/-- Grid vertices in column-major order. -/
def columnMajor (n m : ℕ) :
    Fin (n + 1) × Fin (m + 1) ≃ Fin ((m + 1) * (n + 1)) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

private theorem columnMajor_val {n m : ℕ} (v : Fin (n + 1) × Fin (m + 1)) :
    (columnMajor n m v).val = v.1.val + (n + 1) * v.2.val := rfl

theorem columnMajor_lt {n m : ℕ} (u v : Fin (n + 1) × Fin (m + 1)) :
    columnMajor n m u < columnMajor n m v ↔ u.2 < v.2 ∨ u.2 = v.2 ∧ u.1 < v.1 := by
  have hlt (a b : Fin (n + 1) × Fin (m + 1)) (hab : a.2 < b.2) :
      columnMajor n m a < columnMajor n m b := by
    change (columnMajor n m a).val < (columnMajor n m b).val
    rw [columnMajor_val, columnMajor_val]
    have hh := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt hab)
    rw [Nat.mul_succ] at hh
    have := a.1.isLt
    omega
  rcases lt_trichotomy u.2 v.2 with h | h | h
  · simp [hlt u v h, h]
  · change (columnMajor n m u).val < (columnMajor n m v).val ↔ _
    rw [columnMajor_val, columnMajor_val, h]
    simp only [lt_self_iff_false, true_and, false_or, Fin.lt_def]
    omega
  · simp [not_lt_of_gt (hlt v u h), not_lt_of_gt h, h.ne']

private def putColumnEmbedding {n m : ℕ} (b : Fin (m + 1)) :
    Fin (n + 1) ↪ (Fin (n + 1) × Fin (m + 1)) :=
  ⟨fun x => (x, b), fun _ _ h => congrArg Prod.fst h⟩

/-- Earlier neighbors come from the previous column and the preceding row. -/
def earlierNeighbors {n m : ℕ} (v : Fin (n + 1) × Fin (m + 1)) :
    Finset (Fin (n + 1) × Fin (m + 1)) :=
  (if h : 0 < v.2.val then
    (closedPath v.1).map (putColumnEmbedding ⟨v.2.val - 1, by omega⟩) else ∅) ∪
  (if h : 0 < v.1.val then {((⟨v.1.val - 1, by omega⟩ : Fin (n + 1)), v.2)} else ∅)

theorem mem_earlierNeighbors {n m : ℕ} (v u : Fin (n + 1) × Fin (m + 1)) :
    u ∈ earlierNeighbors v ↔
      columnMajor n m u < columnMajor n m v ∧ (kingGraph (n + 1) (m + 1)).Adj u v := by
  rcases v with ⟨x, b⟩
  rcases u with ⟨y, c⟩
  rw [columnMajor_lt, kingGraph_adj]
  have hp (a : Fin (m + 1)) :
      (y, c) ∈ (closedPath x).map (putColumnEmbedding a) ↔
        |(y.val : ℤ) - x.val| ≤ 1 ∧ c = a := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, hz, he⟩
      change (z, a) = (y, c) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [mem_closedPath_iff, abs_le] at hz
      exact ⟨abs_le.mpr (by omega), rfl⟩
    · rintro ⟨hy, rfl⟩
      refine ⟨y, (mem_closedPath_iff x y).mpr ?_, rfl⟩
      rw [abs_le] at hy ⊢
      omega
  simp only [earlierNeighbors, Finset.mem_union]
  split_ifs <;> simp only [hp, Finset.notMem_empty, Finset.mem_singleton,
    Prod.mk.injEq, ne_eq, Fin.ext_iff, Fin.lt_def, abs_le, false_or, or_false] <;> try omega
  exact iff_false_intro (fun h => by rcases h.1 with h | ⟨_, h⟩ <;> omega) |>.symm

private theorem earlierNeighbors_card {n m : ℕ} (v : Fin (n + 1) × Fin (m + 1)) :
    (earlierNeighbors v).card =
      (if v.2.val = 0 then 0 else (pathWeight v.1).toNat) +
      (if v.1.val = 0 then 0 else 1) := by
  classical
  unfold earlierNeighbors
  rw [Finset.card_union_of_disjoint]
  · simp only [pathWeight, Int.toNat_natCast]
    split_ifs <;> simp only [Finset.card_map, Finset.card_empty, Finset.card_singleton] <;> omega
  · split_ifs with hb hx
    · rw [Finset.disjoint_singleton_right]
      intro h
      obtain ⟨y, _, hh⟩ := Finset.mem_map.mp h
      have hc := congrArg (fun v : Fin (n + 1) × Fin (m + 1) => v.2.val) hh
      change v.2.val - 1 = v.2.val at hc
      omega
    all_goals simp

private def parentCount {n m : ℕ} (v : Fin (n + 1) × Fin (m + 1)) : ℕ :=
  if v.2 = 0 then 1 else
    if v.1 = 0 then 2 else if v.1 = Fin.last n then 3 else 4

private theorem parentCount_eq {n m : ℕ} (hn : 1 ≤ n)
    (v : Fin (n + 1) × Fin (m + 1)) (hv : v ≠ corner n m) :
    (earlierNeighbors v).card = parentCount v := by
  rcases v with ⟨x, b⟩
  rw [earlierNeighbors_card]
  have hv' : ¬ (x.val = 0 ∧ b.val = 0) := by
    simpa only [corner, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] using hv
  simp only [parentCount, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  rw [pathWeight_eq]
  split_ifs <;> omega

private noncomputable def labelledKing (n m : ℕ) :
    SimpleGraph (Fin ((m + 1) * (n + 1))) :=
  (kingGraph (n + 1) (m + 1)).comap (columnMajor n m).symm

private noncomputable def offCornerEquiv {n m : ℕ} :
    OffCorner n m ≃ {v : Fin ((m + 1) * (n + 1)) // v ≠ columnMajor n m (corner n m)} :=
  Equiv.subtypeEquiv (columnMajor n m) (fun _ => (columnMajor n m).injective.ne_iff.symm)

private theorem assignment_card_king {n m : ℕ} (hn : 1 ≤ n) :
    Nat.card (EarlierAssignment (columnMajor n m (corner n m)) (labelledKing n m)) =
      (6 * 4 ^ (n - 1)) ^ m := by
  classical
  let e := columnMajor n m
  let r := e (corner n m)
  have hc (v : {v : Fin ((m + 1) * (n + 1)) // v ≠ r}) :
      Fintype.card {p : Fin ((m + 1) * (n + 1)) // p < v.val ∧ (labelledKing n m).Adj p v.val} =
      parentCount (e.symm v.val) := by
    have hv : e.symm v.val ≠ corner n m :=
      fun h => v.property (by change v.val = e (corner n m); rw [← h, e.apply_symm_apply])
    let E := Equiv.subtypeEquiv e (p := fun p => p ∈ earlierNeighbors (e.symm v.val))
      (q := fun p => p < v.val ∧ (labelledKing n m).Adj p v.val) (by
        intro p
        rw [mem_earlierNeighbors, show columnMajor n m (e.symm v.val) = v.val from e.apply_symm_apply _]
        simp [labelledKing, e])
    rw [← Fintype.card_congr E, Fintype.card_coe, parentCount_eq hn _ hv]
  change Nat.card (EarlierAssignment r (labelledKing n m)) = _
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (∀ v : {v : Fin ((m + 1) * (n + 1)) // v ≠ r},
    {p : Fin ((m + 1) * (n + 1)) // p < v.val ∧ (labelledKing n m).Adj p v.val}) = _
  rw [Fintype.card_pi]
  simp_rw [hc]
  have hprod : (∏ v : {v : Fin ((m + 1) * (n + 1)) // v ≠ r}, parentCount (e.symm v.val)) =
      ∏ v : OffCorner n m, parentCount v.val := by
    apply Fintype.prod_equiv (offCornerEquiv (n := n) (m := m)).symm
    intro v
    rfl
  rw [hprod]
  have hfactor := Fintype.prod_eq_mul_prod_subtype_ne parentCount (corner n m)
  rw [show parentCount (corner n m) = 1 from rfl, one_mul] at hfactor
  rw [← hfactor, Fintype.prod_prod_type_right]
  have hfirst : (∏ x : Fin (n + 1), parentCount (x, (0 : Fin (m + 1)))) = 1 := by
    simp [parentCount]
  have hlater (b : Fin (m + 1)) (hb : b ≠ 0) :
      (∏ x : Fin (n + 1), parentCount (x, b)) = 6 * 4 ^ (n - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Fin.prod_univ_succ]
    rw [Fin.prod_univ_castSucc]
    have hmid (x : Fin k) : parentCount (x.castSucc.succ, b) = 4 := by
      have hz : x.castSucc.succ ≠ 0 := Fin.succ_ne_zero _
      have hl : x.castSucc.succ ≠ Fin.last (k + 1) := by
        intro h
        have hh := congrArg Fin.val h
        simp at hh
        omega
      simp [parentCount, hb, hz, hl]
    simp_rw [hmid]
    simp [parentCount, hb, Fin.last, Fin.ext_iff]
    ring
  rw [Fin.prod_univ_succ, hfirst, one_mul]
  simp_rw [hlater _ (Fin.succ_ne_zero _)]
  simp

private theorem laplacian_offdiag {n m : ℕ} (v w : Fin (n + 1) × Fin (m + 1)) (h : v ≠ w) :
    laplacian (n + 1) (m + 1) v w = if (kingGraph (n + 1) (m + 1)).Adj v w then -1 else 0 := by
  by_cases ha : (kingGraph (n + 1) (m + 1)).Adj v w <;>
    simp [laplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, h, ha]

/-- Earlier-parent choices certify a positive lower bound for the corner minor. -/
theorem corner_det_lower {n m : ℕ} (hn : 1 ≤ n) :
    ((6 * 4 ^ (n - 1)) ^ m : ℤ) ≤ (reducedLaplacian (corner n m)).det := by
  classical
  let e := columnMajor n m
  let L := (laplacian (n + 1) (m + 1)).submatrix e.symm e.symm
  have hcol (j : Fin ((m + 1) * (n + 1))) : ∑ i, L i j = 0 := by
    have hh : (∑ i, L i j) = ∑ v, laplacian (n + 1) (m + 1) v (e.symm j) := by
      exact Fintype.sum_equiv e.symm _ _ (fun i => rfl)
    have hz := sum_laplacian_eq_zero (spike (e.symm j))
    simpa [hh, Matrix.mulVec, dotProduct, spike, mul_ite] using hz
  have hoff (a b : Fin ((m + 1) * (n + 1))) (h : a ≠ b) :
      L a b = if (labelledKing n m).Adj a b then -1 else 0 := by
    have he := laplacian_offdiag (e.symm a) (e.symm b) (e.symm.injective.ne h)
    by_cases ha : (labelledKing n m).Adj a b
    · have ha' : (kingGraph (n + 1) (m + 1)).Adj (e.symm a) (e.symm b) := ha
      simpa only [L, Matrix.submatrix_apply, ite_eq_left ha, ite_eq_left ha'] using he
    · have ha' : ¬ (kingGraph (n + 1) (m + 1)).Adj (e.symm a) (e.symm b) := ha
      simpa only [L, Matrix.submatrix_apply, ite_eq_right ha, ite_eq_right ha'] using he
  have hb := det_ge_earlierAssignments (labelledKing n m) (e (corner n m)) L hcol hoff
  rw [assignment_card_king hn] at hb
  have hdet : (L.submatrix (Subtype.val : {v // v ≠ e (corner n m)} → _) Subtype.val).det =
      (reducedLaplacian (corner n m)).det := by
    rw [← Matrix.det_submatrix_equiv_self offCornerEquiv]
    congr 1
    ext a b
    simp [L, e, offCornerEquiv]
  rw [hdet] at hb
  exact_mod_cast hb

/-- The corner cokernel has the order given by the positive corner determinant. -/
theorem criticalGroup_card_eq_det {n m : ℕ} (hn : 1 ≤ n) :
    Nat.card (CornerGroup n m) = (reducedLaplacian (corner n m)).det.natAbs := by
  classical
  let A := reducedLaplacian (corner n m)
  have hd : A.det ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity) (corner_det_lower (m := m) hn))
  rw [show CornerGroup n m = ((OffCorner n m → ℤ) ⧸ LinearMap.range A.mulVecLin) from rfl,
    Matrix.range_mulVecLin]
  let v : OffCorner n m → (OffCorner n m → ℤ) := A.col
  let b := Pi.basisFun ℤ (OffCorner n m)
  have hb : b.toMatrix v = A := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    rfl
  have hlin : LinearIndependent ℤ v := Matrix.linearIndependent_cols_of_det_ne_zero hd
  let bQ := Module.Basis.span hlin
  have hQ : ((↑) ∘ bQ : OffCorner n m → (OffCorner n m → ℤ)) = v := by
    funext i
    exact congrArg Subtype.val (Module.Basis.span_apply hlin i)
  have hh := Submodule.natAbs_det_basis_change b (Submodule.span ℤ (Set.range v)) bQ
  rw [hQ, Module.Basis.det_apply, hb] at hh
  exact hh.symm

/-- The earlier-parent spanning trees give the order bound needed for Gao–Li. -/
theorem criticalGroup_card_lower {n m : ℕ} (hn : 1 ≤ n) :
    (6 * 4 ^ (n - 1)) ^ m ≤ Nat.card (CornerGroup n m) := by
  rw [criticalGroup_card_eq_det hn]
  have hl := corner_det_lower (m := m) hn
  have hp : 0 ≤ (reducedLaplacian (corner n m)).det := le_trans (by positivity) hl
  exact_mod_cast (show (((6 * 4 ^ (n - 1)) ^ m : ℕ) : ℤ) ≤
    ((reducedLaplacian (corner n m)).det.natAbs : ℤ) by
      rw [Int.natAbs_of_nonneg hp]
      exact_mod_cast hl)

end GaoLiStrongPath
