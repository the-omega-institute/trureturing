/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/CyclicViews
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/CyclicViews
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/CyclicViews.cyclic_joint_rank; instance=D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/CyclicViews.cyclic_joint_rank_lower
   digest: Coordinate permutations give joint rank 66 on fixed-marginal perturbations. Independent phase masks lower the rank to 65, and one shared-reference quadrature restores it. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
import Mathlib.Logic.Equiv.Fin.Basic
import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Vector.Basic

/-!
# Joint cyclic views of a four-digit angular lookup

For a fixed marginal law in the original coordinates, joint cyclic views
have rank 66. At most two views give rank at most 53. Independent quarter-turn
masking removes one direction, which an imaginary quadrature recovers.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
  (readout_cellChange Perturbation Interior Row Column cellChange phaseOrbit)

abbrev RootPermutation := Equiv.Perm Coordinate

def rename (σ : RootPermutation) (v : Vertex) : Vertex := fun i => v (σ.symm i)

def renameDigit (σ : RootPermutation) (d : Digit) : Digit :=
  d.lastCases 3 (fun i => (σ i).castSucc)

private theorem root_entry (i j : Coordinate) : root i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem rename_root (σ : RootPermutation) (j : Coordinate) :
    rename σ (root j) = root (σ j) := by
  funext i
  simp [rename, root_entry, Equiv.eq_symm_apply]

private theorem child_corner (A : Frame) (c j : Coordinate) :
    child A c.castSucc j = if j = c then A c else A c + A j := by
  fin_cases c <;> fin_cases j <;> simp [child] <;> exact add_comm _ _

private theorem child_center (A : Frame) (j : Coordinate) :
    child A 3 j = ∑ k : Coordinate, if k = j then 0 else A k := by
  fin_cases j <;> simp [child, Fin.sum_univ_succ]
  exact add_comm _ _

private theorem rename_child (σ : RootPermutation) (A B : Frame)
    (parent : ∀ j, rename σ (A j) = B (σ j)) (d : Digit) (j : Coordinate) :
    rename σ (child A d j) = child B (renameDigit σ d) (σ j) := by
  induction d using Fin.lastCases with
  | last =>
      change rename σ (child A 3 j) = child B 3 (σ j)
      rw [child_center, child_center]
      funext i
      simp only [rename, Finset.sum_apply]
      calc
        _ = ∑ k : Coordinate, (if σ k = σ j then 0 else B (σ k)) i := by
          apply Finset.sum_congr rfl
          intro k _
          have eq : A k (σ.symm i) = B (σ k) i := congrFun (parent k) i
          by_cases same : k = j
          · subst k
            simp
          · rw [ite_eq_right same, ite_eq_right (fun e => same (σ.injective e))]
            exact eq
        _ = _ := Equiv.sum_comp σ (fun k => (if k = σ j then 0 else B k) i)
  | cast c =>
      simp only [renameDigit, Fin.lastCases_castSucc, child_corner, Equiv.apply_eq_iff_eq]
      by_cases same : j = c
      · simp [same, parent c]
      · simp only [ite_eq_right same]
        exact congrArg₂ (· + ·) (parent c) (parent j)

def reindex (σ : RootPermutation) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, index =>
      4 * reindex σ n (index / 4) + (renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩).val

private theorem reindex_mod (σ : RootPermutation) (n index : ℕ) :
    reindex σ (n+1) index % 4 = (renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩).val := by
  unfold reindex
  have bound := (renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩).isLt
  omega

private theorem reindex_div (σ : RootPermutation) (n index : ℕ) :
    reindex σ (n+1) index / 4 = reindex σ n (index / 4) := by
  change (4 * reindex σ n (index / 4) +
    (renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩).val) / 4 = reindex σ n (index / 4)
  have bound := (renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩).isLt
  omega

theorem reindex_bound (σ : RootPermutation) (n index : ℕ) : reindex σ n index < 4^n := by
  induction n generalizing index with
  | zero => simp [reindex]
  | succ n ih =>
      unfold reindex
      rw [pow_succ]
      have smaller := ih (index / 4)
      have bound := (renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩).isLt
      omega

/-- Each child inherits the parent coordinate permutation. The same statement
holds on the integer representatives, before normalizing the rays. -/
theorem reindex_matches (σ : RootPermutation) (n index : ℕ) (j : Coordinate) :
    rename σ (frameAt n index j) = frameAt n (reindex σ n index) (σ j) := by
  induction n generalizing index j with
  | zero => exact rename_root σ j
  | succ n ih =>
      simp only [frameAt]
      rw [reindex_div]
      have digit : (⟨reindex σ (n+1) index % 4, Nat.mod_lt _ (by decide)⟩ : Digit) =
          renameDigit σ ⟨index % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext (reindex_mod σ n index)
      rw [digit]
      exact rename_child σ _ _ (ih (index / 4)) _ j

/-- An inverse modulo any nontrivial residue ring certifies a real rank lower bound
for an integer observation matrix. -/
theorem rank_lower_of_modular_inverse {m n r modulus : ℕ} [NeZero modulus]
    [Nontrivial (ZMod modulus)] (A : Matrix (Fin m) (Fin n) ℤ)
    (rows : Fin r → Fin m) (cols : Fin r → Fin n) (B : Matrix (Fin r) (Fin r) (ZMod modulus))
    (witness : (A.submatrix rows cols).map (Int.castRingHom (ZMod modulus)) * B = 1) :
    r ≤ (A.map (Int.castRingHom ℝ)).rank := by
  let minor := A.submatrix rows cols
  let reduced := minor.map (Int.castRingHom (ZMod modulus))
  have nonzero : minor.det ≠ 0 := by
    intro zero
    have redZero : reduced.det = 0 := by
      change ((Int.castRingHom (ZMod modulus)).mapMatrix minor).det = 0
      rw [← (Int.castRingHom (ZMod modulus)).map_det, zero, map_zero]
    have identity : reduced.det * B.det = 1 := by
      rw [← Matrix.det_mul]
      exact (congrArg Matrix.det witness).trans Matrix.det_one
    rw [redZero, zero_mul] at identity
    exact zero_ne_one identity
  let realMinor := minor.map (Int.castRingHom ℝ)
  have realNonzero : realMinor.det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix minor).det ≠ 0
    rw [← (Int.castRingHom ℝ).map_det]
    change ((minor.det : ℤ) : ℝ) ≠ 0
    exact_mod_cast nonzero
  have full : realMinor.rank = r := by simp [Matrix.rank_of_det_ne_zero realNonzero]
  rw [← full]
  exact Matrix.rank_submatrix_le (A.map (Int.castRingHom ℝ)) rows cols


abbrev Port := Fin 6
abbrev Cell := Address 4
abbrev Rectangle := Fin 189

private def rootPerm : Port → RootPermutation :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1), Equiv.swap 0 2]

def observed (port : Port) (cell : Cell) : Phase :=
  tableReader ⟨reindex (rootPerm port) 4 cell.val, reindex_bound _ _ _⟩

private def encodeDigits {base : ℕ} : {n : ℕ} → (Fin n → Fin base) → ℕ
  | 0, _ => 0
  | _ + 1, a => (a 0).val + base * encodeDigits (fun i => a i.succ)

private theorem encodeDigits_injective {base n : ℕ} (pos : 0 < base) :
    Function.Injective (encodeDigits (base := base) (n := n)) := by
  induction n with
  | zero =>
      intro a b _
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      intro a b h
      simp only [encodeDigits] at h
      have head : (a 0).val = (b 0).val := by
        have residues := congrArg (fun z : ℕ => z % base) h
        simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a 0).isLt,
          Nat.mod_eq_of_lt (b 0).isLt] using residues
      have tail : (fun i : Fin n => a i.succ) = fun i : Fin n => b i.succ := by
        apply ih
        exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel (head ▸ h))
      funext i
      cases i using Fin.cases with
      | zero => exact Fin.ext head
      | succ i => exact congrFun tail i

private theorem digits_eq_iff {base n : ℕ} (pos : 0 < base) (a b : Fin n → Fin base) :
    encodeDigits a = encodeDigits b ↔ ∀ i, a i = b i := by
  constructor
  · intro h i
    exact congrFun (encodeDigits_injective pos h) i
  · intro h
    exact congrArg encodeDigits (funext h)

private def rawSignature (cell : Cell) : ℕ :=
  (observed 0 cell).val + 10 * ((observed 1 cell).val + 10 *
    ((observed 2 cell).val + 10 * ((observed 3 cell).val + 10 *
      ((observed 4 cell).val + 10 * (observed 5 cell).val))))

/-- The integer signature groups precisely cells with the same six raw labels. -/
theorem raw_signature_eq_iff (u v : Cell) : rawSignature u = rawSignature v ↔
    ∀ p : Port, observed p u = observed p v := by
  change encodeDigits (fun p : Port => observed p u) = encodeDigits (fun p : Port => observed p v) ↔ _
  exact digits_eq_iff (by decide) _ _

private def incidence {Label : Type} [DecidableEq Label] (label : Cell → Label) :
    Matrix Cell Rectangle ℤ :=
  fun i j =>
    let g := j.val / 3 + 1
    let h := j.val % 3 + 1
    let read (k : Cell) : ℤ := if label k = label i then 1 else 0
    read ⟨4*g+h, by have b := j.isLt; omega⟩ -
    read ⟨h, by have b := j.isLt; omega⟩ -
    read ⟨4*g, by have b := j.isLt; omega⟩ +
    read 0

def cellIndex : Fin 64 × Fin 4 ≃ Cell := finProdFinEquiv

def rectangleIndex : Fin 63 × Fin 3 ≃ Rectangle := finProdFinEquiv

private theorem rectangleRow (g : Fin 63) (h : Fin 3) :
    (rectangleIndex (g,h)).val / 3 = g.val := by
  change (h.val + 3 * g.val) / 3 = g.val
  have lt := h.isLt
  omega

private theorem rectangleColumn (g : Fin 63) (h : Fin 3) :
    (rectangleIndex (g,h)).val % 3 = h.val := by
  change (h.val + 3 * g.val) % 3 = h.val
  have lt := h.isLt
  omega

private theorem incidence_apply {Label : Type} [DecidableEq Label] (label : Cell → Label)
    (i : Cell) (g : Fin 63) (h : Fin 3) :
    ((incidence label i (rectangleIndex (g,h)) : ℤ) : ℝ) =
      let read (g : Fin 64) (h : Fin 4) : ℝ :=
        if label (cellIndex (g,h)) = label i then 1 else 0
      read g.succ h.succ - read 0 h.succ - read g.succ 0 + read 0 0 := by
  have cellA : (⟨4 * (g.val + 1) + (h.val + 1), by have b := g.isLt; have c := h.isLt; omega⟩ : Cell) =
      cellIndex (g.succ, h.succ) := by
    apply Fin.ext
    change 4 * (g.val + 1) + (h.val + 1) = (h.val + 1) + 4 * (g.val + 1)
    omega
  have cellB : (⟨h.val + 1, by have c := h.isLt; omega⟩ : Cell) = cellIndex (0, h.succ) := rfl
  have cellC : (⟨4 * (g.val + 1), by have b := g.isLt; omega⟩ : Cell) = cellIndex (g.succ, 0) := by
    apply Fin.ext
    change 4 * (g.val + 1) = 0 + 4 * (g.val + 1)
    omega
  change _ = _
  simp only [incidence, rectangleRow, rectangleColumn, cellA, cellB, cellC, Int.cast_add, Int.cast_sub]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
  rfl

set_option maxRecDepth 8000 in
/-- The ranked matrix is the push-forward of a fixed-marginal cell perturbation. -/
private theorem incidence_is_readout {Label : Type} [DecidableEq Label] (label : Cell → Label)
    (x : Perturbation) (i : Cell) :
    (((incidence label).map (Int.castRingHom ℝ)).mulVec
      (fun j => x (rectangleIndex.symm j))) i =
        ∑ g : Fin 64, ∑ h : Fin 4,
          (if label (cellIndex (g,h)) = label i then (1 : ℝ) else 0) * cellChange x g h := by
  let weight : Row → Column → ℝ := fun g h =>
    if label (cellIndex (g,h)) = label i then 1 else 0
  have readout := readout_cellChange x weight
  change _ = ∑ g, ∑ h, weight g h * cellChange x g h
  rw [← readout]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  let term (j : Rectangle) : ℝ := ((incidence label i j : ℤ) : ℝ) * x (rectangleIndex.symm j)
  change (∑ j, term j) = _
  calc
    (∑ j, term j) = ∑ gh : Fin 63 × Fin 3, term (rectangleIndex gh) :=
      (Equiv.sum_comp rectangleIndex term).symm
    _ = ∑ g : Fin 63, ∑ h : Fin 3, term (rectangleIndex (g,h)) :=
      Fintype.sum_prod_type _
    _ = _ := by
      unfold term
      simp only [Equiv.symm_apply_apply, incidence_apply]
      exact (Fintype.sum_prod_type (fun r : Interior =>
        (weight r.1.succ r.2.succ - weight 0 r.2.succ - weight r.1.succ 0 + weight 0 0) * x r)).symm

private def rawRows : Fin 66 → Cell := ![16,17,18,32,33,34,68,69,70,100,101,102,136,137,138,152,153,154,192,193,194,196,197,198,200,201,202,204,205,206,208,209,210,212,213,214,216,217,218,220,221,222,224,225,226,228,229,230,232,233,234,236,237,238,240,241,242,244,245,246,248,249,250,252,253,254]
private def rawColumns : Fin 66 → Rectangle := ![9,10,11,21,22,23,48,49,50,72,73,74,99,100,101,111,112,113,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188]
private def blockRow (j : Fin 66) (offset : Fin 3) : Fin 66 :=
  ⟨3 * (j.val / 3) + offset.val, by have a := j.isLt; have b := offset.isLt; omega⟩

private def rawInverse : Matrix (Fin 66) (Fin 66) (ZMod 2) :=
  fun k j => (if k = blockRow j 2 then 1 else 0) +
    (if k = blockRow j 0 then (if j.val % 3 = 1 then 1 else 0) else 0) +
    (if k = blockRow j 1 then (if j.val % 3 = 2 then 1 else 0) else 0)

private def reduced : Matrix (Fin 66) (Fin 66) (ZMod 2) :=
  ((incidence rawSignature).submatrix rawRows rawColumns).map (Int.castRingHom (ZMod 2))

private def sparseProduct (i j : Fin 66) : ZMod 2 :=
  reduced i (blockRow j 2) +
    (if j.val % 3 = 1 then reduced i (blockRow j 0) else 0) +
    (if j.val % 3 = 2 then reduced i (blockRow j 1) else 0)

private theorem product_is_sparse (i j : Fin 66) :
    (reduced * rawInverse) i j = sparseProduct i j := by
  simp [Matrix.mul_apply, rawInverse, sparseProduct, mul_add, Finset.sum_add_distrib,
    mul_ite, Finset.sum_ite_eq']

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem sparse_identity (i j : Fin 66) : sparseProduct i j = (1 : Matrix (Fin 66) _ _) i j := by
  revert i
  fin_cases j <;> decide +kernel

theorem all_raw_joint_rank_lower :
    66 ≤ ((incidence rawSignature).map (Int.castRingHom ℝ)).rank := by
  apply rank_lower_of_modular_inverse (incidence rawSignature) rawRows rawColumns rawInverse
  ext i j
  exact (product_is_sparse i j).trans (sparse_identity i j)

private def activeColumns : Finset Rectangle := Finset.univ.image rawColumns

private def columnCells (j : Rectangle) : Cell × Cell × Cell :=
  let g := j.val / 3 + 1
  let h := j.val % 3 + 1
  (⟨4*g+h, by have b := j.isLt; omega⟩,
    ⟨h, by have b := j.isLt; omega⟩,
    ⟨4*g, by have b := j.isLt; omega⟩)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem constant_on_inactive (j : Rectangle) : j ∈ activeColumns ∨
    (rawSignature (columnCells j).1 = rawSignature (columnCells j).2.2 ∧
     rawSignature (columnCells j).2.1 = rawSignature 0) := by
  revert j
  decide +kernel

private theorem inactive_column_zero (i : Cell) (j : Rectangle) (h : j ∉ activeColumns) :
    incidence rawSignature i j = 0 := by
  obtain ⟨localConstant, baseConstant⟩ := (constant_on_inactive j).resolve_left h
  unfold columnCells at localConstant baseConstant
  unfold incidence
  dsimp only at localConstant baseConstant ⊢
  rw [localConstant, baseConstant]
  ring

private theorem activeColumns_card : activeColumns.card ≤ 66 := by
  calc
    activeColumns.card ≤ (Finset.univ : Finset (Fin 66)).card := Finset.card_image_le
    _ = 66 := by simp

theorem all_raw_joint_rank : ((incidence rawSignature).map (Int.castRingHom ℝ)).rank = 66 := by
  apply le_antisymm _ all_raw_joint_rank_lower
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset _ activeColumns ?_).trans activeColumns_card
  rw [Function.support_subset_iff']
  intro j hj
  funext i
  change ((incidence rawSignature i j : ℤ) : ℝ) = 0
  rw [inactive_column_zero _ _ hj, Int.cast_zero]

private def sparseMatrix {r p : ℕ} [NeZero p]
    (cols : Fin r → List (Fin r × ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p) :=
  fun i j => ((cols j).map fun a => if i = a.1 then a.2 else 0).sum

private theorem mul_sparseMatrix {r p : ℕ} [NeZero p]
    (A : Matrix (Fin r) (Fin r) (ZMod p)) (cols : Fin r → List (Fin r × ZMod p))
    (i j : Fin r) : (A * sparseMatrix cols) i j =
      ((cols j).map fun a => A i a.1 * a.2).sum := by
  rw [Matrix.mul_apply]
  simp only [sparseMatrix]
  generalize cols j = entries
  induction entries with
  | nil => simp
  | cons entry tail ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
      simp [mul_ite]

private def cyclicSignature (w : Cell) : ℕ :=
  (observed 0 w).val + 10*((observed 3 w).val + 10*(observed 4 w).val)

private def sector : Phase → Fin 3 := phaseOrbit

private def fourthPower (z : ℚ × ℚ) : ℚ × ℚ :=
  (z.1^4 - 6*z.1^2*z.2^2 + z.2^4, 4*z.1*z.2*(z.1^2-z.2^2))

theorem sector_exact (p q : Phase) : sector p = sector q ↔
    fourthPower (phaseCoordinates p) = fourthPower (phaseCoordinates q) := by
  revert p q
  decide +kernel


private def maskedSignature (w : Cell) : ℕ :=
  (sector (observed 0 w)).val + 3*((sector (observed 1 w)).val + 3*
    ((sector (observed 2 w)).val + 3*((sector (observed 3 w)).val + 3*
      ((sector (observed 4 w)).val + 3*(sector (observed 5 w)).val))))

/-- The masked signature compares the fourth powers on all six ports. -/
theorem masked_signature_eq_iff (u v : Cell) : maskedSignature u = maskedSignature v ↔
    ∀ p : Port, fourthPower (phaseCoordinates (observed p u)) =
      fourthPower (phaseCoordinates (observed p v)) := by
  change encodeDigits (fun p : Port => sector (observed p u)) =
    encodeDigits (fun p : Port => sector (observed p v)) ↔ _
  rw [digits_eq_iff (by decide)]
  exact forall_congr' fun p => sector_exact (observed p u) (observed p v)

private def maskedRows : Fin 65 → Cell := ![4,8,16,17,18,28,32,33,34,44,60,68,69,70,76,80,88,100,101,102,108,124,136,137,138,140,152,153,154,156,160,164,188,192,193,194,195,197,201,204,207,208,212,214,215,216,221,223,224,228,232,233,235,238,241,242,243,244,246,247,248,249,252,253,254]
private def maskedColumns : Fin 65 → Rectangle := ![9,10,11,21,22,23,48,49,50,72,73,74,99,100,101,111,112,113,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,175,176,177,178,179,180,181,182,183,184,185,186,187,188]
private def maskedInverse : Fin 65 → List (Fin 65 × ZMod 2) := ![[(22,1),(23,1)],[(25,1),(26,1)],[(2,1)],[(0,1),(2,1)],[(1,1),(2,1)],[(42,1),(43,1)],[(5,1)],[(3,1),(5,1)],[(4,1),(5,1)],[(30,1),(31,1)],[(27,1),(28,1),(40,1),(52,1)],[(8,1)],[(6,1),(8,1)],[(7,1),(8,1)],[(45,1),(46,1)],[(31,1),(32,1)],[(37,1),(38,1)],[(11,1)],[(9,1),(11,1)],[(10,1),(11,1)],[(22,1)],[(52,1)],[(14,1)],[(12,1),(14,1)],[(13,1),(14,1)],[(36,1),(37,1)],[(17,1)],[(15,1),(17,1)],[(16,1),(17,1)],[(25,1)],[(42,1),(44,1)],[(45,1),(47,1)],[(27,1),(28,1),(52,1)],[(60,1),(61,1)],[(18,1),(60,1),(61,1)],[(19,1),(60,1),(61,1)],[(20,1),(60,1),(61,1)],[(21,1),(22,1)],[(24,1),(25,1)],[(28,1),(52,1)],[(28,1),(29,1),(52,1)],[(31,1)],[(33,1),(60,1),(61,1)],[(33,1),(34,1),(60,1),(61,1)],[(33,1),(35,1),(60,1),(61,1)],[(37,1)],[(27,1),(28,1),(39,1),(52,1)],[(27,1),(28,1),(41,1),(52,1)],[(42,1)],[(45,1)],[(49,1),(60,1),(61,1)],[(48,1),(49,1),(60,1),(61,1)],[(49,1),(50,1),(60,1),(61,1)],[(51,1),(52,1)],[(53,1),(60,1),(61,1)],[(54,1),(60,1),(61,1)],[(55,1),(60,1),(61,1)],[(56,1),(60,1),(61,1)],[(56,1),(57,1),(60,1),(61,1)],[(56,1),(58,1),(60,1),(61,1)],[(61,1)],[(59,1),(61,1)],[(64,1)],[(62,1),(64,1)],[(63,1),(64,1)]]

private def maskedReduced : Matrix (Fin 65) (Fin 65) (ZMod 2) :=
  ((incidence maskedSignature).submatrix maskedRows maskedColumns).map (Int.castRingHom (ZMod 2))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem maskedInverse_identity (i j : Fin 65) :
    ((maskedInverse j).map fun a => maskedReduced i a.1 * a.2).sum =
      (1 : Matrix (Fin 65) _ _) i j := by
  revert i
  fin_cases j <;> decide +kernel

theorem masked_joint_rank_lower :
    65 ≤ ((incidence maskedSignature).map (Int.castRingHom ℝ)).rank := by
  apply rank_lower_of_modular_inverse (incidence maskedSignature) maskedRows maskedColumns
    (sparseMatrix maskedInverse)
  ext i j
  exact (mul_sparseMatrix maskedReduced maskedInverse i j).trans (maskedInverse_identity i j)

private def cyclicRows : Fin 66 → Cell := ![16,17,18,32,33,34,35,40,44,48,60,64,68,69,70,71,76,100,101,102,116,124,136,137,138,148,152,153,154,155,156,184,188,192,194,196,197,201,202,203,204,208,210,211,212,213,217,218,221,224,226,228,229,231,233,234,238,240,241,245,246,248,250,252,253,254]
private def cyclicColumns : Fin 66 → Rectangle := ![9,10,11,21,22,23,48,49,50,72,73,74,99,100,101,111,112,113,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188]
private def cyclicInverse : Fin 66 → List (Fin 66 × ZMod 2) := ![[(2,1)],[(0,1),(2,1)],[(1,1),(2,1)],[(3,1),(22,1),(23,1)],[(22,1),(23,1)],[(3,1),(4,1),(22,1),(23,1)],[(3,1),(5,1),(22,1),(23,1)],[(34,1),(35,1)],[(30,1),(32,1),(60,1),(62,1)],[(27,1),(29,1)],[(51,1),(53,1)],[(50,1)],[(7,1),(38,1)],[(6,1),(7,1),(38,1)],[(38,1)],[(7,1),(8,1),(38,1)],[(46,1),(47,1),(55,1),(56,1)],[(11,1)],[(9,1),(11,1)],[(10,1),(11,1)],[(40,1),(41,1)],[(28,1),(29,1)],[(14,1)],[(12,1),(14,1)],[(13,1),(14,1)],[(18,1),(20,1)],[(42,1),(44,1)],[(15,1),(42,1),(44,1)],[(16,1),(42,1),(44,1)],[(17,1),(42,1),(44,1)],[(26,1),(59,1)],[(53,1)],[(41,1)],[(20,1)],[(19,1),(20,1)],[(23,1)],[(21,1),(23,1)],[(24,1),(26,1),(59,1)],[(25,1),(26,1),(59,1)],[(59,1)],[(29,1)],[(32,1),(60,1),(62,1)],[(31,1),(32,1),(60,1),(62,1)],[(60,1),(62,1)],[(35,1)],[(33,1),(35,1)],[(36,1),(38,1)],[(37,1),(38,1)],[(39,1),(41,1)],[(44,1)],[(43,1),(44,1)],[(47,1),(55,1),(56,1)],[(45,1),(47,1),(55,1),(56,1)],[(55,1),(56,1)],[(48,1),(50,1)],[(49,1),(50,1)],[(52,1),(53,1)],[(56,1)],[(54,1),(56,1)],[(57,1),(59,1)],[(58,1),(59,1)],[(62,1)],[(61,1),(62,1)],[(65,1)],[(63,1),(65,1)],[(64,1),(65,1)]]

private def cyclicReduced : Matrix (Fin 66) (Fin 66) (ZMod 2) :=
  ((incidence cyclicSignature).submatrix cyclicRows cyclicColumns).map (Int.castRingHom (ZMod 2))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem cyclicInverse_identity (i j : Fin 66) :
    ((cyclicInverse j).map fun a => cyclicReduced i a.1 * a.2).sum =
      (1 : Matrix (Fin 66) _ _) i j := by
  revert i
  fin_cases j <;> decide +kernel

theorem cyclic_joint_rank_lower :
    66 ≤ ((incidence cyclicSignature).map (Int.castRingHom ℝ)).rank := by
  apply rank_lower_of_modular_inverse (incidence cyclicSignature) cyclicRows cyclicColumns
    (sparseMatrix cyclicInverse)
  ext i j
  exact (mul_sparseMatrix cyclicReduced cyclicInverse i j).trans (cyclicInverse_identity i j)

private def separateIncidence (cyclic : Bool) : Matrix (Fin 60) Rectangle ℤ :=
  fun i j =>
    let port : Port := ⟨i.val / 10, by have b := i.isLt; omega⟩
    let phase := i.val % 10
    let g := j.val / 3 + 1
    let h := j.val % 3 + 1
    let read (cell : Cell) : ℤ := if (observed port cell).val = phase then 1 else 0
    if cyclic && !(port == 0 || port == 3 || port == 4) then 0 else
      read ⟨4*g+h, by have b := j.isLt; omega⟩ -
      read ⟨h, by have b := j.isLt; omega⟩ -
      read ⟨4*g, by have b := j.isLt; omega⟩ + read 0

private def pairSignature (p q : Port) (cell : Cell) : ℕ :=
  (observed p cell).val + 10 * (observed q cell).val

private def cyclic_separateRows : Fin 27 → Fin 60 := ![6,2,0,5,4,1,7,8,3,35,33,38,37,31,39,34,36,30,42,48,44,40,43,49,45,41,46]
private def cyclic_separateColumns : Fin 27 → Rectangle := ![9,10,11,21,22,23,48,49,50,72,73,74,99,100,101,111,112,113,141,142,143,144,145,146,177,178,180]
private def cyclic_separateInverse : Fin 27 → List (Fin 27 × ZMod 2) := ![[(1,1),(2,1),(3,1),(6,1),(7,1),(9,1),(10,1),(12,1),(14,1),(15,1),(16,1),(17,1),(19,1),(20,1),(21,1),(22,1),(23,1)],[(0,1),(2,1),(4,1),(5,1),(6,1),(7,1),(8,1),(11,1),(14,1),(15,1),(16,1),(18,1),(20,1),(21,1),(25,1)],[(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(17,1),(18,1),(19,1),(20,1),(21,1),(23,1)],[(1,1),(5,1),(7,1),(9,1),(10,1),(11,1),(12,1),(17,1),(19,1)],[(1,1),(2,1),(3,1),(7,1),(9,1),(13,1),(19,1),(23,1)],[(2,1),(3,1),(4,1),(5,1),(6,1),(10,1),(13,1),(14,1),(15,1),(16,1),(18,1),(22,1)],[(3,1),(5,1),(8,1),(9,1),(12,1),(13,1),(17,1),(19,1),(20,1),(21,1)],[(1,1),(2,1),(4,1),(6,1),(7,1),(8,1),(10,1),(13,1),(14,1),(15,1),(16,1),(18,1),(19,1),(20,1),(22,1)],[(2,1),(3,1),(4,1),(5,1),(6,1),(8,1),(11,1),(12,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1)],[(2,1),(3,1),(4,1),(5,1),(6,1),(13,1),(14,1),(15,1),(16,1),(18,1),(22,1),(26,1)],[(2,1),(3,1),(6,1),(9,1),(11,1),(13,1),(15,1),(19,1),(26,1)],[(1,1),(2,1),(5,1),(6,1),(7,1),(11,1),(12,1),(15,1),(17,1),(20,1),(21,1),(22,1),(26,1)],[(2,1),(3,1),(6,1),(7,1),(8,1),(9,1),(11,1),(13,1),(15,1),(18,1),(20,1),(22,1),(23,1),(26,1)],[(1,1),(2,1),(3,1),(6,1),(7,1),(8,1),(9,1),(11,1),(13,1),(15,1),(20,1),(22,1),(26,1)],[(3,1),(4,1),(12,1),(13,1),(14,1),(16,1),(18,1),(19,1),(22,1),(23,1),(26,1)],[(18,1),(26,1)],[(4,1),(5,1),(8,1),(10,1),(11,1),(12,1),(13,1),(14,1),(16,1),(17,1),(18,1),(20,1),(22,1),(26,1)],[(1,1),(2,1),(5,1),(6,1),(7,1),(8,1),(10,1),(13,1),(14,1),(15,1),(19,1),(22,1),(23,1),(26,1)],[(1,1),(2,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(13,1),(15,1),(20,1),(24,1)],[(1,1),(2,1),(4,1),(6,1),(7,1),(9,1),(10,1),(13,1),(14,1),(15,1),(16,1),(18,1),(21,1)],[(1,1),(2,1),(4,1),(6,1),(7,1),(9,1),(10,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(19,1),(21,1)],[(0,1),(4,1),(6,1),(8,1),(9,1),(10,1),(13,1),(14,1),(15,1),(16,1),(18,1),(19,1),(20,1),(21,1),(22,1)],[(2,1),(3,1),(4,1),(5,1),(6,1),(8,1),(9,1),(11,1),(12,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(22,1),(23,1)],[(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(9,1),(11,1),(12,1),(14,1),(15,1),(16,1),(17,1),(21,1)],[(2,1),(3,1),(4,1),(5,1),(6,1),(8,1),(11,1),(12,1),(15,1),(16,1),(17,1),(19,1),(21,1),(22,1),(23,1)],[(1,1),(3,1),(5,1),(7,1),(8,1),(10,1),(11,1),(18,1),(19,1),(20,1)],[(3,1),(5,1),(15,1),(22,1)]]

private def cyclic_separateReduced : Matrix (Fin 27) (Fin 27) (ZMod 2) :=
  ((separateIncidence true).submatrix cyclic_separateRows cyclic_separateColumns).map (Int.castRingHom (ZMod 2))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem cyclic_separateInverseIdentity (i j : Fin 27) :
    ((cyclic_separateInverse j).map fun a => cyclic_separateReduced i a.1 * a.2).sum =
      (1 : Matrix (Fin 27) _ _) i j := by
  revert i
  fin_cases j <;> decide +kernel

theorem cyclic_separate_rank_lower :
    27 ≤ ((separateIncidence true).map (Int.castRingHom ℝ)).rank := by
  apply rank_lower_of_modular_inverse (separateIncidence true) cyclic_separateRows cyclic_separateColumns
    (sparseMatrix cyclic_separateInverse)
  ext i j
  exact (mul_sparseMatrix cyclic_separateReduced cyclic_separateInverse i j).trans
    (cyclic_separateInverseIdentity i j)

private def best_raw_pairRows : Fin 53 → Cell := ![4,16,17,18,19,24,28,32,33,34,35,36,44,60,64,68,69,71,76,80,100,101,102,103,104,108,116,120,137,138,139,148,154,155,156,192,197,199,204,215,217,224,226,227,229,235,239,241,245,246,248,252,253]
private def best_raw_pairColumns : Fin 53 → Rectangle := ![9,10,11,21,22,23,48,49,50,72,73,74,99,100,101,111,112,113,141,142,143,144,146,147,148,149,150,152,153,154,158,159,162,165,166,167,168,169,171,173,174,175,176,177,178,179,180,181,182,183,184,186,187]
private def best_raw_pairInverse : Fin 53 → List (Fin 53 × ZMod 2) := ![[(23,1),(44,1),(49,1),(50,1)],[(0,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(49,1),(50,1)],[(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(49,1),(50,1)],[(0,1),(1,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(49,1),(50,1)],[(0,1),(2,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(49,1),(50,1)],[(25,1),(48,1),(49,1),(50,1)],[(0,1),(2,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(32,1),(38,1),(49,1),(50,1)],[(3,1),(26,1),(27,1),(49,1),(50,1)],[(26,1),(27,1),(49,1),(50,1)],[(3,1),(4,1),(26,1),(27,1),(49,1),(50,1)],[(3,1),(5,1),(26,1),(27,1),(49,1),(50,1)],[(13,1),(24,1),(49,1),(50,1)],[(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(49,1),(50,1)],[(25,1),(40,1),(48,1),(49,1),(50,1)],[(0,1),(2,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(32,1),(49,1),(50,1)],[(8,1),(19,1),(20,1),(26,1),(27,1),(49,1),(50,1)],[(6,1),(8,1),(19,1),(20,1),(26,1),(27,1),(49,1),(50,1)],[(19,1),(20,1),(26,1),(27,1),(49,1),(50,1)],[(27,1),(37,1),(49,1),(50,1)],[(23,1),(44,1),(45,1),(49,1),(50,1)],[(10,1),(25,1),(49,1),(50,1)],[(9,1),(10,1),(25,1),(49,1),(50,1)],[(25,1),(49,1),(50,1)],[(10,1),(11,1),(25,1),(49,1),(50,1)],[(25,1),(41,1),(48,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(26,1),(27,1),(49,1),(50,1)],[(23,1),(49,1),(50,1)],[(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(29,1),(49,1),(50,1)],[(12,1),(13,1),(24,1),(49,1),(50,1)],[(24,1),(49,1),(50,1)],[(13,1),(14,1),(24,1),(49,1),(50,1)],[(18,1),(19,1),(26,1),(27,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(16,1),(26,1),(27,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(17,1),(26,1),(27,1),(49,1),(50,1)],[(49,1),(50,1)],[(19,1),(26,1),(27,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(21,1),(26,1),(27,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(22,1),(26,1),(27,1),(49,1),(50,1)],[(27,1),(49,1),(50,1)],[(0,1),(1,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(30,1),(49,1),(50,1)],[(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(31,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(26,1),(27,1),(33,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(26,1),(27,1),(33,1),(34,1),(49,1),(50,1)],[(3,1),(5,1),(15,1),(26,1),(27,1),(33,1),(35,1),(49,1),(50,1)],[(27,1),(36,1),(49,1),(50,1)],[(0,1),(2,1),(7,1),(8,1),(19,1),(20,1),(26,1),(27,1),(28,1),(32,1),(39,1),(49,1),(50,1)],[(25,1),(42,1),(48,1),(49,1),(50,1)],[(23,1),(43,1),(44,1),(49,1),(50,1)],[(25,1),(46,1),(49,1),(50,1)],[(25,1),(47,1),(49,1),(50,1)],[(50,1)],[(52,1)],[(51,1),(52,1)]]

private def best_raw_pairReduced : Matrix (Fin 53) (Fin 53) (ZMod 2) :=
  ((incidence (pairSignature 0 3)).submatrix best_raw_pairRows best_raw_pairColumns).map (Int.castRingHom (ZMod 2))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
private theorem best_raw_pairInverseIdentity (i j : Fin 53) :
    ((best_raw_pairInverse j).map fun a => best_raw_pairReduced i a.1 * a.2).sum =
      (1 : Matrix (Fin 53) _ _) i j := by
  revert i
  fin_cases j <;> decide +kernel

theorem best_raw_pair_rank_lower :
    53 ≤ ((incidence (pairSignature 0 3)).map (Int.castRingHom ℝ)).rank := by
  apply rank_lower_of_modular_inverse (incidence (pairSignature 0 3)) best_raw_pairRows best_raw_pairColumns
    (sparseMatrix best_raw_pairInverse)
  ext i j
  exact (mul_sparseMatrix best_raw_pairReduced best_raw_pairInverse i j).trans
    (best_raw_pairInverseIdentity i j)

private def outputPort (i : Fin 60) : Port :=
  ⟨i.val / 10, by have b := i.isLt; omega⟩

private def outputPhase (i : Fin 60) : Fin 10 :=
  ⟨i.val % 10, Nat.mod_lt _ (by decide)⟩

private def cyclicPort : Fin 3 → Port := ![0,3,4]

private def cyclicIndex (p : Port) : Option (Fin 3) :=
  if p = 0 then some 0 else if p = 3 then some 1 else if p = 4 then some 2 else none

private theorem cyclic_port (p : Port) : ∀ i, cyclicIndex p = some i → cyclicPort i = p := by
  revert p
  decide +kernel

private theorem cyclic_active (p : Port) :
    (p == 0 || p == 3 || p == 4) = (cyclicIndex p).isSome := by
  revert p
  decide +kernel

private def coefficient (p : Port) (phase : Fin 10) (j : Rectangle) : ℝ :=
  let read (cell : Cell) : ℝ := if observed p cell = phase then 1 else 0
  read (columnCells j).1 - read (columnCells j).2.1 -
    read (columnCells j).2.2 + read 0

private theorem coefficient_sum (p : Port) (j : Rectangle) :
    ∑ phase : Fin 10, coefficient p phase j = 0 := by
  simp [coefficient, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]

private theorem coefficient_zero (p : Port) (j : Rectangle) :
    coefficient p 0 j = - ∑ k : Fin 9, coefficient p k.succ j := by
  have h := coefficient_sum p j
  rw [Fin.sum_univ_succ] at h
  linarith

set_option maxHeartbeats 600000 in
theorem cyclic_separate_rank_upper :
    ((separateIncidence true).map (Int.castRingHom ℝ)).rank ≤ 27 := by
  let M := (separateIncidence true).map (Int.castRingHom ℝ)
  let B : Matrix (Fin 3 × Fin 9) Rectangle ℝ := fun ⟨r,k⟩ j =>
    coefficient (cyclicPort r) k.succ j
  let A : Matrix (Fin 60) (Fin 3 × Fin 9) ℝ := fun i ⟨r,k⟩ =>
    if cyclicIndex (outputPort i) = some r then
      if outputPhase i = 0 then -1 else if k.succ = outputPhase i then 1 else 0
    else 0
  have form (i : Fin 60) (j : Rectangle) :
      M i j = if (cyclicIndex (outputPort i)).isSome then
        coefficient (outputPort i) (outputPhase i) j else 0 := by
    change ((separateIncidence true i j : ℤ) : ℝ) = _
    unfold separateIncidence
    dsimp only
    change (↑(if true && !(outputPort i == 0 || outputPort i == 3 || outputPort i == 4)
      then (0 : ℤ) else _) : ℝ) = _
    rw [cyclic_active]
    cases hi : cyclicIndex (outputPort i) <;>
      simp [hi, coefficient, columnCells, outputPhase, outputPort, Fin.ext_iff]
  have factor : M = A * B := by
    ext i j
    rw [form, Matrix.mul_apply, Fintype.sum_prod_type]
    cases h : cyclicIndex (outputPort i) with
    | none => simp [A, h]
    | some r =>
        have pr := cyclic_port _ _ h
        simp only [A, B, h, Option.isSome_some, ite_true, Option.some.injEq]
        let row (x : Fin 3) : ℝ := ∑ k : Fin 9,
          (if outputPhase i = 0 then -1 else if k.succ = outputPhase i then 1 else 0) *
          coefficient (cyclicPort x) k.succ j
        have reduce : (∑ x : Fin 3, ∑ k : Fin 9,
            (if r = x then if outputPhase i = 0 then -1 else if k.succ = outputPhase i then 1 else 0 else 0) *
            coefficient (cyclicPort x) k.succ j) = row r := by
          calc
            _ = ∑ x : Fin 3, if x = r then row x else 0 := by
              apply Finset.sum_congr rfl
              intro x _
              by_cases hxr : x = r
              · subst x; simp [row]
              · simp [hxr, Ne.symm hxr]
            _ = _ := by simp
        rw [reduce]
        dsimp only [row]
        rw [pr]
        cases hd : outputPhase i using Fin.cases with
        | zero =>
            simp only [ite_true, neg_one_mul, Finset.sum_neg_distrib]
            exact coefficient_zero _ _
        | succ k =>
            simp [Fin.succ_ne_zero, Fin.succ_inj, Finset.sum_ite_eq', Finset.mem_univ]
  change M.rank ≤ 27
  rw [factor]
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using Matrix.rank_le_card_width A)

private def indicator {Label : Type} [DecidableEq Label] (a b : Label) : ℝ :=
  if b = a then 1 else 0

set_option maxHeartbeats 600000 in
private theorem rank_le_nonroot_labels {Label : Type} [Fintype Label] [DecidableEq Label]
    (label : Cell → Label) (component : Label → Label)
    (within_row : ∀ j, component (label (columnCells j).1) = component (label (columnCells j).2.2))
    (base : ∀ j, component (label (columnCells j).2.1) = component (label 0)) :
    ((incidence label).map (Int.castRingHom ℝ)).rank ≤
      (Finset.univ.filter fun k : Label => component k ≠ k).card := by
  let C : Matrix Cell Label ℝ := fun i k =>
    indicator (label i) k - indicator (label i) (component k)
  let B : Matrix Label Rectangle ℝ := fun k j =>
    indicator (label (columnCells j).1) k - indicator (label (columnCells j).2.1) k -
      indicator (label (columnCells j).2.2) k + indicator (label 0) k
  have factor : (incidence label).map (Int.castRingHom ℝ) = C * B := by
    ext i j
    have sum_one (a : Label) : (∑ k, C i k * indicator a k) = C i a := by
      simp [indicator, mul_ite, Finset.sum_ite_eq']
    rw [Matrix.mul_apply]
    simp only [B, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_one, sum_one, sum_one, sum_one]
    dsimp only [C]
    rw [within_row j, base j]
    change ((incidence label i j : ℤ) : ℝ) = _
    unfold incidence columnCells indicator
    push_cast
    ring
  rw [factor]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [← Matrix.rank_transpose]
  apply Matrix.rank_le_card_of_support_subset
  rw [Function.support_subset_iff']
  intro k hk
  have fixed : component k = k := by simpa using hk
  funext i
  change indicator (label i) k - indicator (label i) (component k) = 0
  rw [fixed, sub_self]

private def pairLabel (p q : Port) (w : Cell) : Fin 100 :=
  ⟨(observed p w).val + 10*(observed q w).val, by
    have hp := (observed p w).isLt
    have hq := (observed q w).isLt
    omega⟩

private def componentCertificates : Fin 36 → List (Fin 100 × Fin 100) := ![
  [],
  [(1,0),(3,0),(4,0),(5,0),(8,0),(9,0),(10,0),(13,0),(14,0),(15,11),(17,0),(19,0),(24,22),(27,0),(30,0),(31,0),(33,0),(34,0),(36,0),(37,11),(38,0),(40,0),(41,0),(42,22),(43,0),(44,22),(46,11),(47,0),(48,11),(50,0),(51,11),(55,11),(57,11),(58,0),(63,0),(64,11),(67,0),(71,0),(72,0),(73,11),(74,0),(75,11),(76,0),(77,0),(80,0),(83,0),(84,11),(85,0),(90,0),(91,0),(99,0)],
  [(1,0),(2,0),(3,0),(6,0),(7,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(17,0),(20,0),(21,0),(24,0),(30,0),(31,0),(33,0),(34,0),(35,0),(36,0),(38,0),(41,0),(42,0),(43,0),(45,0),(47,0),(48,0),(49,0),(51,0),(53,0),(54,0),(55,0),(57,0),(59,0),(60,0),(63,0),(67,0),(70,0),(71,0),(74,0),(75,0),(76,0),(77,0),(79,0),(83,0),(84,0),(88,0),(94,0),(95,0),(97,0)],
  [(1,0),(3,0),(4,0),(5,0),(7,0),(10,0),(11,0),(13,0),(14,0),(16,0),(17,0),(19,0),(21,0),(22,0),(24,0),(30,0),(32,0),(33,0),(34,0),(35,0),(38,0),(40,0),(41,0),(42,0),(43,0),(45,0),(46,0),(47,0),(48,0),(50,0),(51,0),(53,0),(54,0),(57,0),(58,0),(59,0),(63,0),(65,0),(68,0),(70,0),(71,0),(73,0),(74,0),(75,0),(76,67),(77,67),(81,0),(86,0),(89,0),(91,0),(93,0),(95,0),(97,0)],
  [(1,0),(3,0),(4,0),(5,0),(7,0),(10,0),(11,0),(12,0),(14,0),(15,0),(17,0),(18,0),(19,0),(22,0),(23,0),(24,0),(30,0),(31,0),(33,0),(34,0),(35,0),(36,0),(37,0),(39,0),(40,0),(41,0),(42,0),(43,0),(45,0),(47,0),(50,0),(53,0),(54,0),(56,0),(57,0),(59,0),(61,0),(64,0),(68,0),(70,0),(71,0),(74,0),(75,0),(76,67),(77,67),(79,0),(83,0),(84,0),(85,0),(86,0),(91,0),(95,0),(98,0)],
  [(1,0),(2,0),(3,0),(4,0),(7,0),(10,0),(11,0),(14,0),(15,0),(17,0),(18,0),(19,0),(20,0),(23,0),(27,0),(30,0),(32,0),(33,0),(34,0),(35,0),(36,0),(38,0),(40,0),(41,0),(43,0),(44,0),(48,0),(51,0),(53,0),(55,0),(56,0),(57,0),(63,0),(65,0),(66,0),(70,0),(71,0),(72,0),(75,0),(77,0),(81,0),(83,0),(84,0),(89,0),(91,0),(98,0)],
  [],
  [],
  [(1,0),(3,0),(4,0),(5,0),(7,0),(10,0),(11,0),(12,0),(14,0),(15,0),(17,0),(18,0),(19,0),(22,0),(23,0),(24,0),(30,0),(31,0),(33,0),(34,0),(35,0),(36,0),(37,0),(39,0),(40,0),(41,0),(42,0),(43,0),(45,0),(47,0),(50,0),(53,0),(54,0),(56,0),(57,0),(59,0),(61,0),(64,0),(68,0),(70,0),(71,0),(74,0),(75,0),(76,67),(77,67),(79,0),(83,0),(84,0),(85,0),(86,0),(91,0),(95,0),(98,0)],
  [(1,0),(2,0),(3,0),(4,0),(7,0),(10,0),(11,0),(14,0),(15,0),(17,0),(18,0),(19,0),(20,0),(23,0),(27,0),(30,0),(32,0),(33,0),(34,0),(35,0),(36,0),(38,0),(40,0),(41,0),(43,0),(44,0),(48,0),(51,0),(53,0),(55,0),(56,0),(57,0),(63,0),(65,0),(66,0),(70,0),(71,0),(72,0),(75,0),(77,0),(81,0),(83,0),(84,0),(89,0),(91,0),(98,0)],
  [(1,0),(2,0),(3,0),(6,0),(7,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(17,0),(20,0),(21,0),(24,0),(30,0),(31,0),(33,0),(34,0),(35,0),(36,0),(38,0),(41,0),(42,0),(43,0),(45,0),(47,0),(48,0),(49,0),(51,0),(53,0),(54,0),(55,0),(57,0),(59,0),(60,0),(63,0),(67,0),(70,0),(71,0),(74,0),(75,0),(76,0),(77,0),(79,0),(83,0),(84,0),(88,0),(94,0),(95,0),(97,0)],
  [(1,0),(3,0),(4,0),(5,0),(7,0),(10,0),(11,0),(13,0),(14,0),(16,0),(17,0),(19,0),(21,0),(22,0),(24,0),(30,0),(32,0),(33,0),(34,0),(35,0),(38,0),(40,0),(41,0),(42,0),(43,0),(45,0),(46,0),(47,0),(48,0),(50,0),(51,0),(53,0),(54,0),(57,0),(58,0),(59,0),(63,0),(65,0),(68,0),(70,0),(71,0),(73,0),(74,0),(75,0),(76,67),(77,67),(81,0),(86,0),(89,0),(91,0),(93,0),(95,0),(97,0)],
  [],
  [],
  [],
  [(1,0),(3,0),(4,0),(5,0),(8,0),(9,0),(10,0),(13,0),(14,0),(15,11),(17,0),(19,0),(24,22),(27,0),(30,0),(31,0),(33,0),(34,0),(36,0),(37,11),(38,0),(40,0),(41,0),(42,22),(43,0),(44,22),(46,11),(47,0),(48,11),(50,0),(51,11),(55,11),(57,11),(58,0),(63,0),(64,11),(67,0),(71,0),(72,0),(73,11),(74,0),(75,11),(76,0),(77,0),(80,0),(83,0),(84,11),(85,0),(90,0),(91,0),(99,0)],
  [(1,0),(2,0),(3,0),(4,0),(7,0),(10,0),(11,0),(14,0),(15,0),(17,0),(18,0),(19,0),(20,0),(23,0),(27,0),(30,0),(32,0),(33,0),(34,0),(35,0),(36,0),(38,0),(40,0),(41,0),(43,0),(44,0),(48,0),(51,0),(53,0),(55,0),(56,0),(57,0),(63,0),(65,0),(66,0),(70,0),(71,0),(72,0),(75,0),(77,0),(81,0),(83,0),(84,0),(89,0),(91,0),(98,0)],
  [(1,0),(3,0),(4,0),(5,0),(7,0),(10,0),(11,0),(12,0),(14,0),(15,0),(17,0),(18,0),(19,0),(22,0),(23,0),(24,0),(30,0),(31,0),(33,0),(34,0),(35,0),(36,0),(37,0),(39,0),(40,0),(41,0),(42,0),(43,0),(45,0),(47,0),(50,0),(53,0),(54,0),(56,0),(57,0),(59,0),(61,0),(64,0),(68,0),(70,0),(71,0),(74,0),(75,0),(76,67),(77,67),(79,0),(83,0),(84,0),(85,0),(86,0),(91,0),(95,0),(98,0)],
  [],
  [],
  [],
  [],
  [(1,0),(3,0),(4,0),(5,0),(7,0),(10,0),(11,0),(13,0),(14,0),(16,0),(17,0),(19,0),(21,0),(22,0),(24,0),(30,0),(32,0),(33,0),(34,0),(35,0),(38,0),(40,0),(41,0),(42,0),(43,0),(45,0),(46,0),(47,0),(48,0),(50,0),(51,0),(53,0),(54,0),(57,0),(58,0),(59,0),(63,0),(65,0),(68,0),(70,0),(71,0),(73,0),(74,0),(75,0),(76,67),(77,67),(81,0),(86,0),(89,0),(91,0),(93,0),(95,0),(97,0)],
  [(1,0),(2,0),(3,0),(6,0),(7,0),(10,0),(11,0),(12,0),(13,0),(14,0),(15,0),(17,0),(20,0),(21,0),(24,0),(30,0),(31,0),(33,0),(34,0),(35,0),(36,0),(38,0),(41,0),(42,0),(43,0),(45,0),(47,0),(48,0),(49,0),(51,0),(53,0),(54,0),(55,0),(57,0),(59,0),(60,0),(63,0),(67,0),(70,0),(71,0),(74,0),(75,0),(76,0),(77,0),(79,0),(83,0),(84,0),(88,0),(94,0),(95,0),(97,0)],
  [],
  [],
  [],
  [],
  [],
  [(1,0),(3,0),(4,0),(5,0),(8,0),(9,0),(10,0),(13,0),(14,0),(15,11),(17,0),(19,0),(24,22),(27,0),(30,0),(31,0),(33,0),(34,0),(36,0),(37,11),(38,0),(40,0),(41,0),(42,22),(43,0),(44,22),(46,11),(47,0),(48,11),(50,0),(51,11),(55,11),(57,11),(58,0),(63,0),(64,11),(67,0),(71,0),(72,0),(73,11),(74,0),(75,11),(76,0),(77,0),(80,0),(83,0),(84,11),(85,0),(90,0),(91,0),(99,0)],
  [],
  [],
  [],
  [],
  [],
  []]

private def pairComponent (p q : Port) (label : Fin 100) : Fin 100 :=
  let i : Fin 36 := ⟨6 * p.val + q.val, by have hp := p.isLt; have hq := q.isLt; omega⟩
  ((componentCertificates i).lookup label).getD label

set_option maxRecDepth 21000 in
set_option maxHeartbeats 24000000 in
private theorem pair_component_certificate (p q : Port) :
    p < q →
      (∀ j, pairComponent p q (pairLabel p q (columnCells j).1) =
        pairComponent p q (pairLabel p q (columnCells j).2.2)) ∧
      (∀ j, pairComponent p q (pairLabel p q (columnCells j).2.1) =
        pairComponent p q (pairLabel p q 0)) ∧
      (Finset.univ.filter fun k => pairComponent p q k ≠ k).card ≤ 53 := by
  fin_cases p <;> fin_cases q <;> decide +kernel

theorem any_two_raw_joint_rank_upper (p q : Port) (h : p < q) :
    ((incidence (pairLabel p q)).map (Int.castRingHom ℝ)).rank ≤ 53 := by
  obtain ⟨within, base, size⟩ := pair_component_certificate p q h
  exact (rank_le_nonroot_labels _ _ within base).trans size

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem masked_constant_on_inactive (j : Rectangle) : j ∈ activeColumns ∨
    (maskedSignature (columnCells j).1 = maskedSignature (columnCells j).2.2 ∧
     maskedSignature (columnCells j).2.1 = maskedSignature 0) := by
  revert j
  decide +kernel

private theorem masked_inactive_column_zero (i : Cell) (j : Rectangle) (h : j ∉ activeColumns) :
    incidence maskedSignature i j = 0 := by
  obtain ⟨localConstant, baseConstant⟩ := (masked_constant_on_inactive j).resolve_left h
  unfold columnCells at localConstant baseConstant
  unfold incidence
  dsimp only at localConstant baseConstant ⊢
  rw [localConstant, baseConstant]
  ring

private theorem pivot_mem : (150 : Rectangle) ∈ activeColumns := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem masked_dependence (i : Cell) :
    incidence maskedSignature i 150 =
      incidence maskedSignature i 151 - incidence maskedSignature i 163 +
      incidence maskedSignature i 174 := by
  revert i
  decide +kernel

theorem masked_joint_rank_upper :
    ((incidence maskedSignature).map (Int.castRingHom ℝ)).rank ≤ 65 := by
  let A := (incidence maskedSignature).map (Int.castRingHom ℝ)
  let keep : Matrix Cell Rectangle ℝ := fun i j => if j = 150 then 0 else A i j
  let restore : Matrix Rectangle Rectangle ℝ := fun k j =>
    if j = 150 then (if k = 151 then 1 else 0) - (if k = 163 then 1 else 0) +
      (if k = 174 then 1 else 0)
    else (1 : Matrix Rectangle Rectangle ℝ) k j
  have recover : A = keep * restore := by
    ext i j
    by_cases pivot : j = 150
    · subst j
      rw [Matrix.mul_apply]
      simp only [restore, ite_true, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [keep, show (151 : Rectangle) ≠ 150 by decide,
        show (163 : Rectangle) ≠ 150 by decide, show (174 : Rectangle) ≠ 150 by decide, ite_false]
      change ((incidence maskedSignature i 150 : ℤ) : ℝ) =
        ((incidence maskedSignature i 151 : ℤ) : ℝ) -
          ((incidence maskedSignature i 163 : ℤ) : ℝ) +
          ((incidence maskedSignature i 174 : ℤ) : ℝ)
      exact_mod_cast masked_dependence i
    · rw [Matrix.mul_apply]
      simp [restore, pivot, keep, Matrix.one_apply, mul_ite]
  change A.rank ≤ 65
  rw [recover]
  refine (Matrix.rank_mul_le_left keep restore).trans ?_
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset _ (activeColumns.erase 150) ?_).trans ?_
  · rw [Function.support_subset_iff']
    intro j hj
    funext i
    change keep i j = 0
    by_cases pivot : j = 150
    · simp [keep, pivot]
    · have inactive : j ∉ activeColumns := fun h => hj (Finset.mem_erase.mpr ⟨pivot,h⟩)
      simp [keep, pivot, A, masked_inactive_column_zero i j inactive]
  · rw [Finset.card_erase_of_mem pivot_mem]
    have h := activeColumns_card
    omega

open Matrix

private theorem append_row_rank_lt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (v w : n → ℝ) (zero : ∀ i, dotProduct w (A.row i) = 0)
    (nz : dotProduct w v ≠ 0) :
    A.rank < (fromRows A (fun (_ : Unit) j => v j)).rank := by
  let B : Matrix (m ⊕ Unit) n ℝ := fromRows A (fun _ j => v j)
  let eval : (n → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ w
  have sub : Submodule.span ℝ (Set.range A.row) ≤ Submodule.span ℝ (Set.range B.row) :=
    Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩)
  have kills : Submodule.span ℝ (Set.range A.row) ≤ LinearMap.ker eval := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact zero i
  have mem : v ∈ Submodule.span ℝ (Set.range B.row) :=
    Submodule.subset_span ⟨Sum.inr (), rfl⟩
  have lt : Submodule.span ℝ (Set.range A.row) < Submodule.span ℝ (Set.range B.row) :=
    lt_of_le_of_ne sub fun h => nz (kills (h ▸ mem))
  change A.rank < B.rank
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  exact Submodule.finrank_lt_finrank_of_lt lt


private def phaseContrast (cell : Cell) : ℚ :=
  let x := phaseCoordinates (observed 0 cell)
  let y := phaseCoordinates (observed 3 cell)
  x.2 * y.1 - x.1 * y.2

/-- Imaginary relative-phase quadrature on each fixed-marginal rectangle direction. -/
def contrastCoefficient (j : Rectangle) : ℚ :=
  let c := columnCells j
  phaseContrast c.1 - phaseContrast c.2.1 - phaseContrast c.2.2 + phaseContrast 0

/-- The chart coordinates of the signed variation on rows 51, 55 and 59. -/
def witnessedDirection (j : Rectangle) : ℝ :=
  (if j = 150 then 1 else 0) - (if j = 151 then 1 else 0) +
    (if j = 163 then 1 else 0) - (if j = 174 then 1 else 0)

private theorem evaluate_direction (v : Rectangle → ℝ) :
    dotProduct witnessedDirection v = v 150 - v 151 + v 163 - v 174 := by
  simp only [dotProduct, witnessedDirection, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem no_masked_signal (i : Cell) :
    dotProduct witnessedDirection (((incidence maskedSignature).map (Int.castRingHom ℝ)).row i) = 0 := by
  rw [evaluate_direction]
  change (↑(incidence maskedSignature i 150) : ℝ) - ↑(incidence maskedSignature i 151) +
    ↑(incidence maskedSignature i 163) - ↑(incidence maskedSignature i 174) = 0
  rw [masked_dependence, Int.cast_add, Int.cast_sub]
  ring

private theorem contrast_signal :
    dotProduct witnessedDirection (fun j => (contrastCoefficient j : ℝ)) = (16/5 : ℝ) := by
  rw [evaluate_direction]
  have exactContrast : contrastCoefficient 150 - contrastCoefficient 151 +
      contrastCoefficient 163 - contrastCoefficient 174 = (16/5 : ℚ) := by decide +kernel
  simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using
    congrArg (fun q : ℚ => (q : ℝ)) exactContrast

/-- The signed variation vanishes in the independently masked readings but
has imaginary quadrature 16/5 with a shared reference at ports 0 and 3. -/
theorem masked_contrast_witness :
    (∀ i : Cell, dotProduct witnessedDirection
      (((incidence maskedSignature).map (Int.castRingHom ℝ)).row i) = 0) ∧
    dotProduct witnessedDirection (fun j => (contrastCoefficient j : ℝ)) = (16/5 : ℝ) :=
  ⟨no_masked_signal, contrast_signal⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
private theorem zero_on_inactive (j : Rectangle) : j ∈ activeColumns ∨ contrastCoefficient j = 0 := by
  revert j
  decide +kernel

/-- One common-reference phase contrast restores the dimension lost under independent masks. -/
theorem restored_joint_rank :
    (Matrix.fromRows ((incidence maskedSignature).map (Int.castRingHom ℝ))
      (fun (_ : Unit) j => (contrastCoefficient j : ℝ))).rank = 66 := by
  apply le_antisymm
  · rw [← Matrix.rank_transpose]
    refine (Matrix.rank_le_card_of_support_subset _ activeColumns ?_).trans activeColumns_card
    rw [Function.support_subset_iff']
    intro j hj
    funext i
    cases i with
    | inl i =>
      change (↑(incidence maskedSignature i j) : ℝ) = 0
      rw [masked_inactive_column_zero _ _ hj, Int.cast_zero]
    | inr i =>
      change (contrastCoefficient j : ℝ) = 0
      rw [(zero_on_inactive j).resolve_left hj, Rat.cast_zero]
  · have nz : dotProduct witnessedDirection (fun j => (contrastCoefficient j : ℝ)) ≠ 0 := by
      rw [masked_contrast_witness.2]
      norm_num
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt masked_joint_rank_lower
      (append_row_rank_lt _ _ _ no_masked_signal nz)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem cyclic_constant_on_inactive (j : Rectangle) : j ∈ activeColumns ∨
    (cyclicSignature (columnCells j).1 = cyclicSignature (columnCells j).2.2 ∧
     cyclicSignature (columnCells j).2.1 = cyclicSignature 0) := by
  revert j
  decide +kernel

private theorem cyclic_incidence_rank : ((incidence cyclicSignature).map (Int.castRingHom ℝ)).rank = 66 := by
  apply le_antisymm _ cyclic_joint_rank_lower
  rw [← Matrix.rank_transpose]
  refine (Matrix.rank_le_card_of_support_subset _ activeColumns ?_).trans activeColumns_card
  rw [Function.support_subset_iff']
  intro j hj
  funext i
  change ((incidence cyclicSignature i j : ℤ) : ℝ) = 0
  obtain ⟨localConstant, baseConstant⟩ := (cyclic_constant_on_inactive j).resolve_left hj
  unfold columnCells at localConstant baseConstant
  unfold incidence
  dsimp only at localConstant baseConstant ⊢
  rw [localConstant, baseConstant]
  norm_num

/-- The changes in physical cyclic joint probabilities span a space of dimension 66. -/
theorem cyclic_joint_rank :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (fun (x : Perturbation) (i : Cell) =>
      ∑ g : Fin 64, ∑ h : Fin 4,
        (if cyclicSignature (cellIndex (g, h)) = cyclicSignature i then (1 : ℝ) else 0) *
          cellChange x g h))) = 66 := by
  rw [← cyclic_incidence_rank, Matrix.rank]
  let A := (incidence cyclicSignature).map (Int.castRingHom ℝ)
  let probabilityChange (x : Perturbation) (i : Cell) : ℝ :=
    ∑ g : Fin 64, ∑ h : Fin 4,
      (if cyclicSignature (cellIndex (g, h)) = cyclicSignature i then (1 : ℝ) else 0) *
        cellChange x g h
  have changes : Set.range probabilityChange = (LinearMap.range A.mulVecLin : Set (Cell → ℝ)) := by
    ext reading
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨fun j => x (rectangleIndex.symm j), ?_⟩
      exact funext (incidence_is_readout cyclicSignature x)
    · rintro ⟨x, rfl⟩
      refine ⟨fun j => x (rectangleIndex j), ?_⟩
      funext i
      let coords : Perturbation := fun j => x (rectangleIndex j)
      have transfer := incidence_is_readout cyclicSignature coords i
      change A.mulVec (fun j => coords (rectangleIndex.symm j)) i = probabilityChange coords i at transfer
      have restore : (fun j => coords (rectangleIndex.symm j)) = x := by
        funext j
        exact congrArg x (rectangleIndex.apply_symm_apply j)
      rw [restore] at transfer
      exact transfer.symm
  have spaces : Submodule.span ℝ (Set.range probabilityChange) = LinearMap.range A.mulVecLin := by
    rw [changes, Submodule.span_eq]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range probabilityChange)) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  rw [spaces]

/-- Separate histograms across the cyclic settings have rank 27. -/
theorem cyclic_separate_rank : ((separateIncidence true).map (Int.castRingHom ℝ)).rank = 27 :=
  le_antisymm cyclic_separate_rank_upper cyclic_separate_rank_lower

/-- Independent quarter-turn masks leave exactly 65 observable dimensions. -/
theorem masked_joint_rank : ((incidence maskedSignature).map (Int.castRingHom ℝ)).rank = 65 :=
  le_antisymm masked_joint_rank_upper masked_joint_rank_lower

end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
