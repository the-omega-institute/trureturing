/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeBitMoves]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.claim; result=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.result; claim=D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/ExtensionBounds/Q9RootedDegreeDeletion.claim
   digest: An integer degree-deletion certificate bounds the Q9 extension of a rooted 102-point component by 233. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeBitMoves

/-! An integer degree-deletion certificate for a rooted 102-point component of the nine-cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ExtensionBounds.Q9RootedDegreeDeletion

open Finset
open scoped BigOperators
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (flip_adj)
open BalancedCubeGirth (adjacent_exists_flip)
open CoordinateHalves.CubeBitMoves (toggle)

private def excess {V : Type*} [DecidableEq V] (N : V → Finset V)
    (R : Finset V) (d : ℕ) (v : V) : ℕ :=
  (N v ∩ R).card - d

/-- Weight the deletion inequalities and use symmetry to collect by deleted vertex. -/
private theorem degreeDeletionDual {V : Type*} [DecidableEq V] (N : V → Finset V)
    (symm : ∀ v x, x ∈ N v ↔ v ∈ N x) (R U : Finset V)
    (d s : ℕ) (weight : V → ℕ)
    (hdeg : ∀ v ∈ U, (N v ∩ U).card ≤ d)
    (overload : V → ℕ)
    (hcoeff : ∀ v ∈ R, weight v * excess N R d v + ∑ x ∈ N v ∩ R, weight x ≤ s + overload v) :
    ∑ v ∈ R, weight v * excess N R d v ≤ s * (R \ U).card + ∑ v ∈ R, overload v := by
  let D := R \ U
  let k := excess N R d
  have localBound (v : V) (hv : v ∈ R) :
      k v ≤ (if v ∈ D then k v else 0) + (N v ∩ D).card := by
    by_cases hd : v ∈ D
    · simp only [ite_eq_left hd]
      omega
    · have hu : v ∈ U := by
        by_contra hvu
        exact hd (mem_sdiff.mpr ⟨hv, hvu⟩)
      have hsplit : (N v ∩ R) \ U = N v ∩ D := by
        ext x
        simp [D, and_assoc]
      have hkept : ((N v ∩ R) ∩ U).card ≤ d :=
        (card_le_card (by
          intro x hx
          simp only [mem_inter] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩)).trans (hdeg v hu)
      have hcard := card_inter_add_card_sdiff (N v ∩ R) U
      rw [hsplit] at hcard
      simp only [hd, ite_false, zero_add, k, excess]
      omega
  have selfSum :
      (∑ v ∈ R, weight v * (if v ∈ D then k v else 0)) =
        ∑ v ∈ D, weight v * k v := by
    simp only [mul_ite, mul_zero]
    rw [← sum_filter]
    congr 1
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr sdiff_subset)
  have neighborSum :
      (∑ v ∈ R, weight v * (N v ∩ D).card) =
        ∑ x ∈ D, ∑ v ∈ N x ∩ R, weight v := by
    calc
      _ = ∑ v ∈ R, ∑ x ∈ D, if x ∈ N v then weight v else 0 := by
        apply sum_congr rfl
        intro v _
        rw [← sum_filter]
        have hfilter : D.filter (· ∈ N v) = N v ∩ D := by
          ext x
          simp [and_comm]
        rw [hfilter, sum_const, nsmul_eq_mul, mul_comm]
        rfl
      _ = ∑ x ∈ D, ∑ v ∈ R, if v ∈ N x then weight v else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro v _
        by_cases h : x ∈ N v
        · simp [h, (symm v x).mp h]
        · simp [h, mt (symm v x).mpr h]
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        congr 1
        ext v
        simp [and_comm]
  calc
    _ ≤ ∑ v ∈ R, weight v * ((if v ∈ D then k v else 0) + (N v ∩ D).card) :=
      sum_le_sum fun v hv => Nat.mul_le_mul_left _ (localBound v hv)
    _ = ∑ v ∈ D, (weight v * k v + ∑ x ∈ N v ∩ R, weight x) := by
      simp only [Nat.mul_add, sum_add_distrib, selfSum, neighborSum]
    _ ≤ ∑ v ∈ D, (s + overload v) := sum_le_sum fun v hv => hcoeff v (sdiff_subset hv)
    _ = s * D.card + ∑ v ∈ D, overload v := by
      simp [sum_add_distrib, nsmul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)) _

private abbrev Vertex := BitVec 9

private def neighbors (v : Vertex) : Finset Vertex :=
  (univ : Finset (Fin 9)).image (toggle v)

private theorem mem_neighbors_iff (v x : Vertex) :
    x ∈ neighbors v ↔ (hypercube 9).Adj (cubeBitVec 9 v) (cubeBitVec 9 x) := by
  simp only [neighbors, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [toggle, cubeBitVec_xor_single]
    exact flip_adj _ _
  · intro h
    obtain ⟨i, hi⟩ := adjacent_exists_flip h
    refine ⟨i, (cubeBitVec 9).injective ?_⟩
    rw [toggle, cubeBitVec_xor_single, hi]
    rfl

private def coreList : List Vertex := [
  0, 1, 2, 4, 9, 13, 15, 17, 21, 23, 34, 38, 39, 40, 41, 43, 46, 48, 50, 51, 53, 56, 60, 66, 70,
  71, 72, 74, 75, 77, 80, 81, 83, 86, 88, 92, 104, 108, 112, 116, 132, 133, 134, 139, 142, 143,
  147, 150, 151, 163, 165, 167, 171, 172, 174, 179, 180, 181, 188, 195, 197, 199, 203, 204, 205,
  211, 212, 214, 220, 236, 244, 260, 261, 262, 267, 270, 271, 275, 278, 279, 291, 293, 295, 299,
  300, 302, 307, 308, 309, 316, 323, 325, 327, 331, 332, 333, 339, 340, 342, 348, 364, 372]

private def coreBits : Finset Vertex := coreList.toFinset

/-- The 102-point cubic support written in little-endian cube coordinates. -/
def coreSupport : Finset (Fin 9 → Bool) :=
  coreBits.map (cubeBitVec 9).toEmbedding

private def vertices : List Vertex :=
  (List.finRange 512).map BitVec.ofFin

private theorem mem_vertices (v : Vertex) : v ∈ vertices :=
  List.mem_map.mpr ⟨v.toFin, List.mem_finRange _, rfl⟩

-- The masks permit constant-size membership tests inside the degree computations.
set_option linter.style.longLine false in
private def inCore (v : Vertex) : Bool :=
  Nat.testBit
    0x0000000000000000000000000000000000101000105838a8103858a800c8c87000101000105838a8103858a800c8c87000111100114b2dc4112d4bc400a2a217
    v.toNat

set_option linter.style.longLine false in
private def inResidual (v : Vertex) : Bool :=
  Nat.testBit
    0xffefefffefa7c757efc7a757ff37378fef868647860000018600000127010100ef868647860000018600000127010100ee80802a80000000800000004c000000
    v.toNat

private def allBits : Finset Vertex :=
  (univ : Finset (Fin 512)).image BitVec.ofFin

private theorem mem_allBits (v : Vertex) : v ∈ allBits :=
  mem_image.mpr ⟨v.toFin, mem_univ _, rfl⟩

private def filteredNeighbors (contains : Vertex → Bool) (v : Vertex) : Finset Vertex :=
  (neighbors v).filter (fun x => contains x = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Closed certificate checks evaluate up to 512 vertices in the kernel.
private theorem inCore_iff (v : Vertex) : inCore v = true ↔ v ∈ coreBits := by
  let mask := allBits.filter (fun x => inCore x = true)
  have h : coreList.all inCore = true := by decide +kernel
  have hcard : (allBits.filter (fun x => inCore x = true)).card ≤ coreBits.card := by
    decide +kernel
  have heq : coreBits = mask :=
    eq_of_subset_of_card_le (fun x hx =>
      mem_filter.mpr ⟨mem_allBits x, List.all_eq_true.mp h x (List.mem_toFinset.mp hx)⟩) hcard
  rw [heq]
  simp only [mask, mem_filter, mem_allBits, true_and]

private def residual : Finset Vertex :=
  allBits.filter (fun v => inResidual v = true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
-- Closed certificate checks evaluate up to 512 vertices in the kernel.
private theorem mem_residual (v : Vertex) :
    v ∈ residual ↔ v ∉ coreBits ∧ (neighbors v ∩ coreBits).card = 0 := by
  have h : vertices.all (fun x => inResidual x ==
      (!inCore x && ((filteredNeighbors inCore x).card == 0))) = true := by
    decide +kernel
  have hn : filteredNeighbors inCore v = neighbors v ∩ coreBits := by
    ext x
    simp only [filteredNeighbors, mem_filter, mem_inter, inCore_iff]
  simp only [residual, mem_filter, mem_allBits, true_and]
  rw [beq_iff_eq.mp (List.all_eq_true.mp h v (mem_vertices v)), Bool.and_eq_true,
    Bool.not_eq_true_eq_eq_false, ← Bool.eq_false_eq_not_eq_true, inCore_iff, hn, beq_iff_eq]

/-- Positive multipliers grouped by the symmetry orbits of their rows. -/
-- Zero denotes a local inequality that receives no weight.
private def multiplierTable : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 761, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 839, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 798, 0, 566,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 380, 833, 452, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 419, 394, 814, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 341,
  341, 0, 0, 0, 0, 341, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  380, 833, 452, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 419, 394, 814, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 341, 341, 0, 0, 0, 0, 341, 0, 623, 567, 0, 0, 0, 0, 0, 221, 88, 0, 0, 0, 0, 0, 0,
  221, 88, 0, 0, 0, 0, 0, 0, 0, 0, 0, 539, 843, 200, 159, 0, 207, 0, 172, 0, 0, 0, 0, 0, 319, 93,
  568, 0, 0, 977, 0, 0, 313, 631, 47, 0, 0, 0, 1000, 0, 0, 203, 222, 99, 0, 0, 0, 324, 207, 0, 172,
  0, 0, 0, 0, 0, 313, 631, 47, 0, 0, 0, 1000, 0, 319, 93, 568, 0, 0, 977, 0, 0, 0, 203, 222, 99, 0,
  0, 0, 324, 0, 0, 0, 650, 794, 249, 208, 0, 0, 179, 197, 247, 0, 0, 0, 300, 0, 179, 197, 247, 0,
  0, 0, 300, 341, 0, 0, 225, 0, 341, 341, 0]

private def multiplier (v : Vertex) : ℕ :=
  multiplierTable[v.toNat]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- The kernel checks the internal degree at every vertex of the support.
private theorem core_data :
    coreBits.card = 102 ∧
    (∀ v ∈ coreBits, (neighbors v ∩ coreBits).card = 3) ∧
    residual.card = 175 := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  have h : coreList.all (fun v => (filteredNeighbors inCore v).card == 3) = true := by
    decide +kernel
  intro v hv
  have hn : filteredNeighbors inCore v = neighbors v ∩ coreBits := by
    ext x
    simp only [filteredNeighbors, mem_filter, mem_inter, inCore_iff]
  rw [← hn]
  exact beq_iff_eq.mp (List.all_eq_true.mp h v (List.mem_toFinset.mp hv))

private def residualExcess (v : Vertex) : ℕ :=
  (filteredNeighbors inResidual v).card - 3

private def residualCharge (v : Vertex) : ℕ :=
  multiplier v * residualExcess v + ∑ x ∈ filteredNeighbors inResidual v, multiplier x

private def overload (v : Vertex) : ℕ :=
  residualCharge v - 2048

private theorem le_add_sub (a s : ℕ) : a ≤ s + (a - s) := by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
-- Evaluate both integer totals in the kernel.
private theorem dual_data :
    (∑ v ∈ residual, multiplier v * excess neighbors residual 3 v) = 91696 ∧
    (∑ v ∈ residual, overload v) = 3588 := by
  have hn (v : Vertex) : filteredNeighbors inResidual v = neighbors v ∩ residual := by
    ext x
    simp only [filteredNeighbors, mem_filter, mem_inter, residual, mem_allBits, true_and]
  have he (v : Vertex) : excess neighbors residual 3 v = residualExcess v := by
    rw [residualExcess, hn, excess]
  simp only [he]
  constructor <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem encoded_bound (U : Finset Vertex) (hC : coreBits ⊆ U)
    (hdeg : ∀ v ∈ U, (neighbors v ∩ U).card ≤ 3) : U.card ≤ 233 := by
  have hsymm (v x : Vertex) : x ∈ neighbors v ↔ v ∈ neighbors x := by
    rw [mem_neighbors_iff, mem_neighbors_iff]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  have hres : U \ coreBits ⊆ residual := by
    intro v hv
    obtain ⟨hvu, hvc⟩ := mem_sdiff.mp hv
    refine (mem_residual v).mpr ⟨hvc, ?_⟩
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hcv, hcC⟩ := mem_inter.mp hc
    have hsub : insert v (neighbors c ∩ coreBits) ⊆ neighbors c ∩ U := by
      apply insert_subset_iff.mpr
      exact ⟨mem_inter.mpr ⟨(hsymm v c).mp hcv, hvu⟩,
        inter_subset_inter_left hC⟩
    have hnot : v ∉ neighbors c ∩ coreBits := fun h => hvc (mem_inter.mp h).2
    have hle := (card_le_card hsub).trans (hdeg c (hC hcC))
    rw [card_insert_of_notMem hnot, core_data.2.1 c hcC] at hle
    omega
  have hcoeff (v : Vertex) :
      multiplier v * excess neighbors residual 3 v +
        (∑ x ∈ neighbors v ∩ residual, multiplier x) ≤ 2048 + overload v := by
    have hn : filteredNeighbors inResidual v = neighbors v ∩ residual := by
      ext x
      simp only [filteredNeighbors, mem_filter, mem_inter, residual, mem_allBits, true_and]
    have he : excess neighbors residual 3 v = residualExcess v := by
      rw [residualExcess, hn, excess]
    rw [he, ← hn]
    exact le_add_sub (residualCharge v) 2048
  have hdual := degreeDeletionDual neighbors hsymm residual U 3 2048 multiplier hdeg
    overload (fun v _ => hcoeff v)
  rw [dual_data.1, dual_data.2] at hdual
  have hpartition := card_sdiff_add_card_eq_card hC
  have hresidual := card_sdiff_add_card_inter residual U
  have hcard : (U \ coreBits).card ≤ (residual ∩ U).card := by
    apply card_le_card
    intro v hv
    exact mem_inter.mpr ⟨hres hv, (mem_sdiff.mp hv).1⟩
  rw [core_data.1] at hpartition
  rw [core_data.2.2] at hresidual
  omega

open Classical in
/-- A proposed induced subcubic extension above 233 vertices of an automorphic image. -/
noncomputable def claim : Prop :=
  ∃ (g : hypercube 9 ≃g hypercube 9) (U : Finset (Fin 9 → Bool)),
    coreSupport.map g.toEquiv.toEmbedding ⊆ U ∧ 233 < U.card ∧
    ∀ v ∈ U, (U.filter (fun x => (hypercube 9).Adj v x)).card ≤ 3

open Classical in
/-- Every subcubic extension of an image of the rooted component has at most 233 vertices. -/
theorem result : ¬ claim := by
  rintro ⟨g, U, hC, hcard, hdeg⟩
  let e := (cubeBitVec 9).trans g.toEquiv
  have hadj (v x : Vertex) : x ∈ neighbors v ↔ (hypercube 9).Adj (e v) (e x) := by
    rw [mem_neighbors_iff]
    exact g.map_rel_iff.symm
  let T := U.map e.symm.toEmbedding
  have hT (v : Vertex) : v ∈ T ↔ e v ∈ U := by
    simp only [T, mem_map_equiv, Equiv.symm_symm]
  have hsub : coreBits ⊆ T := by
    intro v hv
    exact (hT v).mpr (hC (mem_map.mpr
      ⟨cubeBitVec 9 v, mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩))
  have hlocal (v : Vertex) (hv : v ∈ T) : (neighbors v ∩ T).card ≤ 3 := by
    have heq : (neighbors v ∩ T).map e.toEmbedding =
        U.filter (fun x => (hypercube 9).Adj (e v) x) := by
      ext x
      obtain ⟨y, rfl⟩ := e.surjective x
      simp only [mem_map_equiv, e.symm_apply_apply, mem_inter, mem_filter,
        hT, hadj, and_comm]
    rw [← card_map e.toEmbedding, heq]
    exact hdeg (e v) ((hT v).mp hv)
  have hle := encoded_bound T hsub hlocal
  change (U.map e.symm.toEmbedding).card ≤ 233 at hle
  rw [card_map] at hle
  omega

#print axioms result

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.ExtensionBounds.Q9RootedDegreeDeletion
