/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingCycleFiber
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: A prescribed cycle record cuts out a simplex with sharp total variation diameter. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

/-! Omega original. -/

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

open Convexity Finset D5.S3.TotalVariation.Pinsker PauliCouplingUnequal PauliCouplingReadoutCalibration
open scoped BigOperators

abbrev Block := Fin 4
abbrev BlockCell := Block × Fin 4

section BlockGeometry

variable {Cell : Type*}

noncomputable def blockFloor (cells : BlockCell ≃ Cell) (B : Cell → ℝ) (s : Block) : ℝ :=
  ((univ : Finset (Fin 4)).image (fun j => B (cells (s, j)))).min'
    (univ_nonempty.image _)

private theorem blockFloor_le (cells : BlockCell ≃ Cell) (B : Cell → ℝ) (s j : Fin 4) :
    blockFloor cells B s ≤ B (cells (s, j)) := by
  exact min'_le _ _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)

private theorem blockFloor_attained (cells : BlockCell ≃ Cell) (B : Cell → ℝ) (s : Block) :
    ∃ j : Fin 4, B (cells (s, j)) = blockFloor cells B s := by
  exact (mem_image.mp (min'_mem _ (univ_nonempty.image _))).imp
    (fun _ h => h.2)

noncomputable def blockTable (cells : BlockCell ≃ Cell) (B : Cell → ℝ)
    (y : Block → ℝ) (i : Cell) : ℝ :=
  B i - blockFloor cells B (cells.symm i).1 + y (cells.symm i).1

@[simp] private theorem blockTable_apply (cells : BlockCell ≃ Cell) (B : Cell → ℝ)
    (y : Block → ℝ) (s j : Fin 4) :
    blockTable cells B y (cells (s, j)) = B (cells (s, j)) - blockFloor cells B s + y s := by
  simp [blockTable]

private def BlockShift (cells : BlockCell ≃ Cell) (B M : Cell → ℝ) : Prop :=
  ∃ x : Block → ℝ, (∑ s, x s) = 0 ∧
    ∀ s j, M (cells (s, j)) = B (cells (s, j)) + x s

def MassSimplex (ρ : ℝ) : Set (Block → ℝ) :=
  {y | (∀ s, 0 ≤ y s) ∧ (∑ s, y s) = ρ}

private theorem shifted_nonneg_iff_existsUnique (cells : BlockCell ≃ Cell) (B M : Cell → ℝ) :
    (BlockShift cells B M ∧ ∀ i, 0 ≤ M i) ↔
      ∃! y : Block → ℝ, y ∈ MassSimplex (∑ s, blockFloor cells B s) ∧
        M = blockTable cells B y := by
  constructor
  · rintro ⟨⟨x, hx, hMx⟩, hnonneg⟩
    let y : Block → ℝ := fun s => x s + blockFloor cells B s
    have hy_eq : M = blockTable cells B y := by
      funext i
      obtain ⟨⟨s, j⟩, rfl⟩ := cells.surjective i
      rw [blockTable_apply, hMx]
      dsimp [y]
      ring
    refine ⟨y, ⟨?_, hy_eq⟩, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro s
        obtain ⟨j, hj⟩ := blockFloor_attained cells B s
        have h := hnonneg (cells (s, j))
        rw [hMx, hj] at h
        dsimp [y]
        linarith
      · simp [y, sum_add_distrib, hx]
    · intro z hz
      funext s
      have h := congrFun (hz.2.symm.trans hy_eq) (cells (s, 0))
      simp only [blockTable_apply] at h
      linarith
  · rintro ⟨y, ⟨hy, hMy⟩, _⟩
    refine ⟨⟨fun s => y s - blockFloor cells B s, ?_, ?_⟩, ?_⟩
    · rw [sum_sub_distrib, hy.2, sub_self]
    · intro s j
      rw [hMy, blockTable_apply]
      ring
    · intro i
      obtain ⟨⟨s, j⟩, rfl⟩ := cells.surjective i
      rw [hMy, blockTable_apply]
      exact add_nonneg (sub_nonneg.mpr (blockFloor_le cells B s j)) (hy.1 s)

private theorem blockShift_floor (cells : BlockCell ≃ Cell) {B M : Cell → ℝ}
    {x : Block → ℝ} (hMx : ∀ s j, M (cells (s, j)) = B (cells (s, j)) + x s)
    (s : Block) :
    blockFloor cells M s = blockFloor cells B s + x s := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := blockFloor_attained cells B s
    simpa [hMx, hj] using blockFloor_le cells M s j
  · obtain ⟨j, hj⟩ := blockFloor_attained cells M s
    rw [hMx] at hj
    rw [← hj]
    exact add_le_add_left (blockFloor_le cells B s j) (x s)

private theorem blockShift_invariant (cells : BlockCell ≃ Cell) {B M : Cell → ℝ}
    (h : BlockShift cells B M) :
    blockTable cells M 0 = blockTable cells B 0 ∧
      (∑ s, blockFloor cells M s) = ∑ s, blockFloor cells B s := by
  obtain ⟨x, hx, hMx⟩ := h
  constructor
  · funext i
    obtain ⟨⟨s, j⟩, rfl⟩ := cells.surjective i
    rw [blockTable_apply, blockTable_apply, blockShift_floor cells hMx, hMx]
    ring
  · simp [blockShift_floor cells hMx, sum_add_distrib, hx]

private theorem blockTable_tv [Fintype Cell] (cells : BlockCell ≃ Cell) (B : Cell → ℝ)
    (y z : Block → ℝ) :
    totalVariation (blockTable cells B y) (blockTable cells B z) =
      4 * totalVariation y z := by
  unfold totalVariation
  rw [← cells.sum_comp (fun i => |blockTable cells B y i - blockTable cells B z i|)]
  simp only [Fintype.sum_prod_type, blockTable_apply, add_sub_add_left_eq_sub,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  ring

private def vertex (ρ : ℝ) (s : Block) (t : Block) : ℝ :=
  if t = s then ρ else 0

private theorem vertex_mem {ρ : ℝ} (hρ : 0 ≤ ρ) (s : Block) : vertex ρ s ∈ MassSimplex ρ := by
  refine ⟨fun t => ?_, by simp [vertex]⟩
  unfold vertex
  split <;> simp_all

private theorem massSimplex_tv_le {ρ : ℝ} {y z : Block → ℝ}
    (hy : y ∈ MassSimplex ρ) (hz : z ∈ MassSimplex ρ) :
    totalVariation y z ≤ ρ := by
  have habs (s : Block) : |y s - z s| ≤ y s + z s :=
    abs_le.mpr ⟨by linarith [hy.1 s], by linarith [hz.1 s]⟩
  calc
    totalVariation y z ≤ (1 / 2 : ℝ) * ∑ s, (y s + z s) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => habs s) (by norm_num)
    _ = ρ := by rw [sum_add_distrib, hy.2, hz.2]; ring

private theorem vertex_tv {ρ : ℝ} (hρ : 0 ≤ ρ) :
    totalVariation (vertex ρ 0) (vertex ρ 1) = ρ := by
  norm_num [totalVariation, vertex, Fin.sum_univ_four, abs_of_nonneg hρ,
    abs_of_nonpos (neg_nonpos.mpr hρ)]
  ring

private theorem blockFiber_diameter [Fintype Cell] (cells : BlockCell ≃ Cell)
    (B : Cell → ℝ) (hρ : 0 ≤ ∑ s, blockFloor cells B s) (fiber : (Cell → ℝ) → Prop)
    (hfiber : ∀ M, fiber M ↔ BlockShift cells B M ∧ ∀ i, 0 ≤ M i) :
    let ρ := ∑ s, blockFloor cells B s
    IsGreatest {D : ℝ | ∃ M N, fiber M ∧ fiber N ∧ totalVariation M N = D} (4 * ρ) := by
  let ρ := ∑ s, blockFloor cells B s
  have hchar (M) : fiber M ↔
      ∃! y : Block → ℝ, y ∈ MassSimplex ρ ∧ M = blockTable cells B y :=
    (hfiber M).trans (shifted_nonneg_iff_existsUnique cells B M)
  have htable (y : Block → ℝ) (hy : y ∈ MassSimplex ρ) : fiber (blockTable cells B y) := by
    apply (hchar _).mpr
    refine ⟨y, ⟨hy, rfl⟩, ?_⟩
    intro z hz
    funext s
    have h := congrFun hz.2 (cells (s, 0))
    simp only [blockTable_apply] at h
    linarith
  constructor
  · refine ⟨_, _, htable _ (vertex_mem hρ 0), htable _ (vertex_mem hρ 1), ?_⟩
    rw [blockTable_tv, vertex_tv hρ]
  · rintro d ⟨M, N, hM, hN, rfl⟩
    obtain ⟨y, ⟨hy, rfl⟩, _⟩ := (hchar M).mp hM
    obtain ⟨z, ⟨hz, rfl⟩, _⟩ := (hchar N).mp hN
    rw [blockTable_tv]
    exact mul_le_mul_of_nonneg_left (massSimplex_tv_le hy hz) (by norm_num)


end BlockGeometry

abbrev PauliCell := Fin 4 × Fin 4

def fixedCycleBlocks (rev : Bool) : (Fin 4 × Fin 4) ≃ PauliCell where
  toFun si := (si.2, cycleBlockIndex rev si.2 si.1)
  invFun ij := (cycleBlockIndex rev ij.1 ij.2, ij.1)
  left_inv := by
    rintro ⟨s, i⟩
    cases rev <;> fin_cases s <;> fin_cases i <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases rev <;> fin_cases i <;> fin_cases j <;> rfl

def matchesFixedCycle (rev : Bool) (base table : PauliCell → ℝ) : Prop :=
  let B : JointTable := fun i j => base (i, j)
  let M : JointTable := fun i j => table (i, j)
  HasMarginals (fun i => ∑ j, B i j) (fun j => ∑ i, B i j) M ∧
  (∀ k, xorWeight M k = xorWeight B k) ∧
  ∀ k, coefficient M (observedCycle rev k) = coefficient B (observedCycle rev k)

private theorem matchesFixedCycle_iff_blockShift (rev : Bool) (base table : PauliCell → ℝ) :
    matchesFixedCycle rev base table ↔
      BlockShift (fixedCycleBlocks rev) base table ∧ ∀ i, 0 ≤ table i := by
  let B : JointTable := fun i j => base (i, j)
  let M : JointTable := fun i j => table (i, j)
  let d : JointTable := fun i j => M i j - B i j
  constructor
  · rintro ⟨⟨hn, hr, hc⟩, hx, hg⟩
    have rows (i : Fin 4) : (∑ j, d i j) = 0 := by
      simp only [d, sum_sub_distrib]
      exact sub_eq_zero.mpr (hr i)
    have cols (j : Fin 4) : (∑ i, d i j) = 0 := by
      simp only [d, sum_sub_distrib]
      exact sub_eq_zero.mpr (hc j)
    have xor (k : Fin 4) : xorWeight d k = 0 := by
      have h : (∑ i, M i (i ^^^ k)) = ∑ i, B i (i ^^^ k) := hx k
      simp only [d, xorWeight, sum_sub_distrib, h, sub_self]
    have gap (k : Fin 3) : coefficient d (observedCycle rev k) = 0 := by
      change coefficient (fun i j => M i j - B i j) _ = 0
      rw [coefficient_sub]
      exact sub_eq_zero.mpr (hg k)
    obtain ⟨x, hsum, hshape⟩ := (cyclic_readout_kernel_iff rev d).1 ⟨rows, cols, xor, gap⟩
    refine ⟨⟨x, hsum, ?_⟩, fun ij => hn ij.1 ij.2⟩
    intro s j
    let ij := fixedCycleBlocks rev (s, j)
    have hblock : cycleBlockIndex rev ij.1 ij.2 = s :=
      congrArg Prod.fst ((fixedCycleBlocks rev).left_inv (s, j))
    have h := hshape ij.1 ij.2
    rw [hblock] at h
    simpa only [d, M, B, Prod.eta] using sub_eq_iff_eq_add'.mp h
  · rintro ⟨⟨x, hsum, hshift⟩, hn⟩
    have shape (i j : Fin 4) : d i j = x (cycleBlockIndex rev i j) := by
      have h := hshift ((fixedCycleBlocks rev).symm (i, j)).1
        ((fixedCycleBlocks rev).symm (i, j)).2
      rw [Prod.eta, Equiv.apply_symm_apply] at h
      exact sub_eq_iff_eq_add'.mpr h
    obtain ⟨rows, cols, xor, gap⟩ := (cyclic_readout_kernel_iff rev d).2 ⟨x, hsum, shape⟩
    refine ⟨⟨fun i j => hn (i, j), ?_, ?_⟩, ?_, ?_⟩
    · intro i
      exact sub_eq_zero.mp (by simpa only [d, sum_sub_distrib] using rows i)
    · intro j
      exact sub_eq_zero.mp (by simpa only [d, sum_sub_distrib] using cols j)
    · intro k
      exact sub_eq_zero.mp (by simpa only [d, xorWeight, sum_sub_distrib] using xor k)
    · intro k
      exact sub_eq_zero.mp (by simpa only [d, coefficient_sub] using gap k)

private theorem fixedCycleSimplex (rev : Bool) (base table : PauliCell → ℝ) :
    matchesFixedCycle rev base table ↔
      ∃! y : Fin 4 → ℝ, y ∈ MassSimplex (∑ s, blockFloor (fixedCycleBlocks rev) base s) ∧
        table = blockTable (fixedCycleBlocks rev) base y :=
  (matchesFixedCycle_iff_blockShift rev base table).trans
    (shifted_nonneg_iff_existsUnique (fixedCycleBlocks rev) base table)

private theorem fixedCycleDiameter_at_readout (rev : Bool)
    (base : PauliCell → ℝ) (hbase : ∀ i, 0 ≤ base i) :
    IsGreatest {diameter : ℝ | ∃ m n, matchesFixedCycle rev base m ∧
      matchesFixedCycle rev base n ∧ totalVariation m n = diameter}
      (4 * ∑ s, blockFloor (fixedCycleBlocks rev) base s) :=
  blockFiber_diameter (fixedCycleBlocks rev) base (by
    apply sum_nonneg
    intro s _
    obtain ⟨j, hj⟩ := blockFloor_attained (fixedCycleBlocks rev) base s
    rw [← hj]
    exact hbase (fixedCycleBlocks rev (s, j)))
    (matchesFixedCycle rev base) (matchesFixedCycle_iff_blockShift rev base)

/-- With fixed normalized row, column, XOR and directed-cycle readouts, the
admissible tables are a translated simplex. The table and sum of minima extracted
from any member are independent of which member is used, and the greatest TV is
four times that sum. -/
theorem cyclic_at_record_simplex_diameter (reverse : Bool)
    (base : PauliCell → ℝ) (hbase : ∀ ij, 0 ≤ base ij) (htotal : ∑ ij, base ij = 1) :
    let diameter := 4 * ∑ s, blockFloor (fixedCycleBlocks reverse) base s
    let cells := fixedCycleBlocks reverse
    (∀ table, matchesFixedCycle reverse base table → (∑ ij, table ij) = 1) ∧
    (∀ table, matchesFixedCycle reverse base table ↔
      ∃! y : Fin 4 → ℝ, y ∈ MassSimplex (∑ s, blockFloor cells base s) ∧
        table = blockTable cells base y) ∧
    (∀ table, matchesFixedCycle reverse base table →
      blockTable cells table 0 = blockTable cells base 0 ∧
        (∑ s, blockFloor cells table s) = ∑ s, blockFloor cells base s) ∧
    IsGreatest {d : ℝ | ∃ m n, matchesFixedCycle reverse base m ∧
      matchesFixedCycle reverse base n ∧ totalVariation m n = d} diameter := by
  refine ⟨?_, fixedCycleSimplex reverse base, ?_, fixedCycleDiameter_at_readout reverse base hbase⟩
  · intro table h
    rw [Fintype.sum_prod_type] at htotal ⊢
    have hrow (i : Fin 4) : (∑ j : Fin 4, table (i, j)) = ∑ j : Fin 4, base (i, j) := h.1.2.1 i
    simpa only [hrow] using htotal
  · intro table h
    exact blockShift_invariant (fixedCycleBlocks reverse)
      ((matchesFixedCycle_iff_blockShift reverse base table).1 h).1

/-- The signed table obtained by setting the three unseen joint coefficients to zero. -/
noncomputable def signedCycleTable (rev : Bool)
    (p r q : Fin 4 → ℝ) (g : Fin 3 → ℝ) (i j : Fin 4) : ℝ :=
  (p i + r j + q (i ^^^ j)) / 4 - 1 / 8 +
    (∑ k, g k * (productSign (observedCycle rev k) (i, j) : ℝ)) / 16

private theorem signedCycleTable_marginals (rev : Bool)
    (p r q : Fin 4 → ℝ) (g : Fin 3 → ℝ)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hq : ∑ i, q i = 1) :
    (∀ i, ∑ j, signedCycleTable rev p r q g i j = p i) ∧
    (∀ j, ∑ i, signedCycleTable rev p r q g i j = r j) ∧
    (∀ k, xorWeight (signedCycleTable rev p r q g) k = q k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    cases rev <;> fin_cases i <;>
      norm_num [signedCycleTable, observedCycle, productSign, sign, Fin.sum_univ_four, Fin.sum_univ_three,
        xor_table, xorTable] at hp hr hq ⊢ <;> linarith
  · intro j
    cases rev <;> fin_cases j <;>
      norm_num [signedCycleTable, observedCycle, productSign, sign, Fin.sum_univ_four, Fin.sum_univ_three,
        xor_table, xorTable] at hp hr hq ⊢ <;> linarith
  · intro k
    cases rev <;> fin_cases k <;>
      norm_num [xorWeight, signedCycleTable, observedCycle, productSign, sign, Fin.sum_univ_four, Fin.sum_univ_three,
        xor_table, xorTable] at hp hr hq ⊢ <;> linarith

set_option maxHeartbeats 1000000 in
private theorem signedCycleTable_readout (rev : Bool)
    (p r q : Fin 4 → ℝ) (g : Fin 3 → ℝ) (k : Fin 3) :
    coefficient (signedCycleTable rev p r q g) (observedCycle rev k) = g k := by
  rw [show coefficient (signedCycleTable rev p r q g) (observedCycle rev k) =
    ∑ i : Fin 4 × Fin 4, signedCycleTable rev p r q g i.1 i.2 *
      (productSign (observedCycle rev k) i : ℝ) by rfl, Fintype.sum_prod_type]
  cases rev <;> fin_cases k <;>
    norm_num [signedCycleTable, observedCycle, productSign, sign, Fin.sum_univ_four, Fin.sum_univ_three,
      xor_table, xorTable] <;> ring

set_option maxHeartbeats 1000000 in
private theorem signedCycleTable_unmeasured (rev : Bool)
    (p r q : Fin 4 → ℝ) (g : Fin 3 → ℝ) (k : Fin 6)
    (h : ∀ a, index k ≠ observedCycle rev a) :
    coefficient (signedCycleTable rev p r q g) (index k) = 0 := by
  rw [coefficient, Fintype.sum_prod_type]
  cases rev <;> fin_cases k <;>
    norm_num [index, observedCycle, Fin.forall_fin_succ] at h <;>
    norm_num [signedCycleTable, index, observedCycle, productSign, sign, Fin.sum_univ_four,
      Fin.sum_univ_three, xor_table, xorTable] <;> ring

/-- A signed joint table with the desired record has a nonnegative representative exactly when
the sum of its four block minima is nonnegative. -/
private theorem cyclic_record_feasible_iff (reverse : Bool) (base : PauliCell → ℝ) :
    (∃ table, matchesFixedCycle reverse base table) ↔
      0 ≤ ∑ s, blockFloor (fixedCycleBlocks reverse) base s := by
  let cells := fixedCycleBlocks reverse
  let ρ := ∑ s, blockFloor cells base s
  have singleton (y : Fin 4 → ℝ) (hy : y ∈ MassSimplex ρ) :
      matchesFixedCycle reverse base (blockTable cells base y) := by
    apply (fixedCycleSimplex reverse base _).mpr
    refine ⟨y, ⟨hy, rfl⟩, ?_⟩
    intro z hz
    funext s
    have h := congrFun hz.2 (cells (s, 0))
    change blockTable cells base y (cells (s, 0)) = blockTable cells base z (cells (s, 0)) at h
    simp only [blockTable_apply] at h
    linarith
  constructor
  · rintro ⟨table, htable⟩
    obtain ⟨y, ⟨hy, _⟩, _⟩ := (fixedCycleSimplex reverse base table).mp htable
    rw [← hy.2]
    exact sum_nonneg fun s _ => hy.1 s
  · intro hρ
    exact ⟨_, singleton _ (vertex_mem hρ 0)⟩


/-- A nonnegative joint table realizing the prescribed laws and exact cyclic readouts. -/
def realizesCyclicRecord (reverse : Bool)
    (p r q : Fin 4 → ℝ) (g : Fin 3 → ℝ) (table : PauliCell → ℝ) : Prop :=
  let m : JointTable := fun i j => table (i, j)
  HasMarginals p r m ∧ (∀ k, xorWeight m k = q k) ∧
    ∀ k, coefficient m (observedCycle reverse k) = g k

/-- The signed construction decides the compatibility of the measured record.
When the block minima have nonnegative sum, four times their sum is the
attained total variation diameter of the compatible normalized tables. -/
theorem cyclic_record_compatibility (reverse : Bool)
    (p r q : StdSimplex ℝ (Fin 4)) (g : Fin 3 → ℝ) :
    let B : PauliCell → ℝ := fun ij => signedCycleTable reverse p.weights r.weights q.weights g ij.1 ij.2
    let ρ := ∑ s, blockFloor (fixedCycleBlocks reverse) B s
    let realizes := realizesCyclicRecord reverse p.weights r.weights q.weights g
    ((∃ table, realizes table) ↔ 0 ≤ ρ) ∧
    (∀ table, realizes table → (∑ ij, table ij) = 1) ∧
    (0 ≤ ρ → IsGreatest {d : ℝ | ∃ m n, realizes m ∧ realizes n ∧ totalVariation m n = d} (4 * ρ)) ∧
    (∀ k : Fin 6, (∀ a, index k ≠ observedCycle reverse a) →
      coefficient (fun i j => B (i, j)) (index k) = 0) := by
  let B : PauliCell → ℝ := fun ij => signedCycleTable reverse p.weights r.weights q.weights g ij.1 ij.2
  have sumLaw (law : StdSimplex ℝ (Fin 4)) : ∑ i, law.weights i = 1 := by
    rw [← law.total, Finsupp.sum_fintype]
    simp
  have ⟨hrow, hcol, hxor⟩ :=
    signedCycleTable_marginals reverse p.weights r.weights q.weights g (sumLaw p) (sumLaw r) (sumLaw q)
  have hread := signedCycleTable_readout reverse p.weights r.weights q.weights g
  let realizes := realizesCyclicRecord reverse p.weights r.weights q.weights g
  have hmatch (table : PauliCell → ℝ) : matchesFixedCycle reverse B table ↔ realizes table := by
    simp only [matchesFixedCycle, realizes, realizesCyclicRecord, B, hrow, hcol, hxor, hread]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hmatch] using cyclic_record_feasible_iff reverse B
  · intro table htable
    rw [Fintype.sum_prod_type]
    simp only [realizesCyclicRecord] at htable
    simpa only [htable.1.2.1] using sumLaw p
  · intro hρ
    exact blockFiber_diameter (fixedCycleBlocks reverse) B hρ realizes fun t =>
      (hmatch t).symm.trans (matchesFixedCycle_iff_blockShift reverse B t)
  · exact signedCycleTable_unmeasured reverse p.weights r.weights q.weights g

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
