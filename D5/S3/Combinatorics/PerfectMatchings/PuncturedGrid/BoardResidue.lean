/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/BoardResidue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/BoardResidue
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: The perfect matching count of an odd rectangular board with one even-even hole has an exact residue modulo eight. -/

import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.FiberCongruence
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.MatchingIncidence
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.GroundedGram
import D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid.DeletedMinorParity
import D5.S3.Combinatorics.Hankel.SunA006077Blocks
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Symmetric

namespace ByunBipartiteDet

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem det_eq_zero_of_color_card_ne {R : Type*} [CommRing R]
    (color : V → Bool) (M : Matrix V V R)
    (hzero : ∀ i j, color i = color j → M i j = 0)
    (hcard : Fintype.card {v // color v = false} ≠ Fintype.card {v // color v ≠ false}) :
    M.det = 0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hsame : ∃ i, color (σ i) = color i
  · obtain ⟨i, hi⟩ := hsame
    have hprod : (∏ j, M (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hzero (σ i) i hi)
    rw [hprod, smul_zero]
  · exfalso
    apply hcard
    have hflip (i : V) : color i = false ↔ color (σ i) ≠ false := by
      have hne : color (σ i) ≠ color i := fun hi => hsame ⟨i, hi⟩
      cases hi : color i <;> cases hj : color (σ i) <;> simp [hi, hj] at hne ⊢
    exact Fintype.card_congr (σ.subtypeEquiv hflip)

private theorem intCast_sq_mod_four (z : ℤ) :
    (z : ZMod 4) ^ 2 = if (z : ZMod 2) = 0 then 0 else 1 := by
  have hparity : (z : ZMod 2) = 0 ↔ z % 2 = 0 := by
    simpa only [Int.cast_zero, Int.zero_emod, Nat.cast_ofNat] using
      ZMod.intCast_eq_intCast_iff' z 0 2
  rw [← Int.cast_pow, ← ZMod.intCast_mod (z ^ 2) 4, Nat.cast_ofNat, Int.sq_emod_four]
  by_cases h : (z : ZMod 2) = 0
  · simp [h, hparity.mp h]
  · have hodd : z % 2 = 1 := by
      have hne : z % 2 ≠ 0 := fun hz => h (hparity.mpr hz)
      omega
    simp [h, hodd]

/-- The determinant of `4I - A` modulo four from the binary determinant of a symmetric
checkerboard matrix. -/
private theorem det_four_sub_mod_four (color : V → Bool) (A : Matrix V V ℤ)
    (hsymm : A.IsSymm) (hzero : ∀ i j, color i = color j → A i j = 0) :
    (((4 : ℤ) • (1 : Matrix V V ℤ) - A).det : ZMod 4) =
      if (A.map fun z : ℤ => (z : ZMod 2)).det = 0 then 0
      else (-1 : ZMod 4) ^ (Fintype.card V / 2) := by
  have hreduce : (((4 : ℤ) • (1 : Matrix V V ℤ) - A).map fun z : ℤ => (z : ZMod 4)) =
      -(A.map fun z : ℤ => (z : ZMod 4)) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Int.zsmul_eq_mul,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, show (4 : ZMod 4) = 0 from ZMod.natCast_self 4,
      zero_mul, zero_sub, Matrix.neg_apply]
  rw [Int.cast_det, hreduce]
  by_cases hcard : Fintype.card {v // color v = false} = Fintype.card {v // color v ≠ false}
  · let k := Fintype.card {v // color v = false}
    let left : Fin k ≃ {v // color v = false} := (Fintype.equivFinOfCardEq rfl).symm
    let right : Fin k ≃ {v // color v ≠ false} := (Fintype.equivFinOfCardEq hcard.symm).symm
    let e : Fin k ⊕ Fin k ≃ V :=
      (Equiv.sumCongr left right).trans (Equiv.sumCompl (fun v => color v = false))
    have hleft (i : Fin k) : color (e (.inl i)) = false := (left i).property
    have hright (i : Fin k) : color (e (.inr i)) = true := by
      change color (right i).val = true
      have hi := (right i).property
      cases h : color (right i).val <;> simp [h] at hi ⊢
    have hsize : Fintype.card V = k + k := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr e).symm
    have hhalf : Fintype.card V / 2 = k := by omega
    let B : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => A (e (.inl i)) (e (.inr j))
    have hblocks : A.submatrix e e = Matrix.fromBlocks 0 B B.transpose 0 := by
      apply Matrix.ext
      intro i j
      rcases i with i | i <;> rcases j with j | j
      · exact hzero _ _ ((hleft i).trans (hleft j).symm)
      · rfl
      · exact hsymm.apply (e (.inl j)) (e (.inr i))
      · exact hzero _ _ ((hright i).trans (hright j).symm)
    have hdet : A.det = (-1 : ℤ) ^ k * B.det ^ 2 := by
      rw [← Matrix.det_submatrix_equiv_self e A, hblocks,
        D5.S3.Combinatorics.Hankel.SunA006077.cross_block_det, Matrix.det_transpose,
        pow_two, mul_assoc]
    have hdet₂ : (A.map fun z : ℤ => (z : ZMod 2)).det = (B.det : ZMod 2) ^ 2 := by
      rw [← Int.cast_det, hdet]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]
    have hzero₂ : (A.map fun z : ℤ => (z : ZMod 2)).det = 0 ↔ (B.det : ZMod 2) = 0 := by
      rw [hdet₂, sq_eq_zero_iff]
    have hsign : (-1 : ZMod 4) ^ Fintype.card V = 1 := by
      rw [hsize, pow_add, ← mul_pow]
      simp
    rw [Matrix.det_neg, hsign, one_mul, ← Int.cast_det, hdet, hhalf]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, intCast_sq_mod_four, hzero₂]
    by_cases hb : (B.det : ZMod 2) = 0 <;> simp [hb]
  · have hdet₂ : (A.map fun z : ℤ => (z : ZMod 2)).det = 0 := by
      refine det_eq_zero_of_color_card_ne color _ ?_ hcard
      intro i j hij
      simp [hzero i j hij]
    have hdet₄ : (-(A.map fun z : ℤ => (z : ZMod 4))).det = 0 := by
      refine det_eq_zero_of_color_card_ne color _ ?_ hcard
      intro i j hij
      simp [hzero i j hij]
    rw [hdet₄, ite_eq_left hdet₂]

end ByunBipartiteDet

namespace ByunBoardResidue

set_option autoImplicit false

open ByunAssignmentFibers ByunGridEncoding ByunGroundedGram
open scoped BigOperators Matrix

variable {p q : ℕ}

private theorem card_liveFace (z : FaceCell p q) :
    Fintype.card (LiveFace z) = p * q - 1 := by
  rw [Fintype.card_subtype_compl (fun f : FaceCell p q => f = z)]
  simp only [Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin]

private theorem card_black (z : FaceCell p q) :
    Fintype.card (Black p q) = Fintype.card (Primal p q) + Fintype.card (LiveFace z) := by
  have hpos : 0 < p * q :=
    Nat.mul_pos (Nat.zero_lt_of_lt z.1.isLt) (Nat.zero_lt_of_lt z.2.isLt)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_liveFace z,
    Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The perfect matching count of the punctured `(2p+1) × (2q+1)` board is
congruent to twice the grounded face determinant modulo eight. -/
private theorem card_boardMatching_modEq_two_det (z : FaceCell p q) :
    (Nat.card {M : (boardGraph z).Subgraph // M.IsPerfectMatching} : ℤ) ≡
      2 * ((4 : ℤ) • (1 : Matrix (LiveFace z) (LiveFace z) ℤ) -
        (puncturedGrid z).adjMatrix ℤ).det [ZMOD 8] := by
  let faces := (Fintype.equivFin (LiveFace z)).symm
  let rows (S : ByunFiberCongruence.SquareLabels z) :=
    (Finset.equivFinOfCardEq (s := S.val) S.property).symm
  let primalRows (S : ByunFiberCongruence.SquareLabels z) :
      Primal p q ≃ ↥(S.valᶜ : Finset (Black p q)) := by
    refine (Fintype.equivFin (Primal p q)).trans
      (Finset.equivFinOfCardEq (s := S.valᶜ) ?_).symm
    have hcompl := Finset.card_compl_add_card S.val
    rw [S.property, card_black z] at hcompl
    change (S.valᶜ : Finset (Black p q)).card = Fintype.card (Primal p q)
    change (S.valᶜ : Finset (Black p q)).card + Fintype.card (LiveFace z) =
      Fintype.card (Primal p q) + Fintype.card (LiveFace z) at hcompl
    exact Nat.add_right_cancel hcompl
  have hcount := ByunFiberCongruence.card_boardMatching_modEq_two_sum_det_sq
    z rows faces primalRows ByunMatchingIncidenceBridge.hPrimal ByunMatchingIncidenceBridge.hDual
    (fun S => ByunMinorConstantBridge.hPrimalConstant S (rows S) faces (primalRows S))
    (fun S => ByunMinorConstantBridge.hDualDet S (rows S) faces)
  have hsum :
      (∑ S : ByunFiberCongruence.SquareLabels z,
        (ByunFiberCongruence.groundedMinor S (rows S) faces).det ^ 2) =
      ∑ S : ByunGramCauchyBinet.SquareLabels z, ByunGramCauchyBinet.groundedMinorWeight S := by
    refine Finset.sum_congr rfl fun S _ => ?_
    exact ByunGramCauchyBinet.groundedMinor_det_sq_eq_weight S (rows S) faces
  rwa [hsum, ByunGramCauchyBinet.sum_groundedMinorWeight_eq_det] at hcount

private theorem binaryAdj_eq_deletedMinor (z : FaceCell p q) :
    ((puncturedGrid z).adjMatrix ℤ).map (fun a : ℤ => (a : ZMod 2)) =
      ByunDeletedMinor.deletedMinor z := by
  apply Matrix.ext
  intro i j
  have hadj : (puncturedGrid z).Adj i j ↔
      ((SimpleGraph.pathGraph p).boxProd (SimpleGraph.pathGraph q)).Adj i.val j.val := by
    change FaceAdjacent i.val j.val ↔ _
    simp only [FaceAdjacent, Nat.dist, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj,
      Fin.ext_iff]
    omega
  simp only [Matrix.map_apply, ByunDeletedMinor.deletedMinor, Matrix.submatrix_apply,
    ByunDeletedMinor.gridAdjacency, SimpleGraph.adjMatrix_apply]
  by_cases hij : (puncturedGrid z).Adj i j
  · simp only [ite_eq_left hij, ite_eq_left (hadj.mp hij), Int.cast_one]
  · simp only [ite_eq_right hij, ite_eq_right (fun ha => hij (hadj.mpr ha)), Int.cast_zero]

private def checkerboard {z : FaceCell p q} (i : LiveFace z) : Bool :=
  decide ((i.val.1.val + i.val.2.val) % 2 = 0)

private theorem adjMatrix_eq_zero_of_same_color {z : FaceCell p q} (i j : LiveFace z)
    (hij : checkerboard i = checkerboard j) : (puncturedGrid z).adjMatrix ℤ i j = 0 := by
  rw [SimpleGraph.adjMatrix_apply]
  apply ite_eq_right
  intro hadj
  unfold checkerboard at hij
  have hparity := decide_eq_decide.mp hij
  change FaceAdjacent i.val j.val at hadj
  unfold FaceAdjacent Nat.dist at hadj
  omega

/-- The residue for each even-even hole of the original board. The face
coordinates in the oddness criterion are one-based. -/
theorem card_boardMatching_modEq_eight (z : FaceCell p q) :
    (Nat.card {M : (boardGraph z).Subgraph // M.IsPerfectMatching} : ℤ) ≡
      (if Nat.gcd (p + 1) (q + 1) = 2 ∧ Odd (z.1.val + 1) ∧ Odd (z.2.val + 1) then
        2 * (-1 : ℤ) ^ ((p * q - 1) / 2) else 0) [ZMOD 8] := by
  have hdet₄ :
      ((4 : ℤ) • (1 : Matrix (LiveFace z) (LiveFace z) ℤ) - (puncturedGrid z).adjMatrix ℤ).det ≡
        (if Nat.gcd (p + 1) (q + 1) = 2 ∧ Odd (z.1.val + 1) ∧ Odd (z.2.val + 1) then
          (-1 : ℤ) ^ ((p * q - 1) / 2) else 0) [ZMOD 4] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    rw [ByunBipartiteDet.det_four_sub_mod_four checkerboard ((puncturedGrid z).adjMatrix ℤ)
      (SimpleGraph.isSymm_adjMatrix (puncturedGrid z)) adjMatrix_eq_zero_of_same_color,
      binaryAdj_eq_deletedMinor, card_liveFace z]
    have hcriterion := ByunDeletedMinorParity.deletedMinor_det_eq_one_iff z
    have hcases := CharTwo.natCast_cases (ZMod 2) (ByunDeletedMinor.deletedMinor z).det.val
    rw [ZMod.natCast_zmod_val] at hcases
    rcases hcases with hzero | hone
    · have hnot := mt hcriterion.mpr (fun he => zero_ne_one (hzero.symm.trans he))
      simp only [hzero, ite_eq_right hnot]
      norm_num
    · simp [hone, hcriterion.mp hone]
  refine (card_boardMatching_modEq_two_det z).trans ?_
  change Int.ModEq (2 * 4) _ _
  simpa only [mul_ite, mul_zero] using (hdet₄.mul_left' (c := 2))

end ByunBoardResidue
