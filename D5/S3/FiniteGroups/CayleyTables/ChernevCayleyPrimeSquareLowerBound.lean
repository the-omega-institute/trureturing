/- GID: D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the minimum identifying filling size at prime-square orders. -/

import D5.S3.FiniteGroups.CayleyTables.ChernevCayleyOrder25
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.Sum

/-!
# Minimum identifying Cayley-table fillings at prime-square orders

The lower bound uses integer coefficient matrices for the product equations
and for each possible label collision. Nonzero rank-size minors below the
prime in absolute value give the same solution counts in the two groups of
order `p²`. A finite union bound transfers injective label assignments.

-/

set_option autoImplicit false

namespace CayleyMinorBound

open Matrix
open scoped BigOperators

variable {I J C R : Type*}

/-- The unit row at a column, with `none` denoting the zero row. -/
private def basisRow [DecidableEq C] (c : Option C) : C → ℤ :=
  fun j => if some j = c then 1 else 0

/-- A difference of two optional unit rows includes both signed singletons and zero. -/
private def IsDifferenceRow [DecidableEq C] (v : C → ℤ) : Prop :=
  ∃ a b, v = basisRow a - basisRow b

private theorem basisRow_comp [DecidableEq C] [DecidableEq J]
    (a : Option C) (f : J ↪ C) : ∃ b, basisRow a ∘ f = basisRow b := by
  by_cases h : ∃ j, some (f j) = a
  · obtain ⟨j, hj⟩ := h
    refine ⟨some j, funext fun k => ?_⟩
    simp [basisRow, ← hj, f.injective.eq_iff]
  · refine ⟨none, funext fun j => ?_⟩
    have hj : some (f j) ≠ a := fun heq => h ⟨j, heq⟩
    simp [basisRow, hj]

private theorem IsDifferenceRow.comp [DecidableEq C] [DecidableEq J] {v : C → ℤ}
    (hv : IsDifferenceRow v) (f : J ↪ C) : IsDifferenceRow (v ∘ f) := by
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨a', ha⟩ := basisRow_comp a f
  obtain ⟨b', hb⟩ := basisRow_comp b f
  exact ⟨a', b', by rw [← ha, ← hb]; rfl⟩

private theorem abs_det_le_one_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i, IsDifferenceRow (A i)) : |A.det| ≤ 1 := by
  induction n with
  | zero => simp [Matrix.det_isEmpty]
  | succ n ih =>
    by_cases hsum : ∀ i, ∑ j, A i j = 0
    -- If all row sums vanish, the all-ones vector is in the kernel.
    · have hker : A *ᵥ (fun _ => (1 : ℤ)) = 0 := by
        funext i
        simpa [Matrix.mulVec, dotProduct] using hsum i
      have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hker
        (i := (0 : Fin (n + 1))) (one_mem _)
      simp [hdet]
    -- A nonzero row sum can only come from a surviving signed singleton.
    · obtain ⟨i, hi⟩ := not_forall.mp hsum
      obtain ⟨a, b, hrow⟩ := hA i
      have hsparse : ∃ (j : Fin (n + 1)) (s : ℤ),
          |s| = 1 ∧ ∀ k, A i k = if k = j then s else 0 := by
        cases a with
        | none =>
          cases b with
          | none =>
            simp [hrow, basisRow] at hi
          | some j =>
            refine ⟨j, -1, by simp, fun k => ?_⟩
            by_cases hk : k = j <;> simp [hrow, basisRow, hk]
        | some j =>
          cases b with
          | none =>
            exact ⟨j, 1, by simp, fun k => by simp [hrow, basisRow]⟩
          | some k =>
            simp [hrow, basisRow, Finset.sum_sub_distrib] at hi
      obtain ⟨j, s, hs, hentry⟩ := hsparse
      have hentryj : A i j = s := by simpa using hentry j
      rw [Matrix.det_succ_row A i, Finset.sum_eq_single j]
      · simp only [hentryj, abs_mul, abs_neg_one_pow, hs, one_mul]
        exact ih (A.submatrix i.succAbove j.succAbove) (fun r =>
          (hA (i.succAbove r)).comp ⟨j.succAbove, j.succAbove_right_injective⟩)
      · intro k _ hk
        simp [hentry k, hk]
      · simp

/-- A square integer matrix of differences, signed singletons and zero rows has
determinant of absolute value at most one. -/
private theorem abs_det_le_one_of_difference_rows [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (hA : ∀ i, IsDifferenceRow (A i)) : |A.det| ≤ 1 := by
  let e := (Fintype.equivFin I).symm
  rw [← Matrix.det_submatrix_equiv_self e A]
  exact abs_det_le_one_fin _ (fun i => (hA (e i)).comp e.toEmbedding)

/-- If each marked row is the sum of two difference rows and all other rows are
difference rows, each marked row contributes at most a factor of two. -/
private theorem abs_det_le_two_pow_of_row_sums [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (marked : Finset I)
    (hmarked : ∀ i ∈ marked, ∃ u v, IsDifferenceRow u ∧ IsDifferenceRow v ∧ A i = u + v)
    (hother : ∀ i ∉ marked, IsDifferenceRow (A i)) : |A.det| ≤ (2 : ℤ) ^ marked.card := by
  induction marked using Finset.induction_on generalizing A with
  | empty =>
    simpa using abs_det_le_one_of_difference_rows A (fun i => hother i (by simp))
  | insert i rest hi ih =>
    obtain ⟨u, v, hu, hv, hrow⟩ := hmarked i (Finset.mem_insert_self i rest)
    have hbound (w : I → ℤ) (hw : IsDifferenceRow w) :
        |(A.updateRow i w).det| ≤ (2 : ℤ) ^ rest.card := by
      apply ih
      · intro j hj
        have hji : j ≠ i := fun h => hi (h ▸ hj)
        simpa only [Matrix.updateRow_ne hji] using
          hmarked j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · subst j
          simpa only [Matrix.updateRow_self] using hw
        · rw [Matrix.updateRow_ne hji]
          exact hother j (by simp [hji, hj])
    calc
      |A.det| = |(A.updateRow i u).det + (A.updateRow i v).det| := by
        conv_lhs =>
          rw [← Matrix.updateRow_eq_self A i, hrow, Matrix.det_updateRow_add]
      _ ≤ |(A.updateRow i u).det| + |(A.updateRow i v).det| := abs_add_le _ _
      _ ≤ (2 : ℤ) ^ rest.card + (2 : ℤ) ^ rest.card := add_le_add (hbound u hu) (hbound v hv)
      _ = (2 : ℤ) ^ (insert i rest).card := by
        rw [Finset.card_insert_of_notMem hi, pow_succ, mul_two]

/-- The roles of an addition or collision in the coefficient matrix. -/
private inductive CayleyRow (C : Type*) where
  | addition (a b c : C)
  | collision (a b : C)

/-- Membership in the marked set depends on the row's origin. -/
private def CayleyRow.isAddition : CayleyRow C → Bool
  | .addition .. => true
  | .collision .. => false

/-- The coefficient row on the full column type. -/
private def CayleyRow.coeff [DecidableEq C] : CayleyRow C → C → ℤ
  | .addition a b c => basisRow (some a) + basisRow (some b) - basisRow (some c)
  | .collision a b => basisRow (some a) - basisRow (some b)

/-- Every square submatrix of Cayley addition and collision rows has determinant
of absolute value at most two to the power of the number of selected addition rows.
The column embedding allows omissions and the roles of a row may coincide. -/
private theorem abs_det_submatrix_le_two_pow_additions [DecidableEq C]
    [Fintype I] [DecidableEq I] (rows : R → CayleyRow C) (row : I ↪ R) (col : I ↪ C) :
    |(Matrix.submatrix (fun r => (rows r).coeff) row col).det| ≤
      (2 : ℤ) ^ (Finset.univ.filter fun i => (rows (row i)).isAddition).card := by
  apply abs_det_le_two_pow_of_row_sums
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : rows (row i) with
    | collision a b => simp [h, CayleyRow.isAddition] at hi
    | addition a b c =>
      have ha : IsDifferenceRow (basisRow (some a) : C → ℤ) :=
        ⟨some a, none, by funext j; simp [basisRow]⟩
      have hbc : IsDifferenceRow (basisRow (some b) - basisRow (some c) : C → ℤ) :=
        ⟨some b, some c, rfl⟩
      refine ⟨_, _, ha.comp col, hbc.comp col, ?_⟩
      change (rows (row i)).coeff ∘ col = _
      rw [h, CayleyRow.coeff, add_sub_assoc]
      rfl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    change IsDifferenceRow ((rows (row i)).coeff ∘ col)
    cases h : rows (row i) with
    | addition a b c => simp [h, CayleyRow.isAddition] at hi
    | collision a b =>
      have hab : IsDifferenceRow (basisRow (some a) - basisRow (some b) : C → ℤ) :=
        ⟨some a, some b, rfl⟩
      exact hab.comp col

end CayleyMinorBound

namespace CayleyRankBridge

open Matrix
open scoped Ring

variable {P F S : Type*} [Fintype P] [DecidableEq P] [Fintype F]
variable {R : Type*} [CommRing R]

/-- Label assignments that satisfy every homogeneous row equation. -/
private abbrev Solutions {M N : Type*} [Fintype N] (A : Matrix M N R) :=
  {x : N → R // A *ᵥ x = 0}

/-- With a unit pivot determinant and zero Schur complement, restriction to
the free labels is an equivalence. The inverse fills the pivot labels with
`-((B⁻¹ * E) *ᵥ y)`. -/
private noncomputable def solutionsEquiv (B : Matrix P P R) (E : Matrix P F R)
    (C : Matrix S P R) (D : Matrix S F R)
    (hB : IsUnit B.det) (hD : D = C * (B⁻¹ * E)) :
    Solutions (fromBlocks B E C D) ≃ (F → R) where
  toFun x := x.val ∘ Sum.inr
  invFun y := ⟨Sum.elim (-((B⁻¹ * E) *ᵥ y)) y, by
    rw [fromBlocks_mulVec]
    funext i
    cases i with
    | inl i =>
      change (B *ᵥ (-((B⁻¹ * E) *ᵥ y)) + E *ᵥ y) i = 0
      rw [mulVec_neg, mulVec_mulVec, B.mul_nonsing_inv_cancel_left E hB, neg_add_cancel]
      rfl
    | inr i =>
      change (C *ᵥ (-((B⁻¹ * E) *ᵥ y)) + D *ᵥ y) i = 0
      rw [mulVec_neg, mulVec_mulVec, ← hD, neg_add_cancel]
      rfl⟩
  left_inv x := by
    have htop : B *ᵥ (x.val ∘ Sum.inl) + E *ᵥ (x.val ∘ Sum.inr) = 0 := by
      funext i
      simpa only [fromBlocks_mulVec, Sum.elim_inl, Pi.zero_apply] using
        congrFun x.property (Sum.inl i)
    have hpivot : x.val ∘ Sum.inl = -((B⁻¹ * E) *ᵥ (x.val ∘ Sum.inr)) := by
      have htop' := congrArg (fun z => B⁻¹ *ᵥ z) (eq_neg_of_add_eq_zero_left htop)
      simpa only [mulVec_mulVec, B.nonsing_inv_mul hB, one_mulVec, mulVec_neg] using htop'
    apply Subtype.ext
    funext i
    cases i with
    | inl i => exact (congrFun hpivot i).symm
    | inr i => rfl
  right_inv _ := rfl

/-- With a finite coefficient ring, each free label contributes one factor
of the ring's cardinality. -/
private theorem card_solutions [Fintype R] (B : Matrix P P R) (E : Matrix P F R)
    (C : Matrix S P R) (D : Matrix S F R)
    (hB : IsUnit B.det) (hD : D = C * (B⁻¹ * E)) :
    Nat.card (Solutions (fromBlocks B E C D)) = Fintype.card R ^ Fintype.card F := by
  classical
  rw [Nat.card_congr (solutionsEquiv B E C D hB hD), Nat.card_eq_fintype_card,
    Fintype.card_fun]

omit [Fintype F] in
private theorem map_certificate_iff {T : Type*} [CommRing T] (f : T →+* R)
    (B : Matrix P P T) (E : Matrix P F T) (C : Matrix S P T) (D : Matrix S F T) :
    (B.map f).det • D.map f = C.map f * ((B.map f).adjugate * E.map f) ↔
      (B.det • D).map f = (C * (B.adjugate * E)).map f := by
  have hdet : (B.map f).det = f B.det := (f.map_det B).symm
  have hscalar : (B.map f).det • D.map f = (B.det • D).map f := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, map_apply, hdet, f.map_mul]
  have hadj : B.adjugate.map f = (B.map f).adjugate := f.map_adjugate B
  rw [hscalar, Matrix.map_mul, Matrix.map_mul, hadj]

omit [Fintype F] in
/-- An identity over the source ring gives zero Schur complement after any
ring homomorphism under which the pivot determinant is a unit. -/
private theorem schur_eq_of_map_certificate {T : Type*} [CommRing T] (f : T →+* R)
    (B : Matrix P P T) (E : Matrix P F T) (C : Matrix S P T) (D : Matrix S F T)
    (hB : IsUnit (f B.det)) (hcert : B.det • D = C * (B.adjugate * E)) :
    D.map f = C.map f * ((B.map f)⁻¹ * E.map f) := by
  have hdet : IsUnit (B.map f).det := f.map_det B ▸ hB
  have hcert' := (map_certificate_iff f B E C D).mpr (congrArg (fun A => A.map f) hcert)
  calc
    D.map f = (B.map f).det⁻¹ʳ • ((B.map f).det • D.map f) := by
      rw [smul_smul, Ring.inverse_mul_cancel _ hdet, one_smul]
    _ = C.map f * ((B.map f)⁻¹ * E.map f) := by
      rw [hcert', Matrix.inv_def, Matrix.smul_mul, Matrix.mul_smul]

/-- Count solutions after mapping a block matrix through a ring homomorphism.
The certificate comes from clearing the denominator of the Schur complement. -/
private theorem card_solutions_map [Fintype R] {T : Type*} [CommRing T] (f : T →+* R)
    (B : Matrix P P T) (E : Matrix P F T) (C : Matrix S P T) (D : Matrix S F T)
    (hB : IsUnit (f B.det)) (hcert : B.det • D = C * (B.adjugate * E)) :
    Nat.card (Solutions ((fromBlocks B E C D).map f)) =
      Fintype.card R ^ Fintype.card F := by
  rw [fromBlocks_map]
  exact card_solutions _ _ _ _ (f.map_det B ▸ hB) (schur_eq_of_map_certificate f B E C D hB hcert)

/-- An integer whose absolute value is coprime to the modulus gives a unit. -/
private theorem isUnit_intCast_zmod {m : ℕ}
    (z : ℤ) (hz : z.natAbs.Coprime m) : IsUnit (z : ZMod m) := by
  have h := (ZMod.isUnit_iff_coprime _ _).mpr hz
  rcases Int.natAbs_eq z with hpos | hneg
  · have hcast : (z : ZMod m) = (z.natAbs : ZMod m) := by
      simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ZMod m)) hpos
    exact hcast.symm ▸ h
  · have hcast : (z : ZMod m) = -(z.natAbs : ZMod m) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using
        congrArg (fun a : ℤ => (a : ZMod m)) hneg
    exact hcast.symm ▸ h.neg

/-- The same integer certificate counts solutions in the cyclic and elementary
abelian groups of order `p²`. In the product ring, an integer coefficient acts
by the same scalar in both coordinates. -/
private theorem card_solutions_prime_square {p : ℕ} (hp : p.Prime)
    (B : Matrix P P ℤ) (E : Matrix P F ℤ) (C : Matrix S P ℤ) (D : Matrix S F ℤ)
    (hB : ¬ p ∣ B.det.natAbs) (hcert : B.det • D = C * (B.adjugate * E)) :
    Nat.card (Solutions ((fromBlocks B E C D).map (Int.castRingHom (ZMod (p ^ 2))))) =
        (p ^ 2) ^ Fintype.card F ∧
    Nat.card (Solutions ((fromBlocks B E C D).map (Int.castRingHom (ZMod p × ZMod p)))) =
        (p ^ 2) ^ Fintype.card F := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcop : B.det.natAbs.Coprime p := (hp.coprime_iff_not_dvd.mpr hB).symm
  have hcyc := isUnit_intCast_zmod B.det (hcop.pow_right 2)
  have hmod := isUnit_intCast_zmod B.det hcop
  have hprod : IsUnit (B.det : ZMod p × ZMod p) :=
    hmod.map ((RingHom.id (ZMod p)).prod (RingHom.id (ZMod p)))
  constructor
  · simpa only [ZMod.card] using
      card_solutions_map (Int.castRingHom (ZMod (p ^ 2))) B E C D hcyc hcert
  · simpa only [Fintype.card_prod, ZMod.card, pow_two] using
      card_solutions_map (Int.castRingHom (ZMod p × ZMod p)) B E C D hprod hcert

/-- Rank bounded by the pivot size makes each entry of the Schur complement
zero, as seen by adjoining one row and one column to the pivot. -/
private theorem schur_eq_of_rank_le {K : Type*} [Field K] [Finite S]
    (B : Matrix P P K) (E : Matrix P F K) (C : Matrix S P K) (D : Matrix S F K)
    (hB : IsUnit B.det) (hrank : (fromBlocks B E C D).rank ≤ Fintype.card P) :
    D = C * (B⁻¹ * E) := by
  let := Fintype.ofFinite S
  let : Invertible B := B.invertibleOfIsUnitDet hB
  ext i j
  let row : Unit → S := fun _ => i
  let col : Unit → F := fun _ => j
  let border := fromBlocks B (E.submatrix id col) (C.submatrix row id) (D.submatrix row col)
  have hborder : border = (fromBlocks B E C D).submatrix (Sum.map id row) (Sum.map id col) := by
    ext (i' | i') (j' | j') <;> rfl
  have hsmall : border.rank ≤ Fintype.card P :=
    hborder ▸ (rank_submatrix_le _ _ _).trans hrank
  have hzero : border.det = 0 := by
    by_contra hne
    rw [rank_of_det_ne_zero hne, Fintype.card_sum, Fintype.card_unit] at hsmall
    exact Nat.not_succ_le_self _ hsmall
  dsimp only [border] at hzero
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, det_unique (_ : Matrix Unit Unit K)] at hzero
  have hentry := (mul_eq_zero.mp hzero).resolve_left hB.ne_zero
  apply sub_eq_zero.mp
  simpa only [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.submatrix_apply,
    id_eq, row, col] using hentry

/-- The integer certificate of a block matrix follows from the rational rank
bound and a nonzero integer pivot determinant. -/
private theorem certificate_of_rational_rank [Finite S]
    (B : Matrix P P ℤ) (E : Matrix P F ℤ) (C : Matrix S P ℤ) (D : Matrix S F ℤ)
    (hB : B.det ≠ 0)
    (hrank : ((fromBlocks B E C D).map (Int.castRingHom ℚ)).rank ≤ Fintype.card P) :
    B.det • D = C * (B.adjugate * E) := by
  let f := Int.castRingHom ℚ
  change ((fromBlocks B E C D).map f).rank ≤ Fintype.card P at hrank
  rw [fromBlocks_map] at hrank
  have hB' : (B.map f).det ≠ 0 := by
    change (f.mapMatrix B).det ≠ 0
    rw [← f.map_det]
    exact fun h => hB (Rat.intCast_injective (h.trans f.map_zero.symm))
  have hunit := isUnit_iff_ne_zero.mpr hB'
  have hschur := schur_eq_of_rank_le (B.map f) (E.map f) (C.map f) (D.map f) hunit hrank
  apply Matrix.map_injective Rat.intCast_injective
  apply (map_certificate_iff f B E C D).mp
  rw [hschur, Matrix.inv_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Ring.mul_inverse_cancel _ hunit, one_smul]

/-- Given a block decomposition with a pivot of rational rank size and
determinant prime to `p`, both counts are `(p²)^(n-r)`, where `n` counts
all columns and `r` counts the pivot columns. -/
private theorem card_solutions_prime_square_of_rational_rank [Finite S] {p : ℕ} (hp : p.Prime)
    (B : Matrix P P ℤ) (E : Matrix P F ℤ) (C : Matrix S P ℤ) (D : Matrix S F ℤ)
    (hB : ¬ p ∣ B.det.natAbs)
    (hrank : ((fromBlocks B E C D).map (Int.castRingHom ℚ)).rank ≤ Fintype.card P) :
    Nat.card (Solutions ((fromBlocks B E C D).map (Int.castRingHom (ZMod (p ^ 2))))) =
        (p ^ 2) ^ (Fintype.card (P ⊕ F) - Fintype.card P) ∧
    Nat.card (Solutions ((fromBlocks B E C D).map (Int.castRingHom (ZMod p × ZMod p)))) =
        (p ^ 2) ^ (Fintype.card (P ⊕ F) - Fintype.card P) := by
  have hne : B.det ≠ 0 := fun h => hB (by simp [h])
  simpa only [Fintype.card_sum, Nat.add_sub_cancel_left] using
    card_solutions_prime_square hp B E C D hB (certificate_of_rational_rank B E C D hne hrank)

section RankPivot

variable {M N : Type*} [Fintype N]

/-- The rank over the rationals of an integer matrix. -/
private noncomputable def rationalRank (A : Matrix M N ℤ) : ℕ :=
  (A.map (Int.castRingHom ℚ)).rank

/-- A rank-size nonsingular square minor, with its row and column indices
in the original matrix. -/
private structure RationalRankPivot (A : Matrix M N ℤ) where
  rows : Fin (rationalRank A) ↪ M
  cols : Fin (rationalRank A) ↪ N
  det_ne_zero : (A.submatrix rows cols).det ≠ 0

/-- A basis picked from the rows preserves rank. Picking a basis from the
columns of that restriction gives a square matrix with independent columns. -/
private theorem exists_rank_minor {K : Type*} [Field K] [Finite M] (A : Matrix M N K) :
    ∃ (rows : Fin A.rank ↪ M) (cols : Fin A.rank ↪ N),
      (A.submatrix rows cols).det ≠ 0 := by
  classical
  let := Fintype.ofFinite M
  obtain ⟨I, row, hrow, hrowSpan, hrowIndep⟩ := exists_linearIndependent' K A.row
  let : Fintype I := Fintype.ofInjective row hrow
  have hrows : Fintype.card I = A.rank := by
    rw [A.rank_eq_finrank_span_row, ← hrowSpan, finrank_span_eq_card hrowIndep]
  let rowIndex : Fin A.rank ≃ I := (Fintype.equivFinOfCardEq hrows).symm
  let rows : Fin A.rank ↪ M := ⟨row ∘ rowIndex, hrow.comp rowIndex.injective⟩
  let B := A.submatrix rows id
  have hB : B.rank = A.rank := by
    have h : LinearIndependent K B.row := hrowIndep.comp rowIndex rowIndex.injective
    simpa only [Fintype.card_fin] using h.rank_matrix
  obtain ⟨J, col, hcol, hcolSpan, hcolIndep⟩ := exists_linearIndependent' K B.col
  let : Fintype J := Fintype.ofInjective col hcol
  have hcols : Fintype.card J = A.rank := by
    rw [← hB, B.rank_eq_finrank_span_cols, ← hcolSpan, finrank_span_eq_card hcolIndep]
  let colIndex : Fin A.rank ≃ J := (Fintype.equivFinOfCardEq hcols).symm
  let cols : Fin A.rank ↪ N := ⟨col ∘ colIndex, hcol.comp colIndex.injective⟩
  have h : LinearIndependent K (A.submatrix rows cols).col :=
    hcolIndep.comp colIndex colIndex.injective
  exact ⟨rows, cols,
    ((isUnit_iff_isUnit_det _).mp (linearIndependent_col_iff_isUnit.mp h)).ne_zero⟩

/-- Every integer matrix has a nonsingular minor of size its rational rank.
The empty minor covers the case of rank zero. -/
private theorem exists_rationalRankPivot [Finite M] (A : Matrix M N ℤ) :
    Nonempty (RationalRankPivot A) := by
  let f := Int.castRingHom ℚ
  obtain ⟨rows, cols, hdet⟩ := exists_rank_minor (A.map f)
  refine ⟨⟨rows, cols, fun hzero => hdet ?_⟩⟩
  change (f.mapMatrix (A.submatrix rows cols)).det = 0
  exact (f.map_det _).symm.trans (congrArg f hzero |>.trans f.map_zero)

namespace RationalRankPivot

variable {A : Matrix M N ℤ} (pivot : RationalRankPivot A)

/-- Map the pivot indices followed by the remaining rows to the original rows. -/
private noncomputable def rowEquiv :
    (Fin (rationalRank A) ⊕ {i : M // i ∉ Set.range pivot.rows}) ≃ M := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective pivot.rows pivot.rows.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range pivot.rows))

/-- Map the pivot indices followed by the free columns to the original columns. -/
private noncomputable def colEquiv :
    (Fin (rationalRank A) ⊕ {j : N // j ∉ Set.range pivot.cols}) ≃ N := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective pivot.cols pivot.cols.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range pivot.cols))

/-- The original matrix with its pivot rows and columns placed first. -/
private noncomputable def blockMatrix :
    Matrix (Fin (rationalRank A) ⊕ {i : M // i ∉ Set.range pivot.rows})
      (Fin (rationalRank A) ⊕ {j : N // j ∉ Set.range pivot.cols}) ℤ :=
  A.submatrix pivot.rowEquiv pivot.colEquiv

@[simp] private theorem blockMatrix_toBlocks₁₁ :
    pivot.blockMatrix.toBlocks₁₁ = A.submatrix pivot.rows pivot.cols := rfl

/-- The selected minor is prime to `p` when an independent bound on the
absolute determinant lies strictly below `p`. -/
private theorem det_coprime_of_natAbs_le {p bound : ℕ} (hp : p.Prime)
    (hbound : (A.submatrix pivot.rows pivot.cols).det.natAbs ≤ bound) (hlt : bound < p) :
    (A.submatrix pivot.rows pivot.cols).det.natAbs.Coprime p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  exact fun hd => (Nat.not_le_of_gt (hbound.trans_lt hlt))
    (Nat.le_of_dvd (Int.natAbs_pos.mpr pivot.det_ne_zero) hd)

private def solutionsSubmatrixEquiv {M' N' : Type*} [Fintype N'] (T : Matrix M N R)
    (rows : M' ≃ M) (cols : N' ≃ N) :
    Solutions (T.submatrix rows cols) ≃ Solutions T where
  toFun x := ⟨x.val ∘ cols.symm, by
    funext i
    simpa only [Matrix.submatrix_mulVec_equiv, Function.comp_apply, rows.apply_symm_apply,
      Pi.zero_apply]
      using congrFun x.property (rows.symm i)⟩
  invFun x := ⟨x.val ∘ cols, by
    rw [Matrix.submatrix_mulVec_equiv]
    ext i
    simp [Function.comp_def, congrFun x.property]⟩
  left_inv x := Subtype.ext (by funext j; simp [Function.comp_def])
  right_inv x := Subtype.ext (by funext j; simp [Function.comp_def])

/-- The two prime-square solution counts in the original coordinates, given
an independent bound on the selected minor's absolute determinant. -/
private theorem card_solutions_prime_square_of_det_bound [Finite M] {p bound : ℕ} (hp : p.Prime)
    (hbound : (A.submatrix pivot.rows pivot.cols).det.natAbs ≤ bound) (hlt : bound < p) :
    Nat.card (Solutions (A.map (Int.castRingHom (ZMod (p ^ 2))))) =
        (p ^ 2) ^ (Fintype.card N - rationalRank A) ∧
    Nat.card (Solutions (A.map (Int.castRingHom (ZMod p × ZMod p)))) =
        (p ^ 2) ^ (Fintype.card N - rationalRank A) := by
  classical
  let T := pivot.blockMatrix
  have hdecomp := fromBlocks_toBlocks T
  have hdet : ¬ p ∣ T.toBlocks₁₁.det.natAbs := by
    change ¬ p ∣ pivot.blockMatrix.toBlocks₁₁.det.natAbs
    rw [pivot.blockMatrix_toBlocks₁₁]
    exact hp.coprime_iff_not_dvd.mp (pivot.det_coprime_of_natAbs_le hp hbound hlt).symm
  have hrank : (T.map (Int.castRingHom ℚ)).rank ≤ Fintype.card (Fin (rationalRank A)) := by
    rw [Fintype.card_fin]
    exact ((A.map (Int.castRingHom ℚ)).rank_submatrix pivot.rowEquiv pivot.colEquiv).le
  obtain ⟨hcyc, hprod⟩ :=
    card_solutions_prime_square_of_rational_rank hp
      T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂
      hdet (hdecomp.symm ▸ hrank)
  have hcard := Fintype.card_congr pivot.colEquiv
  have htransport {V : Type} [CommRing V] (f : ℤ →+* V) :
      Nat.card (Solutions (A.map f)) = Nat.card (Solutions (T.map f)) :=
    Nat.card_congr (solutionsSubmatrixEquiv (A.map f) pivot.rowEquiv pivot.colEquiv).symm
  rw [hdecomp, hcard, Fintype.card_fin] at hcyc hprod
  exact ⟨(htransport _).trans hcyc, (htransport _).trans hprod⟩

end RationalRankPivot

end RankPivot

end CayleyRankBridge

namespace CayleyCollisionTransfer

open scoped BigOperators

/-- An avoiding witness rules out the full-size case for every collision in
both families. If the number of collision indices is less than the factor,
the union of the remaining collision sets leaves a witness in the second family. -/
private theorem transfer_avoiding {A B I : Type*} [Finite A] [Finite B] [Fintype I]
    (badA : I → Set A) (badB : I → Set B) {total factor : ℕ}
    (cardA : Nat.card A = total) (cardB : Nat.card B = total)
    (collisionCounts : ∀ i,
      ((badA i).ncard = total ∧ (badB i).ncard = total) ∨
      ((badA i).ncard = total / factor ∧ (badB i).ncard = total / factor))
    (fewer : Fintype.card I < factor) (avoids : ∃ a : A, ∀ i, a ∉ badA i) :
    (∀ i, (badA i).ncard < total ∧ (badB i).ncard < total) ∧
      ∃ b : B, ∀ i, b ∉ badB i := by
  obtain ⟨a, ha⟩ := avoids
  have totalPos : 0 < total := cardA ▸ Nat.card_pos_iff.mpr ⟨⟨a⟩, inferInstance⟩
  have strictA (i : I) : (badA i).ncard < total := by
    rw [← cardA]
    exact Set.ncard_lt_card (Set.ne_univ_iff_exists_notMem _ |>.2 ⟨a, ha i⟩)
  have reduced (i : I) :
      (badB i).ncard = total / factor ∧ (badB i).ncard < total := by
    rcases collisionCounts i with full | small
    · exact ((strictA i).ne full.1).elim
    · exact ⟨small.2, by simpa only [small.1, small.2] using strictA i⟩
  have budget : Fintype.card I * (total / factor) < total := by
    by_cases h : total / factor = 0
    · simpa [h] using totalPos
    · exact (Nat.mul_lt_mul_of_pos_right fewer (Nat.pos_of_ne_zero h)).trans_le
        (Nat.mul_div_le total factor)
  have unionCard : (⋃ i, badB i).ncard < total := calc
    _ ≤ ∑ i, (badB i).ncard := Set.ncard_iUnion_le_of_fintype badB
    _ = Fintype.card I * (total / factor) := by
      rw [← Finset.card_univ]
      exact Finset.sum_const_nat (fun i _ => (reduced i).1)
    _ < total := budget
  have properUnion : (⋃ i, badB i) ≠ Set.univ := by
    intro cover
    rw [cover, Set.ncard_univ, cardB] at unionCard
    exact (lt_irrefl _) unionCard
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp properUnion
  exact ⟨fun i => ⟨strictA i, (reduced i).2⟩,
    b, fun i hi => hb (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- An unordered pair of distinct labels. -/
private abbrev DistinctPair (L : Type*) := {pair : Sym2 L // ¬pair.IsDiag}

/-- Candidates assigning the same value to the two labels of a distinct pair. -/
private def collision {A L V : Type*} (eval : A → L → V) (pair : DistinctPair L) : Set A :=
  {a | (pair.val.map (eval a)).IsDiag}

private theorem avoids_collisions_iff_injective {A L V : Type*} (eval : A → L → V) (a : A) :
    (∀ pair : DistinctPair L, a ∉ collision eval pair) ↔ Function.Injective (eval a) := by
  constructor
  · intro ha u v huv
    by_contra hne
    exact ha ⟨s(u, v), (Sym2.mk_isDiag_iff).not.mpr hne⟩ (Sym2.mk_isDiag_iff.mpr huv)
  · intro ha pair
    exact fun h => pair.property (Sym2.isDiag_map ha |>.mp h)

/-- Fewer than `factor` distinct unordered label pairs suffice for transferring
injective realizability in either direction. Their exact number is
`(Fintype.card L).choose 2`. -/
private theorem exists_injective_iff_of_collision_counts {A B L V W : Type*}
    [Finite A] [Finite B] [Fintype L]
    (evalA : A → L → V) (evalB : B → L → W) {total factor : ℕ}
    (cardA : Nat.card A = total) (cardB : Nat.card B = total)
    (collisionCounts : ∀ pair : DistinctPair L,
      ((collision evalA pair).ncard = total ∧ (collision evalB pair).ncard = total) ∨
      ((collision evalA pair).ncard = total / factor ∧
        (collision evalB pair).ncard = total / factor))
    (fewer : (Fintype.card L).choose 2 < factor) :
    (∃ a : A, Function.Injective (evalA a)) ↔ ∃ b : B, Function.Injective (evalB b) := by
  classical
  have pairCount : Fintype.card (DistinctPair L) < factor :=
    by simpa only [Sym2.card_subtype_not_diag] using fewer
  simp only [← avoids_collisions_iff_injective]
  exact ⟨fun h => (transfer_avoiding _ _ cardA cardB collisionCounts pairCount h).2,
    fun h => (transfer_avoiding _ _ cardB cardA
      (fun pair => by simpa only [and_comm] using collisionCounts pair) pairCount h).2⟩

end CayleyCollisionTransfer

namespace CayleySmallMatrix

open Matrix CayleyMinorBound CayleyRankBridge CayleyCollisionTransfer
open scoped BigOperators Matrix

variable {L M : Type*} [Fintype L] [DecidableEq L] [Fintype M]
variable {R : Type*} [CommRing R]

/-- The addition equations of a family of cells, including repeated label roles. -/
private def Satisfies (cells : M → L × L × L) (x : L → R) : Prop :=
  ∀ i, x (cells i).1 + x (cells i).2.1 = x (cells i).2.2

private def additionRows (cells : M → L × L × L) (i : M) : CayleyRow L :=
  .addition (cells i).1 (cells i).2.1 (cells i).2.2

private def withCollision (cells : M → L × L × L) (u v : L) :
    Option M → CayleyRow L
  | none => .collision u v
  | some i => additionRows cells i

private def coeffMatrix {I : Type*} (rows : I → CayleyRow L) : Matrix I L ℤ :=
  fun i => (rows i).coeff

private theorem basis_sum (a : L) (x : L → R) :
    (∑ j, (basisRow (some a) j : R) * x j) = x a := by
  simp [basisRow, apply_ite (Int.cast : ℤ → R)]

private theorem row_vanishes (row : CayleyRow L) (x : L → R) :
    (∑ j, (row.coeff j : R) * x j) = 0 ↔
      match row with
      | .addition a b c => x a + x b = x c
      | .collision a b => x a = x b := by
  cases row <;>
    simp only [CayleyRow.coeff, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub,
      add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, basis_sum,
      sub_eq_zero]

omit [Fintype M] in
private theorem base_iff (cells : M → L × L × L) (x : L → R) :
    (coeffMatrix (additionRows cells)).map (Int.castRingHom R) *ᵥ x = 0 ↔
      Satisfies cells x := by
  rw [funext_iff]
  exact forall_congr' fun i => row_vanishes (additionRows cells i) x

omit [Fintype M] in
private theorem augmented_iff (cells : M → L × L × L) (u v : L) (x : L → R) :
    (coeffMatrix (withCollision cells u v)).map (Int.castRingHom R) *ᵥ x = 0 ↔
      ((coeffMatrix (additionRows cells)).map (Int.castRingHom R) *ᵥ x = 0 ∧ x u = x v) := by
  rw [base_iff, funext_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · exact (row_vanishes (withCollision cells u v (some i)) x).mp (h (some i))
    · exact (row_vanishes (withCollision cells u v none) x).mp (h none)
  · rintro ⟨h, huv⟩ (i | i)
    · exact (row_vanishes (withCollision cells u v none) x).mpr huv
    · exact (row_vanishes (withCollision cells u v (some i)) x).mpr (h i)

omit [Fintype M] in
private theorem rank_withCollision [Finite M] (cells : M → L × L × L) (u v : L) :
    rationalRank (coeffMatrix (additionRows cells)) ≤
        rationalRank (coeffMatrix (withCollision cells u v)) ∧
      rationalRank (coeffMatrix (withCollision cells u v)) ≤
        rationalRank (coeffMatrix (additionRows cells)) + 1 := by
  classical
  let A := (coeffMatrix (additionRows cells)).map (Int.castRingHom ℚ)
  let T := (coeffMatrix (withCollision cells u v)).map (Int.castRingHom ℚ)
  change A.rank ≤ T.rank ∧ T.rank ≤ A.rank + 1
  have hrange : Set.range T.row = insert (T.row none) (Set.range A.row) := by
    ext w
    constructor
    · rintro ⟨_ | i, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  constructor
  · exact T.rank_submatrix_le some id
  · rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hrange,
      Submodule.span_insert, sup_comm]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
    exact (finrank_span_le_card ({T.row none} : Set (L → ℚ))).trans (by simp)

private theorem card_solutions {I : Type*} [Finite I] (rows : I → CayleyRow L)
    {p k : ℕ} (hp : p.Prime) (hprime : 2 ^ k < p)
    (hrows : ∀ (r : Fin (rationalRank (coeffMatrix rows)) ↪ I),
      (Finset.univ.filter fun i => (rows (r i)).isAddition).card ≤ k) :
    Nat.card (Solutions ((coeffMatrix rows).map (Int.castRingHom (ZMod (p ^ 2))))) =
        (p ^ 2) ^ (Fintype.card L - rationalRank (coeffMatrix rows)) ∧
    Nat.card (Solutions ((coeffMatrix rows).map (Int.castRingHom (ZMod p × ZMod p)))) =
        (p ^ 2) ^ (Fintype.card L - rationalRank (coeffMatrix rows)) := by
  classical
  obtain ⟨pivot⟩ := exists_rationalRankPivot (coeffMatrix rows)
  apply pivot.card_solutions_prime_square_of_det_bound hp _ hprime
  have hminor := (abs_det_submatrix_le_two_pow_additions rows pivot.rows pivot.cols).trans
    (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (hrows pivot.rows))
  have hcast : (((coeffMatrix rows).submatrix pivot.rows pivot.cols).det.natAbs : ℤ) ≤
      ((2 ^ k : ℕ) : ℤ) := by
    rw [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
    exact hminor
  exact_mod_cast hcast

private theorem augmented_addition_bound (cells : M → L × L × L) (u v : L)
    (r : Fin (rationalRank (coeffMatrix (withCollision cells u v))) ↪ Option M) :
    (Finset.univ.filter fun i => (withCollision cells u v (r i)).isAddition).card
      ≤ Fintype.card M := by
  classical
  let chosen := Finset.univ.filter fun i => (withCollision cells u v (r i)).isAddition
  have hsubset : chosen.map r ⊆ Finset.univ.map (Function.Embedding.some : M ↪ Option M) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have ha := (Finset.mem_filter.mp hi).2
    cases h : r i with
    | none => simp [h, withCollision, CayleyRow.isAddition] at ha
    | some a => exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  simpa only [Finset.card_map, Finset.card_univ] using Finset.card_le_card hsubset

private def collisionEquiv (cells : M → L × L × L) (u v : L) (hne : u ≠ v) :
    (CayleyCollisionTransfer.collision
      (fun x : Solutions ((coeffMatrix (additionRows cells)).map (Int.castRingHom R)) => x.val)
        ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr hne⟩) ≃
      Solutions ((coeffMatrix (withCollision cells u v)).map (Int.castRingHom R)) := by
  classical
  exact
    { toFun := fun x => ⟨x.val.val, (augmented_iff cells u v x.val.val).mpr
        ⟨x.val.property, Sym2.mk_isDiag_iff.mp x.property⟩⟩
      invFun := fun x => by
        have h := (augmented_iff cells u v x.val).mp x.property
        exact ⟨⟨x.val, h.1⟩, Sym2.mk_isDiag_iff.mpr h.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

omit [DecidableEq L] in
/-- An injective assignment solving the addition equations in one prime-square model
exists in the other, provided the minor and collision bounds hold. -/
private theorem injective_satisfies_iff (cells : M → L × L × L) {p : ℕ}
    (hp : p.Prime) (hprime : 2 ^ Fintype.card M < p)
    (hpairs : (Fintype.card L).choose 2 < p ^ 2) :
    (∃ x : L → ZMod (p ^ 2), Function.Injective x ∧ Satisfies cells x) ↔
      ∃ x : L → ZMod p × ZMod p, Function.Injective x ∧ Satisfies cells x := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let A := coeffMatrix (additionRows cells)
  let C := Solutions (A.map (Int.castRingHom (ZMod (p ^ 2))))
  let E := Solutions (A.map (Int.castRingHom (ZMod p × ZMod p)))
  let : Fintype C := Fintype.ofFinite C
  let : Fintype E := Fintype.ofFinite E
  let total := (p ^ 2) ^ (Fintype.card L - rationalRank A)
  obtain ⟨hC, hE⟩ := card_solutions (additionRows cells) hp hprime fun r =>
    (Finset.card_filter_le _ _).trans (Fintype.card_le_of_injective r r.injective)
  have htransfer := exists_injective_iff_of_collision_counts
    (fun x : C => x.val) (fun x : E => x.val) (total := total) hC hE (by
      rintro ⟨pair, hpair⟩
      induction pair using Sym2.inductionOn with
      | _ u v =>
        have hne := Sym2.mk_isDiag_iff.not.mp hpair
        let T := coeffMatrix (withCollision cells u v)
        obtain ⟨countC, countE⟩ :=
          card_solutions (withCollision cells u v) hp hprime
            (augmented_addition_bound cells u v)
        have badC : (collision (fun x : C => x.val) ⟨s(u, v), hpair⟩).ncard =
            (p ^ 2) ^ (Fintype.card L - rationalRank T) :=
          (Nat.card_congr (collisionEquiv cells u v hne)).trans countC
        have badE : (collision (fun x : E => x.val) ⟨s(u, v), hpair⟩).ncard =
            (p ^ 2) ^ (Fintype.card L - rationalRank T) :=
          (Nat.card_congr (collisionEquiv cells u v hne)).trans countE
        obtain ⟨hlo, hhi⟩ := rank_withCollision cells u v
        change rationalRank A ≤ rationalRank T at hlo
        change rationalRank T ≤ rationalRank A + 1 at hhi
        by_cases heq : rationalRank T = rationalRank A
        · exact Or.inl ⟨badC.trans (by simp [heq, total]), badE.trans (by simp [heq, total])⟩
        · have hstep : rationalRank T = rationalRank A + 1 := by omega
          have hwidth : rationalRank T ≤ Fintype.card L :=
            (T.map (Int.castRingHom ℚ)).rank_le_card_width
          have hexp : Fintype.card L - rationalRank A =
              (Fintype.card L - rationalRank T) + 1 := by omega
          have hdiv : (p ^ 2) ^ (Fintype.card L - rationalRank T) = total / p ^ 2 := by
            dsimp only [total]
            rw [hexp, pow_succ (p ^ 2), Nat.mul_div_cancel _ (pow_pos hp.pos _)]
          exact Or.inr ⟨badC.trans hdiv, badE.trans hdiv⟩) hpairs
  have unpack {V : Type} [CommRing V] :
      (∃ x : Solutions (A.map (Int.castRingHom V)), Function.Injective x.val) ↔
        ∃ x : L → V, Function.Injective x ∧ Satisfies cells x := by
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, hx, (base_iff cells x.val).mp x.property⟩,
      fun ⟨x, hx, he⟩ => ⟨⟨x, (base_iff cells x).mpr he⟩, hx⟩⟩
  exact unpack.symm.trans (htransfer.trans unpack)

end CayleySmallMatrix

namespace ChernevCayley

private theorem elementary_equiv {p : ℕ} [Fact p.Prime] (A : Type)
    [AddCommGroup A] [Module (ZMod p) A] [Finite A] (hA : Nat.card A = p ^ 2) :
    Nonempty (A ≃+ (ZMod p × ZMod p)) := by
  have hcount : Nat.card A = Nat.card (ZMod p) ^ Module.finrank (ZMod p) A :=
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := A)
  rw [hA, Nat.card_zmod] at hcount
  have hdim : Module.finrank (ZMod p) A = 2 :=
    (Nat.pow_right_injective (Fact.out : p.Prime).one_lt) hcount.symm
  let b := Module.finBasisOfFinrankEq (ZMod p) A hdim
  exact ⟨b.equivFun.toAddEquiv.trans (LinearEquiv.finTwoArrow (ZMod p) (ZMod p)).toAddEquiv⟩

/-- The two possible isomorphism types of a group of prime-square order. -/
private theorem prime_square_mulEquiv_cases {p : ℕ} (hp : p.Prime) {G : Type} [Group G]
    (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero 2 hp.ne_zero)
  by_cases hcyc : IsCyclic G
  · exact Or.inl ⟨(zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hG).toAddEquiv)⟩
  · right
    let commGroup : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq (p := p) hG
    have hpow (x : G) : x ^ p = 1 := by
      have hdvd : orderOf x ∣ p ^ 2 := hG ▸ orderOf_dvd_natCard x
      obtain ⟨k, hk, horder⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hk' : k ≤ 1 := by
        by_contra! hgt
        have htwo : k = 2 := by omega
        exact hcyc (isCyclic_of_orderOf_eq_card x (by rw [horder, htwo, hG]))
      exact orderOf_dvd_iff_pow_eq_one.mp
        (by rw [horder]; simpa using pow_dvd_pow p hk')
    let addGroup : AddCommGroup (Additive G) := inferInstance
    let scalar : Module (ZMod p) (Additive G) :=
      @AddCommGroup.zmodModule p (Additive G) addGroup (fun x => hpow x.toMul)
    let finite : Finite (Additive G) := Finite.of_equiv G Additive.ofMul
    obtain ⟨e⟩ := @elementary_equiv p ⟨hp⟩ (Additive G) addGroup scalar finite
      ((Nat.card_congr Additive.toMul).trans hG)
    exact ⟨e.toMultiplicative⟩

private def usedLabels {n : ℕ} (P : Filling n) : Finset (Label n) :=
  P.cells.image Prod.fst ∪ P.cells.image (fun c => c.2.1) ∪ P.cells.image (fun c => c.2.2)

private theorem usedLabels_card {n : ℕ} (P : Filling n) :
    (usedLabels P).card ≤ 3 * P.cells.card := by
  have h₁ : (P.cells.image Prod.fst).card ≤ P.cells.card := Finset.card_image_le
  have h₂ : (P.cells.image (fun c => c.2.1)).card ≤ P.cells.card := Finset.card_image_le
  have h₃ : (P.cells.image (fun c => c.2.2)).card ≤ P.cells.card := Finset.card_image_le
  have h₄ := Finset.card_union_le (P.cells.image Prod.fst) (P.cells.image (fun c => c.2.1))
  have h₅ := Finset.card_union_le
    (P.cells.image Prod.fst ∪ P.cells.image (fun c => c.2.1))
    (P.cells.image (fun c => c.2.2))
  unfold usedLabels
  omega

private def usedCells {n : ℕ} (P : Filling n) (c : P.cells) :
    usedLabels P × usedLabels P × usedLabels P :=
  (⟨c.val.1, Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ c.property))⟩,
    ⟨c.val.2.1, Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ c.property))⟩,
    ⟨c.val.2.2, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ c.property)⟩)

private theorem realizes_iff_usedLabels {n : ℕ} (P : Filling n)
    {R : Type} [CommRing R] [Fintype R] (hR : Fintype.card R = n) :
    Realizes P (Multiplicative R) ↔
      ∃ x : usedLabels P → R,
        Function.Injective x ∧ CayleySmallMatrix.Satisfies (usedCells P) x := by
  classical
  constructor
  · rintro ⟨e, he⟩
    exact ⟨fun i => (e i.val).toAdd, Multiplicative.toAdd.injective.comp
      (e.injective.comp Subtype.val_injective), fun c => he c.val c.property⟩
  · rintro ⟨x, hx, hcell⟩
    let f (i : Label n) : R := if h : i ∈ usedLabels P then x ⟨i, h⟩ else 0
    have hf (i : usedLabels P) : f i.val = x i := dite_eq_left i.property
    have hinj : Set.InjOn f (usedLabels P : Set (Label n)) := by
      intro i hi j hj hij
      exact congrArg Subtype.val (hx ((hf ⟨i, hi⟩).symm.trans (hij.trans (hf ⟨j, hj⟩))))
    obtain ⟨e, he⟩ := Finset.exists_equiv_extend_of_card_eq (t := Finset.univ)
      (by simp [hR] : Fintype.card (Label n) = (Finset.univ : Finset R).card)
      (Finset.subset_univ ((usedLabels P).image f)) hinj
    let eR := e.trans (Equiv.subtypeUnivEquiv fun i : R => Finset.mem_univ i)
    have hused (i : usedLabels P) : eR i.val = x i :=
      (he i.val i.property).trans (hf i)
    refine ⟨eR.trans Multiplicative.ofAdd, fun c hc => ?_⟩
    let u := usedCells P ⟨c, hc⟩
    change eR u.1.val + eR u.2.1.val = eR u.2.2.val
    rw [hused, hused, hused]
    exact hcell ⟨c, hc⟩

private theorem realizes_map {n : ℕ} {P : Filling n} {G H : Type} [Group G] [Group H]
    (e : G ≃* H) : Realizes P G → Realizes P H := by
  rintro ⟨f, hf⟩
  exact ⟨f.trans e.toEquiv, fun c hc => (e.map_mul _ _).symm.trans (congrArg e (hf c hc))⟩

/-- A realizable filling has both prime-square types of completion under the
minor and label-pair bounds for its cell count. -/
private theorem at_most_k_realizes_both_prime_sq {p k : ℕ} (hp : p.Prime)
    (hminor : 2 ^ k < p) (hpairs : (3 * k).choose 2 < p ^ 2)
    (P : Filling (p ^ 2)) (hsize : P.cells.card ≤ k)
    {G : Type} [Group G] (h : Realizes P G) :
    Realizes P (Multiplicative (ZMod (p ^ 2))) ∧
      Realizes P (Multiplicative (ZMod p × ZMod p)) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hminor' : 2 ^ Fintype.card P.cells < p :=
    (pow_le_pow_right₀ (by decide) (by simpa using hsize)).trans_lt hminor
  have hlabels : Fintype.card (usedLabels P) ≤ 3 * k := by
    rw [Fintype.card_coe]
    exact (usedLabels_card P).trans (Nat.mul_le_mul_left 3 hsize)
  have hpairs' := (Nat.choose_le_choose 2 hlabels).trans_lt hpairs
  have htransfer := CayleySmallMatrix.injective_satisfies_iff (usedCells P) hp hminor' hpairs'
  have hcyclic := realizes_iff_usedLabels (R := ZMod (p ^ 2)) P (ZMod.card _)
  have helem := realizes_iff_usedLabels (R := ZMod p × ZMod p) P (by simp [pow_two])
  have hiff := hcyclic.trans (htransfer.trans helem.symm)
  have hcard : Nat.card G = p ^ 2 := by
    obtain ⟨e, _⟩ := h
    simpa using (Nat.card_congr e).symm
  rcases prime_square_mulEquiv_cases hp hcard with hC | hE
  · obtain ⟨e⟩ := hC
    have hC := realizes_map e h
    exact ⟨hC, hiff.mp hC⟩
  · obtain ⟨e⟩ := hE
    have hE := realizes_map e h
    exact ⟨hiff.mpr hE, hE⟩

/-- At most `k` cells cannot identify a group under the transfer bounds. -/
private theorem at_most_k_does_not_identify_prime_sq {p k : ℕ} (hp : p.Prime)
    (hminor : 2 ^ k < p) (hpairs : (3 * k).choose 2 < p ^ 2)
    (P : Filling (p ^ 2)) (hsize : P.cells.card ≤ k) : ¬ Identifies P := by
  rintro ⟨⟨G, _, hG⟩, hIso⟩
  obtain ⟨hC, hE⟩ := at_most_k_realizes_both_prime_sq hp hminor hpairs P hsize hG
  obtain ⟨e⟩ := hIso _ _ hC hE
  have hexponent := AddMonoid.exponent_eq_of_addEquiv e.toAdditive
  have heq : p ^ 2 = p := by simpa [AddMonoid.exponent_prod] using hexponent
  have hlt : p < p ^ 2 := by
    simpa only [pow_one] using pow_lt_pow_right₀ hp.one_lt (show 1 < 2 by decide)
  exact hlt.ne heq.symm

private theorem exists_identifying_filling {n : ℕ} {G : Type} [Group G]
    (e : Label n ≃ G) : ∃ P : Filling n, Identifies P := by
  classical
  let table : Filling n :=
    { cells := Finset.univ.filter fun c => e c.1 * e c.2.1 = e c.2.2
      functional := fun h₁ h₂ => e.injective
        ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2) }
  have realizeG : Realizes table G :=
    ⟨e, fun _ hc => (Finset.mem_filter.mp hc).2⟩
  refine ⟨table, ⟨G, inferInstance, realizeG⟩, ?_⟩
  intro A B _ _ hA hB
  have fromG {H : Type} [Group H] : Realizes table H → Nonempty (G ≃* H) := by
    rintro ⟨f, hf⟩
    refine ⟨{ toEquiv := e.symm.trans f, map_mul' := fun x y => ?_ }⟩
    have hcell : (e.symm x, e.symm y, e.symm (x * y)) ∈ table.cells := by
      change _ ∈ Finset.univ.filter _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    exact (hf _ hcell).symm
  obtain ⟨gA⟩ := fromG hA
  obtain ⟨gB⟩ := fromG hB
  exact ⟨gA.symm.trans gB⟩

/-- Under the transfer bounds, identifying a group of order `p²` takes at least `k + 1` cells. -/
theorem succ_le_a_prime_sq {p k : ℕ} (hp : p.Prime)
    (hminor : 2 ^ k < p) (hpairs : (3 * k).choose 2 < p ^ 2) :
    k + 1 ≤ a (p ^ 2) := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨P, hP⟩ := exists_identifying_filling
    ((ZMod.finEquiv (p ^ 2)).toEquiv.trans Multiplicative.ofAdd)
  let sizes : Set ℕ :=
    {k | ∃ Q : Filling (p ^ 2), Identifies Q ∧ Q.cells.card = k}
  have hn : sizes.Nonempty := ⟨P.cells.card, P, hP, rfl⟩
  change k + 1 ≤ sInf sizes
  obtain ⟨Q, hQ, hcard⟩ := Nat.sInf_mem hn
  by_contra! hlt
  exact at_most_k_does_not_identify_prime_sq hp hminor hpairs Q (by omega) hQ

end ChernevCayley
