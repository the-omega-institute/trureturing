/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean vector selects a unique pair of row and column sets. A rational cardinality filter and one factor per cell recover the full Hall polynomial as a sum over twice the matrix dimension in witness bits. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallThreshold

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWitness
set_option autoImplicit false

open Finset MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallRectangles KleinOctantSATHallThreshold
open scoped Classical
variable {n : ℕ}
abbrev Names (n : ℕ) := Cell n ⊕ Fin (n+n)
abbrev Poly (n : ℕ) := MvPolynomial (Names n) ℚ

noncomputable def encode (n : ℕ) : Rect n ≃ (Fin (n+n) → Bool) where
  toFun r := Fin.append (fun i => decide (i∈r.1)) (fun j => decide (j∈r.2))
  invFun e := (univ.filter fun i => e (Fin.castAdd n i), univ.filter fun j => e (Fin.natAdd n j))
  left_inv := by intro r; ext <;> simp only [mem_filter,mem_univ,true_and,Fin.append_left,Fin.append_right,decide_eq_true_eq]
  right_inv := by intro e; funext i; induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,mem_filter,mem_univ,true_and] <;> simp

private theorem row_bit (r : Rect n) (i : Fin n) :
    encode n r (Fin.castAdd n i)=decide (i∈r.1) := by simp only [encode, Equiv.coe_fn_mk, Fin.append_left]
private theorem col_bit (r : Rect n) (j : Fin n) :
    encode n r (Fin.natAdd n j)=decide (j∈r.2) := by simp only [encode, Equiv.coe_fn_mk, Fin.append_right]

noncomputable def mass (n : ℕ) : Poly n :=
  (∑ i : Fin n, X (Sum.inr (Fin.castAdd n i))) + ∑ j : Fin n, X (Sum.inr (Fin.natAdd n j))

def nodes (n : ℕ) := (range (2*n+1)).erase (n+1)

noncomputable def select (n : ℕ) : Poly n :=
  ∏ k ∈ nodes n, (mass n + C (-(k:ℚ))) * C (((n:ℚ)+1-k)⁻¹)

noncomputable def edge (p : Cell n) : Poly n :=
  1 - X (Sum.inr (Fin.castAdd n p.1)) * X (Sum.inr (Fin.natAdd n p.2)) * X (Sum.inl p)

noncomputable def summand (n : ℕ) : Poly n :=
  C ((2:ℚ)^(n+n))⁻¹ - select n * ∏ p : Cell n, edge p

private noncomputable def readBits (e : Fin (n+n) → Bool) : Poly n →ₐ[ℚ] MvPolynomial (Cell n) ℚ :=
  aeval (Sum.elim (X : Cell n → MvPolynomial (Cell n) ℚ) (fun i => if e i then 1 else 0))

private theorem read_mass (r : Rect n) :
    readBits (encode n r) (mass n) = C (r.1.card+r.2.card : ℚ) := by
  simp only [readBits, mass, map_add, map_sum, aeval_X, Sum.elim_inr, row_bit, col_bit, decide_eq_true_eq]
  simp

private theorem read_select (r : Rect n) :
    readBits (encode n r) (select n) = if Boundary r then 1 else 0 := by
  rw [select, map_prod]
  have c (q : ℚ) : readBits (encode n r) (C q) = C q := aeval_C ..
  simp only [map_mul, map_add, read_mass, c]
  by_cases b : Boundary r
  · rw [ite_eq_left b]
    apply prod_eq_one
    intro k hk
    have ne := (mem_erase.mp hk).1
    have h : (n:ℚ)+1-k≠0 := by
      intro eq
      exact ne (by exact_mod_cast (show (k:ℚ)=n+1 by linarith))
    have total : (r.1.card:ℚ)+r.2.card=n+1 := by exact_mod_cast b
    rw [←map_add, total, ←map_add, ←map_mul, ←sub_eq_add_neg, mul_inv_cancel₀ h, map_one]
  · rw [ite_eq_right b]
    have row := r.1.card_le_univ
    have col := r.2.card_le_univ
    simp only [Fintype.card_fin] at row col
    have mem : r.1.card+r.2.card ∈ nodes n :=
      mem_erase.mpr ⟨b,mem_range.mpr (by omega)⟩
    apply prod_eq_zero mem
    simp only [Nat.cast_add, ←map_add, add_neg_cancel, map_zero, zero_mul]

private theorem read_edges (r : Rect n) :
    readBits (encode n r) (∏ p : Cell n, edge p) = ∏ p ∈ cells r, (1-X p) := by
  rw [map_prod]
  have cell (p : Cell n) : readBits (encode n r) (edge p) =
      if p∈cells r then 1-X p else 1 := by
    rcases p with ⟨i,j⟩
    by_cases hi : i∈r.1 <;> by_cases hj : j∈r.2 <;> simp only [edge,readBits,map_sub,map_one,map_mul,aeval_X,Sum.elim_inl,Sum.elim_inr,row_bit,col_bit,decide_eq_true_eq,cells,mem_product] <;> simp [hi,hj]
  simp_rw [cell]
  rw [←prod_filter]
  simp

theorem exact_sum (n : ℕ) :
    polynomial (bank n n) = ∑ e : Fin (n+n) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (summand n) := by
  classical
  change _ = ∑ e, readBits e (summand n)
  have scalar : ∀ e : Fin (n+n) → Bool, readBits e (C ((2:ℚ)^(n+n))⁻¹)=C ((2:ℚ)^(n+n))⁻¹ :=
    fun e => aeval_C ..
  simp only [summand,map_sub,map_mul,scalar,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul]
  have unit : (↑(2^(n+n) : ℕ) : MvPolynomial (Cell n) ℚ)*C ((2:ℚ)^(n+n))⁻¹=1 := by
    rw [←map_natCast (C : ℚ →+* MvPolynomial (Cell n) ℚ), ←map_mul]
    simp
  rw [unit,polynomial,←(encode n).sum_comp]
  congr 1
  have full : bank n n=univ.filter Boundary := by
    ext r
    have le : radius r≤n := (min_le_left ..).trans (by simpa using r.1.card_le_univ)
    simp [bank,Boundary,le]
  rw [full,sum_filter]
  apply sum_congr rfl
  intro r _
  rw [read_select,read_edges]
  split <;> simp


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallWitness
