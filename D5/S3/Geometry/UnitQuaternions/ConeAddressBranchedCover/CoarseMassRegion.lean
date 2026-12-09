/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CoarseMassRegion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=none
   digest: The three side totals of the six-cell density reading have an exact quadratic feasible region. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
import D5.S3.Quantum.AURICOmega.RetainedChildReadout.GramFactors
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion

open D5.S3.Geometry.UnitQuaternions.ConeAddressCommutants (Address Corner)
open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open D5.S3.Quantum.AURICOmega.RetainedChildReadout
open Matrix
open scoped BigOperators ComplexOrder ComplexConjugate Matrix

abbrev Side := Fin 2

noncomputable def blockRaw (ρ : StateMatrix) (s t : Side) : ℝ :=
  frobeniusSquare (block ρ s t)

noncomputable def coarseMass (ρ : StateMatrix) : Fin 3 → ℝ :=
  ![blockRaw ρ 0 0 / denominator ρ,
    blockRaw ρ 1 1 / denominator ρ,
    (blockRaw ρ 0 1 + blockRaw ρ 1 0) / denominator ρ]

private theorem hermitian_trace_cauchy {K : Type*} [Fintype K]
    (A B : Matrix K K ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((A * B).trace.re)^2 ≤ (A * A).trace.re * (B * B).trace.re := by
  classical
  let f (M : Matrix K K ℂ) (p : Bool × (K × K)) : ℝ :=
    if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im
  have form (P Q : Matrix K K ℂ) (hQ : Q.IsHermitian) :
      (P * Q).trace.re = ∑ p, f P p * f Q p := by
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Fintype.sum_prod_type,
      Fintype.sum_bool, f, Bool.false_eq_true, ite_false, ite_true]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have h := congrFun (congrFun hQ.eq j) i
    change star (Q i j) = Q j i at h
    rw [← h]
    simp [Complex.mul_re]
  rw [form A B hB, form A A hA, form B B hB]
  simpa only [pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (f A) (f B)

private theorem coarse_cauchy (ρ : StateMatrix) (hρ : ρ.PosSemidef) :
    (coarseMass ρ 2)^2 ≤ 4 * coarseMass ρ 0 * coarseMass ρ 1 := by
  open scoped MatrixOrder in
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  let F := Bᴴ
  have factored : star B * B = F * Fᴴ := by simp [F, Matrix.star_eq_conjTranspose]
  rw [factored]
  simp only [coarseMass, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, blockRaw, block_gram_trace]
  let A := gramFactor F (0 : Side)
  let C := gramFactor F (1 : Side)
  have hAC := hermitian_trace_cauchy A C
    (gramFactor_positive F 0).isHermitian (gramFactor_positive F 1).isHermitian
  have commute : (C*A).trace.re = (A*C).trace.re := by rw [Matrix.trace_mul_comm]
  change (((A*C).trace.re + (C*A).trace.re) / denominator (F*Fᴴ))^2 ≤
    4 * ((A*A).trace.re / denominator (F*Fᴴ)) * ((C*C).trace.re / denominator (F*Fᴴ))
  rw [commute]
  by_cases hd : denominator (F*Fᴴ) = 0
  · simp [hd]
  · rw [div_pow]
    have sqp : 0 < (denominator (F*Fᴴ))^2 := sq_pos_of_ne_zero hd
    apply (div_le_iff₀ sqp).2
    convert mul_le_mul_of_nonneg_left hAC (by norm_num : (0:ℝ) ≤ 4) using 1
    · ring
    · field_simp

private theorem sum_choose (ρ : StateMatrix) (k l : Slot) :
    combine (rawWeight ρ) k + combine (rawWeight ρ) l =
      ∑ a : Address, ∑ b : Address,
        ((if slot (a,b) = k then rawWeight ρ (a,b) else 0) +
        (if slot (a,b) = l then rawWeight ρ (a,b) else 0)) := by
  unfold combine
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type]

private theorem sum_sides {C : Type*} [Fintype C]
    (f : (Side × C) → (Side × C) → ℝ) :
    (∑ a : Side × C, ∑ b : Side × C, f a b) =
      (∑ i : C, ∑ j : C, f (0,i) (0,j)) +
      (∑ i : C, ∑ j : C, f (0,i) (1,j)) +
      (∑ i : C, ∑ j : C, f (1,i) (0,j)) +
      (∑ i : C, ∑ j : C, f (1,i) (1,j)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib, add_assoc]
  abel

private theorem slot_parse (i j : Corner) :
    slot ((0,i),(0,j)) = (if i=j then 0 else 1) ∧
    slot ((0,i),(1,j)) = (if i=j then 4 else 5) ∧
    slot ((1,i),(0,j)) = (if i=j then 4 else 5) ∧
    slot ((1,i),(1,j)) = (if i=j then 2 else 3) := by simp [slot]

theorem coarse_masses_sum_slots (ρ : StateMatrix) :
    coarseMass ρ 0 = addressMass ρ 0 + addressMass ρ 1 ∧
    coarseMass ρ 1 = addressMass ρ 2 + addressMass ρ 3 ∧
    coarseMass ρ 2 = addressMass ρ 4 + addressMass ρ 5 := by
  have block_form (a b : Side) : blockRaw ρ a b =
      ∑ i : Corner, ∑ j : Corner, rawWeight ρ ((a,i),(b,j)) := rfl
  simp only [coarseMass, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, addressMass, ← add_div, sum_choose, sum_sides, block_form]
  simp_rw [(slot_parse _ _).1, (slot_parse _ _).2.1, (slot_parse _ _).2.2.1,
    (slot_parse _ _).2.2.2]
  have merge_case (i j : Corner) (w : ℝ)
      (k l k' l' : Slot) :
      (if (if i=j then k else l)=k' then w else 0) +
      (if (if i=j then k else l)=l' then w else 0) =
        if i=j then ((if k=k' then w else 0) + (if k=l' then w else 0))
        else ((if l=k' then w else 0) + (if l=l' then w else 0)) := by
    split <;> simp_all
  simp_rw [merge_case]
  norm_num

private theorem sameCornerSum (ρ : StateMatrix) (k : Slot) :
    combine (rawWeight ρ) k =
      ∑ a : Address, ∑ b : Address, if slot (a,b) = k then rawWeight ρ (a,b) else 0 := by
  unfold combine
  rw [Fintype.sum_prod_type]

theorem matching_slots (ρ : StateMatrix) :
    addressMass ρ 0 = (∑ i : Corner, rawWeight ρ ((0,i),(0,i))) / denominator ρ ∧
    addressMass ρ 2 = (∑ i : Corner, rawWeight ρ ((1,i),(1,i))) / denominator ρ ∧
    addressMass ρ 4 = (∑ i : Corner, (rawWeight ρ ((0,i),(1,i)) +
      rawWeight ρ ((1,i),(0,i)))) / denominator ρ := by
  have select_corner (i j : Corner) (k l r : Slot) (w : ℝ) :
      (if (if i=j then k else l)=r then w else 0) =
        if i=j then (if k=r then w else 0) else (if l=r then w else 0) := by
    split <;> simp_all
  simp only [addressMass, sameCornerSum, sum_sides (C := Corner)]
  simp_rw [(slot_parse _ _).1, (slot_parse _ _).2.1, (slot_parse _ _).2.2.1,
    (slot_parse _ _).2.2.2, select_corner]
  simp only [Fin.reduceEq, ite_true, ite_false, ite_self, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, add_zero, zero_add,
    Finset.sum_add_distrib]
  trivial

private noncomputable def twoPoint (a b c : ℝ) : Matrix Side Side ℂ :=
  !![(a : ℂ), (c : ℂ); (c : ℂ), (b : ℂ)]

private theorem twoPoint_positive (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c^2 ≤ a*b) : (twoPoint a b c).PosSemidef := by
  by_cases h : a = 0
  · subst a
    have hc0 : c = 0 := by nlinarith [sq_nonneg c]
    subst c
    convert Matrix.PosSemidef.diagonal
      (d := ![(0 : ℂ), (b : ℂ)]) (by intro i; fin_cases i <;> simp [hb]) using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoPoint]
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    let α := Real.sqrt a
    let γ := c / α
    let β := Real.sqrt (b - γ^2)
    have hα : α ≠ 0 := (Real.sqrt_pos.2 ha').ne'
    have hαsq : α^2 = a := Real.sq_sqrt ha
    have hγ : α * γ = c := by dsimp [γ]; field_simp
    have hγsq : γ^2 ≤ b := by
      dsimp [γ]
      rw [div_pow, hαsq]
      exact (div_le_iff₀ ha').mpr (by linarith [show a*b=b*a by ring])
    have hβsq : β^2 = b - γ^2 := Real.sq_sqrt (sub_nonneg.mpr hγsq)
    let F : Matrix Side Side ℂ := !![(α : ℂ), 0; (γ : ℂ), (β : ℂ)]
    have fac : F * Fᴴ = twoPoint a b c := by
      have AA : α * α = a := by nlinarith
      have BB : γ * γ + β * β = b := by nlinarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [F, twoPoint, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, AA, BB, hγ, mul_comm γ α]
    rw [← fac]
    exact Matrix.posSemidef_self_mul_conjTranspose F

private def embed : Matrix Address Side ℂ := fun i j =>
  if i = (j, (0 : Corner)) then 1 else 0

private noncomputable def oneCorner (a b c : ℝ) : StateMatrix :=
  embed * twoPoint a b c * embedᴴ

private theorem oneCorner_apply (a b c : ℝ) (i j : Address) :
    oneCorner a b c i j =
      if i.2 = 0 ∧ j.2 = 0 then twoPoint a b c i.1 j.1 else 0 := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [oneCorner, embed, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Prod.mk.injEq, hi, hj]

private theorem oneCorner_trace (a b c : ℝ) :
    (oneCorner a b c).trace = ((a+b : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, oneCorner_apply, and_self,
    Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, twoPoint]

private theorem oneCorner_block (a b c : ℝ) (s t : Side) :
    blockRaw (oneCorner a b c) s t = Complex.normSq (twoPoint a b c s t) := by
  unfold blockRaw frobeniusSquare
  simp only [block, Matrix.submatrix_apply, oneCorner_apply]
  simp_rw [ite_and, apply_ite Complex.normSq, Complex.normSq_zero]
  simp

theorem denominator_blocks (ρ : StateMatrix) :
    denominator ρ = blockRaw ρ 0 0 + blockRaw ρ 0 1 + blockRaw ρ 1 0 + blockRaw ρ 1 1 := by
  have total : denominator ρ = frobeniusSquare ρ := by
    rw [denominator, Fintype.sum_prod_type]
    rfl
  rw [total, ← squared_blocks_total ρ]
  simp only [Fin.sum_univ_two, blockRaw]
  ring

/-- One corner on each side suffices for every admissible coarse triple. -/
private theorem attain_coarse (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=1) (hc : z^2 ≤ 4*x*y) :
    ∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ coarseMass ρ = ![x,y,z] := by
  let a := Real.sqrt x
  let b := Real.sqrt y
  let c := Real.sqrt (z/2)
  let τ := a+b
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a^2=x := Real.sq_sqrt hx
  have hb2 : b^2=y := Real.sq_sqrt hy
  have hc2 : c^2=z/2 := Real.sq_sqrt (by positivity)
  have hτ : 0 < τ := by
    by_contra! zero
    have aa : a=0 := by dsimp [τ] at zero; linarith
    have bb : b=0 := by dsimp [τ] at zero; linarith
    rw [aa, zero_pow (by decide)] at ha2
    rw [bb, zero_pow (by decide)] at hb2
    simp [← ha2, ← hb2] at hc
    nlinarith [sq_nonneg z]
  have hτ2 : 0 < τ^2 := by positivity
  have hbound : c^2 ≤ a*b := by
    apply (sq_le_sq₀ (sq_nonneg c) (mul_nonneg ha hb)).mp
    rw [hc2,mul_pow,ha2,hb2]
    nlinarith
  have scaled : (c/τ)^2 ≤ (a/τ)*(b/τ) := by
    rw [div_pow,div_mul_div_comm,← pow_two]
    exact div_le_div_of_nonneg_right hbound hτ2.le
  let ρ := oneCorner (a/τ) (b/τ) (c/τ)
  refine ⟨ρ, ?_, ?_, ?_⟩
  · apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    exact twoPoint_positive _ _ _ (div_nonneg ha hτ.le) (div_nonneg hb hτ.le) scaled
  · change (oneCorner (a/τ) (b/τ) (c/τ)).trace = 1
    rw [oneCorner_trace, ← add_div]
    change ((τ/τ : ℝ) : ℂ) = 1
    rw [div_self hτ.ne', Complex.ofReal_one]
  · have B00 : blockRaw ρ 0 0 = x/τ^2 := by
      simp [ρ, oneCorner_block, twoPoint, Complex.normSq_ofReal, ← pow_two, ha2]
    have B11 : blockRaw ρ 1 1 = y/τ^2 := by
      simp [ρ, oneCorner_block, twoPoint, Complex.normSq_ofReal, ← pow_two,hb2]
    have B01 : blockRaw ρ 0 1 = (z/2)/τ^2 := by
      simp [ρ, oneCorner_block, twoPoint, Complex.normSq_ofReal, ← pow_two,hc2]
    have B10 : blockRaw ρ 1 0 = (z/2)/τ^2 := by
      simp [ρ, oneCorner_block, twoPoint, Complex.normSq_ofReal, ← pow_two,hc2]
    have D : denominator ρ = 1/τ^2 := by
      rw [denominator_blocks,B00,B01,B10,B11,← add_div,← add_div,← add_div]
      congr 1
      linarith
    ext i
    fin_cases i <;> simp [coarseMass, B00, B11, B01, B10, D]
    · exact div_mul_cancel₀ _ hτ2.ne'
    · exact div_mul_cancel₀ _ hτ2.ne'
    · field_simp
      ring

/-- Exact coarse probability region of the six address masses. -/
theorem coarse_region_iff (x y z : ℝ) :
    (∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ coarseMass ρ = ![x,y,z]) ↔
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 ∧ z^2 ≤ 4*x*y := by
  constructor
  · rintro ⟨ρ,hpos,htrace,hcoarse⟩
    have h (i : Fin 3) := congrFun hcoarse i
    have hx : coarseMass ρ 0 = x := h 0
    have hy : coarseMass ρ 1 = y := h 1
    have hz : coarseMass ρ 2 = z := h 2
    obtain ⟨h01,h23,h45⟩ := coarse_masses_sum_slots ρ
    have hD : denominator ρ ≠ 0 := by
      apply (denominator_positive _ ?_).ne'
      intro eq0
      simp [eq0] at htrace
    have hsum := address_masses_normalize ρ hD
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsum
    change addressMass ρ 0 + (addressMass ρ 1 + (addressMass ρ 2 +
      (addressMass ρ 3 + (addressMass ρ 4 + addressMass ρ 5)))) = 1 at hsum
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← hx,h01]; exact add_nonneg (address_masses_nonnegative _ _) (address_masses_nonnegative _ _)
    · rw [← hy,h23]; exact add_nonneg (address_masses_nonnegative _ _) (address_masses_nonnegative _ _)
    · rw [← hz,h45]; exact add_nonneg (address_masses_nonnegative _ _) (address_masses_nonnegative _ _)
    · rw [← hx,← hy,← hz,h01,h23,h45]
      linarith only [hsum]
    · simpa only [hx,hy,hz] using coarse_cauchy ρ hpos
  · rintro ⟨hx,hy,hz,hs,hc⟩
    exact attain_coarse x y z hx hy hz hs hc

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
