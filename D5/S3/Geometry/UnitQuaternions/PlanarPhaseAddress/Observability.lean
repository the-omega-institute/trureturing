/- GID: D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Observability
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/Observability
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed-marginal perturbations have a 180-dimensional invisible space for ten angular labels and a 187-dimensional one after quarter-turn masking. -/

import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Matrix
open scoped Matrix BigOperators

namespace D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability

open D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader

abbrev Row := Fin 64
abbrev Column := Fin 4
abbrev Interior := Fin 63 × Fin 3

def lookup (g : Row) (h : Column) : Phase :=
  tableReader ⟨g.val * 4 + h.val, by have := g.isLt; have := h.isLt; omega⟩

def labelIndicator (i : Phase) (g : Row) (h : Column) : ℤ :=
  if lookup g h = i then 1 else 0

def incidence (i : Phase) (r : Interior) : ℤ :=
  let g := r.1.succ
  let h := r.2.succ
  labelIndicator i g h - labelIndicator i 0 h - labelIndicator i g 0 + labelIndicator i 0 0

def axes : Fin 9 → Interior :=
  ![(3,0),(7,0),(7,1),(7,2),(16,0),(16,1),(16,2),(24,1),(59,1)]

def minorMatrix : Matrix (Fin 9) (Fin 9) ℤ :=
  fun i j => incidence i.castSucc (axes j)

private def inverseMinor : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0,0,0,0,0,-1,-1,-1,-1;
     0,0,0,0,0,0,0,1,0;
     0,0,0,0,0,0,1,0,0;
     0,0,0,0,0,0,0,0,1;
     0,0,1,0,1,1,1,1,1;
     0,1,0,0,0,0,0,0,0;
     0,-1,-1,-1,-1,-1,-1,-1,-1;
     1,0,0,0,0,0,0,0,0;
     0,0,-1,0,0,0,0,0,0]

private theorem axes_injective : ∀ i j, axes i = axes j → i = j := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem inverse_certificate (i j : Fin 9) :
    (minorMatrix * inverseMinor) i j = (1 : Matrix (Fin 9) (Fin 9) ℤ) i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

noncomputable section

abbrev Perturbation := Interior → ℝ

def rectangle (r : Interior) (g : Row) (h : Column) : ℝ :=
  (if g = r.1.succ then 1 else 0) * (if h = r.2.succ then 1 else 0) -
    (if g = 0 then 1 else 0) * (if h = r.2.succ then 1 else 0) -
    (if g = r.1.succ then 1 else 0) * (if h = 0 then 1 else 0) +
    (if g = 0 then 1 else 0) * (if h = 0 then 1 else 0)

def cellChange (x : Perturbation) (g : Row) (h : Column) : ℝ :=
  ∑ r : Interior, x r * rectangle r g h

def observables : Perturbation →ₗ[ℝ] (Phase → ℝ) :=
  Matrix.mulVecLin (fun i r => (incidence i r : ℝ) : Matrix Phase Interior ℝ)

def firstNine : Perturbation →ₗ[ℝ] (Fin 9 → ℝ) :=
  Matrix.mulVecLin (fun i r => (incidence i.castSucc r : ℝ) : Matrix (Fin 9) Interior ℝ)

def labelMass (table : Row → Column → ℝ) (i : Phase) : ℝ :=
  ∑ g : Row, ∑ h : Column, (labelIndicator i g h : ℝ) * table g h

private theorem rectangle_weight (weight : Row → Column → ℝ) (r : Interior) :
    (∑ g : Row, ∑ h : Column, weight g h * rectangle r g h) =
      weight r.1.succ r.2.succ - weight 0 r.2.succ - weight r.1.succ 0 + weight 0 0 := by
  conv_lhs =>
    enter [2, g, 2, h]
    rw [rectangle, mul_add, mul_sub, mul_sub]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

set_option maxRecDepth 8000 in
/-- In free fixed-marginal coordinates, any linear cell readout has the four-corner weight. -/
theorem readout_cellChange (x : Perturbation) (weight : Row → Column → ℝ) :
    (∑ r : Interior, (weight r.1.succ r.2.succ - weight 0 r.2.succ -
        weight r.1.succ 0 + weight 0 0) * x r) =
      ∑ g : Row, ∑ h : Column, weight g h * cellChange x g h := by
  unfold cellChange
  simp only [Finset.mul_sum]
  calc
    _ = ∑ r : Interior, ∑ g : Row, ∑ h : Column,
        weight g h * (x r * rectangle r g h) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← rectangle_weight, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      exact Finset.sum_comm

set_option maxRecDepth 8000 in
theorem observables_eq_label_mass (x : Perturbation) (i : Phase) :
    observables x i = labelMass (cellChange x) i := by
  change (∑ r : Interior, (incidence i r : ℝ) * x r) = _
  unfold labelMass
  rw [← readout_cellChange x (fun g h => (labelIndicator i g h : ℝ))]
  simp only [incidence, Int.cast_add, Int.cast_sub]

theorem rectangle_row_zero (r : Interior) (g : Row) :
    ∑ h : Column, rectangle r g h = 0 := by
  simp only [rectangle, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem rectangle_column_zero (r : Interior) (h : Column) :
    ∑ g : Row, rectangle r g h = 0 := by
  simp only [rectangle, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp

theorem fixed_marginals (x : Perturbation) :
    (∀ g : Row, ∑ h : Column, cellChange x g h = 0) ∧
    (∀ h : Column, ∑ g : Row, cellChange x g h = 0) := by
  constructor
  · intro g
    unfold cellChange
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, rectangle_row_zero]
  · intro h
    unfold cellChange
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, rectangle_column_zero]

private theorem inside_coefficient (x : Perturbation) (r : Interior) :
    cellChange x r.1.succ r.2.succ = x r := by
  classical
  unfold cellChange
  have formula (u : Interior) :
      x u * rectangle u r.1.succ r.2.succ = if u = r then x r else 0 := by
    rcases r with ⟨a,b⟩
    rcases u with ⟨c,d⟩
    by_cases e : a = c <;> by_cases f : b = d <;> simp [rectangle,e,f,eq_comm]
  simp_rw [formula]
  simp

theorem parameterization (X : Row → Column → ℝ)
    (rows : ∀ g : Row, ∑ h : Column, X g h = 0)
    (columns : ∀ h : Column, ∑ g : Row, X g h = 0) :
    ∃! x : Perturbation, ∀ g h, cellChange x g h = X g h := by
  let x : Perturbation := fun r => X r.1.succ r.2.succ
  have body (g : Fin 63) (h : Fin 3) : cellChange x g.succ h.succ = X g.succ h.succ :=
    inside_coefficient x (g,h)
  have rowSum := (fixed_marginals x).1
  have colSum := (fixed_marginals x).2
  have vertical (h : Fin 3) : cellChange x 0 h.succ = X 0 h.succ := by
    have a := colSum h.succ
    have b := columns h.succ
    rw [Fin.sum_univ_succ] at a b
    simp_rw [body] at a
    linarith
  have horizontal (g : Row) : cellChange x g 0 = X g 0 := by
    have a := rowSum g
    have b := rows g
    rw [Fin.sum_univ_succ] at a b
    refine Fin.cases ?_ (fun k => ?_) g
    · specialize rowSum 0
      specialize rows 0
      rw [Fin.sum_univ_succ] at rowSum rows
      simp_rw [vertical] at rowSum
      linarith
    · specialize rowSum k.succ
      specialize rows k.succ
      rw [Fin.sum_univ_succ] at rowSum rows
      simp_rw [body] at rowSum
      linarith
  refine ⟨x, fun g h => ?_, fun y hy => ?_⟩
  · refine Fin.cases (horizontal g) (fun h => ?_) h
    exact Fin.cases (vertical h) (fun g => body g h) g
  · funext r
    rw [← inside_coefficient y r,hy]

private theorem incidence_sum_zero (r : Interior) : ∑ i : Phase, incidence i r = 0 := by
  simp [incidence, labelIndicator, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    eq_comm]

set_option maxRecDepth 8000 in
theorem all_label_differences_zero_sum (x : Perturbation) : ∑ i : Phase, observables x i = 0 := by
  change (∑ i : Phase, (∑ r : Interior, (incidence i r : ℝ)*x r)) = _
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, ← Int.cast_sum, incidence_sum_zero]

set_option maxRecDepth 8000 in
private theorem raw_nine_surjective : Function.Surjective firstNine := by
  let Mi := inverseMinor.map (Int.castRingHom ℝ)
  let M := minorMatrix.map (Int.castRingHom ℝ)
  have product : M*Mi=1 := by
    have eq : minorMatrix*inverseMinor=1 := Matrix.ext inverse_certificate
    have e := congrArg (fun A : Matrix (Fin 9) (Fin 9) ℤ => A.map (Int.castRingHom ℝ)) eq
    rw [Matrix.map_mul] at e
    simpa [M,Mi] using e
  intro p
  let a : Fin 9 → ℝ := Mi *ᵥ p
  let v : Perturbation := fun r => ∑ j : Fin 9, if axes j = r then a j else 0
  refine ⟨v,?_⟩
  have calcVec : firstNine v = M *ᵥ a := by
    funext i
    change (∑ r : Interior, (incidence i.castSucc r : ℝ)*v r) =
      ∑ j : Fin 9, (incidence i.castSucc (axes j) : ℝ)*a j
    simp only [v, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [calcVec]
  change M *ᵥ (Mi *ᵥ p) = p
  rw [Matrix.mulVec_mulVec,product,one_mulVec]

theorem label_invisible_dimension :
    Module.finrank ℝ (LinearMap.ker observables) = 180 := by
  have eq : LinearMap.ker observables = LinearMap.ker firstNine := by
    ext x
    change observables x = 0 ↔ firstNine x = 0
    constructor
    · intro h
      ext i
      exact congrFun h i.castSucc
    · intro h
      have early (i : Fin 9) : observables x i.castSucc = 0 := congrFun h i
      have sum := all_label_differences_zero_sum x
      rw [Fin.sum_univ_castSucc] at sum
      simp [early] at sum
      funext i
      exact Fin.lastCases sum early i
  rw [eq]
  have dim := firstNine.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 raw_nine_surjective, finrank_top] at dim
  norm_num [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at dim
  omega

theorem label_surjective_onto_zero_sum (p : Phase → ℝ) (hz : ∑ i : Phase, p i = 0) :
    ∃ x : Perturbation, observables x = p := by
  obtain ⟨x,hx⟩ := raw_nine_surjective (fun i => p i.castSucc)
  have early (i : Fin 9) : observables x i.castSucc = p i.castSucc := congrFun hx i
  have sum := all_label_differences_zero_sum x
  rw [Fin.sum_univ_castSucc] at sum hz
  simp_rw [early] at sum
  have last : observables x (Fin.last 9) = p (Fin.last 9) := by linarith
  exact ⟨x,funext (fun i => Fin.lastCases last early i)⟩

def phaseOrbit : Phase → Fin 3 := ![0,0,0,0,2,1,1,2,2,1]

def collapse : (Phase → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.mulVecLin (fun c p => if phaseOrbit p = c then 1 else 0 : Matrix (Fin 3) Phase ℝ)

def maskedObservables : Perturbation →ₗ[ℝ] (Fin 3 → ℝ) := collapse.comp observables

def firstTwo : Perturbation →ₗ[ℝ] (Fin 2 → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Fin.castSucc : Fin 2 → Fin 3)).comp maskedObservables

theorem collapse_total (p : Phase → ℝ) : (∑ c : Fin 3, collapse p c) = ∑ i : Phase, p i := by
  change ∑ c : Fin 3, ∑ i : Phase, (if phaseOrbit i = c then 1 else 0) * p i = _
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem first_two_surjective : Function.Surjective firstTwo := by
  intro p
  let h : Phase → ℝ := ![p 0,0,0,0,-p 0-p 1,p 1,0,0,0,0]
  have total : ∑ i : Phase, h i = 0 := by
    simp [h, Fin.sum_univ_succ]
  obtain ⟨x,hx⟩ := label_surjective_onto_zero_sum h total
  refine ⟨x,?_⟩
  funext i
  change collapse (observables x) i.castSucc = p i
  rw [hx]
  change (∑ j : Phase, (if phaseOrbit j = i.castSucc then 1 else 0) * h j) = p i
  fin_cases i <;> simp [phaseOrbit, Fin.sum_univ_succ, h]

theorem masked_invisible_dimension :
    Module.finrank ℝ (LinearMap.ker maskedObservables) = 187 := by
  have eq : LinearMap.ker maskedObservables = LinearMap.ker firstTwo := by
    ext x
    change maskedObservables x = 0 ↔ firstTwo x = 0
    constructor
    · intro h
      ext i
      exact congrFun h i.castSucc
    · intro h
      have early (i : Fin 2) : maskedObservables x i.castSucc = 0 := congrFun h i
      have sum : ∑ i : Fin 3, maskedObservables x i = 0 :=
        (collapse_total (observables x)).trans (all_label_differences_zero_sum x)
      rw [Fin.sum_univ_castSucc] at sum
      simp [early] at sum
      funext i
      exact Fin.lastCases sum early i
  rw [eq]
  have dim := firstTwo.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 first_two_surjective, finrank_top] at dim
  norm_num [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at dim
  omega

end
end D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.Observability
