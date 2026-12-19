/- GID: D5/S3/Quantum/FourierCircuit/BipartiteBlochRank
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/BipartiteBlochRank
   mirror-E: none(waiver:common-c3-block-constant-born-chart)
   anchors: []
   utility: none
   digest: Actual sector Bloch rank gives sharp block-constant Born compatibility. -/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped Matrix
namespace D5.S3.Quantum.FourierCircuit.BipartiteBlochRank

def blockGram (u v c : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,u,c,c; u,1,c,c; c,c,1,v; c,c,v,1]

private theorem block_det (u v c : ℝ) :
    (blockGram u v c).det = (1-u)*(1-v)*((1+u)*(1+v)-4*c^2) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, blockGram, Fin.succAbove]
  ring

/-- The actual real Gram, built by dot products of three-component Bloch columns. -/
def blochGram (w : Matrix (Fin 3) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  w.transpose * w

private theorem physical_det_zero (w : Matrix (Fin 3) (Fin 4) ℝ) :
    (blochGram w).det = 0 := by
  by_contra h
  have hu : IsUnit (blochGram w) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  have hrank := Matrix.rank_of_isUnit _ hu
  have hheight := Matrix.rank_le_card_height w
  rw [blochGram, Matrix.rank_transpose_mul_self] at hrank
  norm_num at hrank hheight
  omega

private theorem actual_bloch_block {w : Matrix (Fin 3) (Fin 4) ℝ} {u v c : ℝ}
    (hg : blochGram w = blockGram u v c) (hu : u ≠ 1) (hv : v ≠ 1) :
    (1+u)*(1+v)=4*c^2 := by
  have hz := physical_det_zero w
  rw [hg, block_det] at hz
  have hr := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr (Ne.symm hv)))
  linarith

theorem actual_born_block {w : Matrix (Fin 3) (Fin 4) ℝ} {a b p : ℝ}
    (hg : blochGram w = blockGram (2*a-1) (2*b-1) (2*p-1))
    (ha : a < 1) (hb : b < 1) : (2*p-1)^2=a*b := by
  have h := actual_bloch_block hg (by linarith) (by linarith)
  linarith

theorem half_cross_impossible {w : Matrix (Fin 3) (Fin 4) ℝ} {a b : ℝ}
    (hg : blochGram w = blockGram (2*a-1) (2*b-1) (2*(1/2:ℝ)-1))
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) : False := by
  have h := actual_born_block hg ha' hb'
  have hz : a*b = 0 := by linarith
  exact (mul_pos ha hb).ne' hz

/-- The single-twin case covers the profile shape with a two-site block and two singleton blocks. -/
def twinGram (u c d e : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,u,c,d; u,1,c,d; c,c,1,e; d,d,e,1]

theorem actual_twin_block {w : Matrix (Fin 3) (Fin 4) ℝ} {u c d e : ℝ}
    (hg : blochGram w = twinGram u c d e) (hu : u ≠ 1) :
    (1+u)*(1-e^2) = 2*(c^2+d^2-2*c*d*e) := by
  have hd : (twinGram u c d e).det =
      (1-u)*((1+u)*(1-e^2)-2*(c^2+d^2-2*c*d*e)) := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, twinGram, Fin.succAbove]
    ring
  have hz := physical_det_zero w
  rw [hg, hd] at hz
  exact sub_eq_zero.mp <| (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm hu))

/-- Conversely the quadratic equality really is sufficient at the single-sector Gram level. -/
private theorem construct_born_block {a b p : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb' : b ≤ 1)
    (h : (2*p-1)^2=a*b) :
    ∃ w : Matrix (Fin 3) (Fin 4) ℝ, blochGram w = blockGram (2*a-1) (2*b-1) (2*p-1) := by
  let x := Real.sqrt (1-a)
  let y := Real.sqrt a
  let z := Real.sqrt (1-b)
  let t := (2*p-1)/y
  have hx : x^2 = 1-a := Real.sq_sqrt (by linarith)
  have hy : y^2 = a := Real.sq_sqrt ha.le
  have hz : z^2 = 1-b := Real.sq_sqrt (by linarith)
  have hy0 : y ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have hyt : y*t = 2*p-1 := by dsimp [t]; field_simp
  have ht : t^2 = b := by
    dsimp [t]
    rw [div_pow, h, hy]
    field_simp
  refine ⟨!![x,-x,0,0; 0,0,z,-z; y,y,t,t], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [blochGram, blockGram, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    linarith [hx, hy, hz, ht, hyt]

/-- With both within-pair probabilities strictly below one, this condition
is exact for a single real three-dimensional Gram, including zero overlaps. -/
theorem born_block_realizable_iff {a b p : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1) :
    (∃ w : Matrix (Fin 3) (Fin 4) ℝ,
      blochGram w = blockGram (2*a-1) (2*b-1) (2*p-1)) ↔ (2*p-1)^2 = a*b := by
  constructor
  · rintro ⟨w, hw⟩
    exact actual_born_block hw ha₁ hb₁
  · intro h
    rcases ha₀.eq_or_lt with ha | ha
    · have ha : a = 0 := ha.symm
      have hp : (2*p-1)^2 = 0 := by simpa [ha] using h
      have hcross : 2*p-1 = 0 := by
        rw [pow_two, mul_self_eq_zero] at hp
        exact hp
      let z := Real.sqrt (1-b)
      let t := Real.sqrt b
      have hz := Real.sq_sqrt (sub_nonneg.mpr hb₁.le)
      have ht := Real.sq_sqrt hb₀
      refine ⟨!![1,-1,0,0; 0,0,z,-z; 0,0,t,t], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [blochGram, blockGram, Matrix.mul_apply, Fin.sum_univ_succ, ha, hcross] <;>
        nlinarith only [hz, ht]
    · exact construct_born_block ha ha₁.le hb₁.le h

#print axioms actual_twin_block
#print axioms born_block_realizable_iff
#print axioms half_cross_impossible
end D5.S3.Quantum.FourierCircuit.BipartiteBlochRank
