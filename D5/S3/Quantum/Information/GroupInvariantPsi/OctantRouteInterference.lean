/- GID: D5/S3/Quantum/Information/GroupInvariantPsi/OctantRouteInterference
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GroupInvariantPsi/OctantRouteInterference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal Gram clock shares admit distinct balanced reverse-route port powers at two rational Bloch pivots. -/

import D5.S3.Quantum.Information.GroupInvariantPsi.C129QubitBargmann

namespace D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
open Matrix
open D5.S3.Quantum.Information.GroupInvariantPsi.C129QubitBargmann
open scoped Matrix
noncomputable section

/-- The boundary and interior pivots at common height three fifths. -/
def pivot (interior : Bool) : Fin 3 → ℝ :=
  if interior then ![12/25,16/25,3/5] else ![4/5,0,3/5]

private def first : Fin 3 → ℝ := ![1,0,0]
private def last : Fin 3 → ℝ := ![0,1,0]

/-- The complement of the Gram determinant of the three ordered Bloch directions. -/
def clockShare (w : Fin 3 → ℝ) : ℝ :=
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![first,w,last]
  1 - (rows * rows.transpose).det

/-- Fraction of the two input powers at the difference output of a balanced recombiner. -/
def differencePort (a b : ℂ) : ℝ :=
  Complex.normSq (a - b) / (2 * (Complex.normSq a + Complex.normSq b))

/-- Coherent forward and reverse ordered traces with identical nonzero complex gain. -/
def readings (gain : ℂˣ) (interior : Bool) : ℝ × ℝ :=
  let w := pivot interior
  (clockShare w, differencePort (gain * tripleBargmann first w last)
    (gain * tripleBargmann first last w))

private lemma common_gain (g : ℂˣ) (a b : ℂ) :
    differencePort (g*a) (g*b) = differencePort a b := by
  unfold differencePort
  rw [← mul_sub, map_mul, map_mul, map_mul, ← mul_add]
  rw [show (2 : ℝ) * (Complex.normSq (g : ℂ) * (Complex.normSq a + Complex.normSq b)) =
      Complex.normSq (g : ℂ) * (2 * (Complex.normSq a + Complex.normSq b)) by ring]
  apply mul_div_mul_left
  exact Complex.normSq_eq_zero.not.mpr g.ne_zero

private lemma clock_value (w : Fin 3 → ℝ) : clockShare w = 1 - w 2 ^ 2 := by
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![first,w,last]
  change 1 - (rows * rows.transpose).det = _
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_fin_three rows]
  simp [rows, first, last]
  ring

private lemma trace_pair (w : Fin 3 → ℝ) :
    tripleBargmann first w last =
      ((1 + w 0 + w 1 : ℝ) : ℂ)/4 - (w 2 : ℂ)*Complex.I/4 ∧
    tripleBargmann first last w =
      ((1 + w 0 + w 1 : ℝ) : ℂ)/4 + (w 2 : ℂ)*Complex.I/4 := by
  constructor <;> rw [triple_bargmann_bloch] <;>
    simp [first, last, dotProduct, crossProduct, Fin.sum_univ_three] <;> ring

/-- With coherent matched transfer, the common clock share has two different port probabilities. -/
theorem equal_clock_distinct_ports (gain : ℂˣ) (interior : Bool) :
    readings gain interior = (16/25, if interior then 225/3034 else 1/10) := by
  simp only [readings]
  rw [common_gain, (trace_pair _).1, (trace_pair _).2, clock_value]
  cases interior <;>
    norm_num [pivot, differencePort, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im]

end
end D5.S3.Quantum.Information.GroupInvariantPsi.OctantRouteInterference
