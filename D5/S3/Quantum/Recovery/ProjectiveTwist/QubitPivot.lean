/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/QubitPivot
   mirror-E: none(waiver:physical-qubit-bloch-phase-pivot)
   anchors: []
   utility: none
   digest: Mixed Bloch minors transport all oriented triangles from one physical pivot, with a planar zero branch and an explicit nonphysical countercontrol. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.QubitPivot
noncomputable section
open Matrix

abbrev Spinor := ℂ × ℂ
abbrev Triple := Matrix (Fin 3) (Fin 3) ℝ

def overlap (u v : Spinor) : ℂ := star u.1 * v.1 + star u.2 * v.2
def normMass (u : Spinor) : ℝ := Complex.normSq u.1 + Complex.normSq u.2
def bloch (u : Spinor) : Fin 3 → ℝ :=
  ![2 * (star u.1*u.2).re, 2 * (star u.1*u.2).im,
    Complex.normSq u.1 - Complex.normSq u.2]
def cyclic (u v w : Spinor) : ℂ := overlap u v * overlap v w * overlap w u

def determinantRows (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
  u 1 * (v 0 * w 2 - v 2 * w 0) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0*v 0 + u 1*v 1 + u 2*v 2

theorem bloch_pair (u v : Spinor) :
    dot3 (bloch u) (bloch v) =
      2 * Complex.normSq (overlap u v) - normMass u * normMass v := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  simp [dot3, bloch, overlap, normMass, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.star_def]
  ring

theorem bloch_cycle_im (u v w : Spinor) :
    determinantRows (bloch u) (bloch v) (bloch w) = 4 * (cyclic u v w).im := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  rcases w with ⟨e,f⟩
  simp [determinantRows, bloch, cyclic, overlap, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.star_def]
  ring

theorem bloch_cycle_re (u v w : Spinor) :
    4 * (cyclic u v w).re =
      normMass u * normMass v * normMass w +
        normMass u * dot3 (bloch v) (bloch w) +
        normMass v * dot3 (bloch w) (bloch u) +
        normMass w * dot3 (bloch u) (bloch v) := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  rcases w with ⟨e,f⟩
  simp [dot3, bloch, cyclic, overlap, normMass, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.star_def]
  ring

def mixed (A J : Triple) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => dot3 (A i) (J j)

theorem mixed_det (A J : Triple) :
    (mixed A J).det = determinantRows (A 0) (A 1) (A 2) *
      determinantRows (J 0) (J 1) (J 2) := by
  have he : mixed A J = A *
      J.transpose := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    rfl
  rw [he, Matrix.det_mul, Matrix.det_transpose]
  rw [Matrix.det_fin_three A, Matrix.det_fin_three J]
  unfold determinantRows
  ring

def rayPanel (u : Fin 3 → Spinor) : Triple := fun i => bloch (u i)
def triangleIm (u : Fin 3 → Spinor) : ℝ := (cyclic (u 0) (u 1) (u 2)).im

theorem mixed_physical (A J : Fin 3 → Spinor) :
    (mixed (rayPanel A) (rayPanel J)).det = 16 * triangleIm A * triangleIm J := by
  rw [mixed_det]
  simp only [rayPanel, bloch_cycle_im, triangleIm]
  ring

/-- Root-free pivot identity. It applies also when the pivot is zero. -/
theorem pivot_transport (A J : Fin 3 → Spinor) :
    (mixed (rayPanel A) (rayPanel A)).det * triangleIm J =
      (mixed (rayPanel A) (rayPanel J)).det * triangleIm A := by
  rw [mixed_physical, mixed_physical]
  ring

/-- No exact fixed-Gram multiplier exceeds one when the pivot maximizes the
principal minor. This is not an estimate for errors in the Gram. -/
theorem pivot_noAmplification (A J : Fin 3 → Spinor)
    (hmax : (mixed (rayPanel J) (rayPanel J)).det ≤
      (mixed (rayPanel A) (rayPanel A)).det) :
    |(mixed (rayPanel A) (rayPanel J)).det| ≤
      (mixed (rayPanel A) (rayPanel A)).det := by
  simp only [mixed_physical] at *
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16)]
  have hs : |triangleIm J| ≤ |triangleIm A| := by
    by_contra! h
    nlinarith only [hmax, mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (abs_nonneg _) h) (abs_nonneg (triangleIm A))),
      sq_abs (triangleIm A), sq_abs (triangleIm J)]
  calc
    16 * |triangleIm A| * |triangleIm J| ≤
        16 * |triangleIm A| * |triangleIm A| :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) (abs_nonneg _))
    _ = 16 * triangleIm A * triangleIm A := by nlinarith only [sq_abs (triangleIm A)]

/-- If the maximal principal determinant vanishes, this trial triangle
has no imaginary phase. No oriented pivot measurement is needed. -/
theorem planar_noOrientation (A J : Fin 3 → Spinor)
    (hmax : (mixed (rayPanel J) (rayPanel J)).det ≤
      (mixed (rayPanel A) (rayPanel A)).det)
    (hzero : (mixed (rayPanel A) (rayPanel A)).det = 0) :
    triangleIm J = 0 := by
  rw [hzero, mixed_physical] at hmax
  nlinarith [sq_nonneg (triangleIm J)]

theorem compare_onePivot (A J A' J' : Fin 3 → Spinor)
    (hPrincipal : (mixed (rayPanel A) (rayPanel A)).det =
      (mixed (rayPanel A') (rayPanel A')).det)
    (hMixed : (mixed (rayPanel A) (rayPanel J)).det =
      (mixed (rayPanel A') (rayPanel J')).det)
    (hp : (mixed (rayPanel A) (rayPanel A)).det ≠ 0)
    (hchin : triangleIm A = triangleIm A') :
    triangleIm J = triangleIm J' := by
  apply mul_left_cancel₀ hp
  rw [pivot_transport, hMixed, hchin, ← pivot_transport, ← hPrincipal]
/-- For the normalized rays e₁, (1,1), (1,i), e₂, changing only the
34 Hermitian edge preserves triangle 123 and every pair magnitude.
Triangle 234 has determinant zero before that change, and −1 after.
The displayed determinant uses unnormalized middle rays, so it is
four times the determinant in the normalized table. -/
theorem nonphysical_sign_flip_guard :
    (Matrix.det ( !![2,1+Complex.I,1; 1-Complex.I,2,-Complex.I; 1,Complex.I,1] :
        Matrix (Fin 3) (Fin 3) ℂ)) = 0 ∧
    (Matrix.det ( !![2,1+Complex.I,1; 1-Complex.I,2,Complex.I; 1,-Complex.I,1] :
        Matrix (Fin 3) (Fin 3) ℂ)) = -4 := by
  constructor <;> rw [Matrix.det_fin_three] <;>
    simp <;> apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]

/-- The metric input supplies the actual normalized overlap without
reconstructing the phase of the overlap. -/
theorem wedge_adapter (p q D W d : ℝ) (u v : Spinor)
    (h : Complex.normSq (overlap u v) = d / (p*q))
    (hd : d = p*q-D*W) (hp : p*q ≠ 0)
    (hu : normMass u = 1) (hv : normMass v = 1) :
    dot3 (bloch u) (bloch v) = 1 - 2*D*W/(p*q) := by
  rw [bloch_pair, h, hd, hu, hv]
  rw [sub_div, div_self hp]
  ring

/-- With pair readouts fixed, the real part of the triangle is forced.
Combined with the selected pivot this recovers the complex phase data. -/
theorem same_cycle_of_pair_of_im (u v w u' v' w' : Spinor)
    (hu : normMass u = 1) (hv : normMass v = 1) (hw : normMass w = 1)
    (hu' : normMass u' = 1) (hv' : normMass v' = 1) (hw' : normMass w' = 1)
    (hp : dot3 (bloch u) (bloch v) = dot3 (bloch u') (bloch v'))
    (hq : dot3 (bloch v) (bloch w) = dot3 (bloch v') (bloch w'))
    (hr : dot3 (bloch w) (bloch u) = dot3 (bloch w') (bloch u'))
    (hi : (cyclic u v w).im = (cyclic u' v' w').im) :
    cyclic u v w = cyclic u' v' w' := by
  apply Complex.ext _ hi
  have E := bloch_cycle_re u v w
  have F := bloch_cycle_re u' v' w'
  rw [hu,hv,hw,hp,hq,hr] at E
  rw [hu',hv',hw'] at F
  linarith only [E,F]

/-- The physical pair table determines every mixed minor without phase
readout. This statement includes edges with zero overlap. -/
theorem equal_mixed_from_pair {ι : Type*} (u v : ι → Spinor)
    (hu : ∀ i, normMass (u i) = 1) (hv : ∀ i, normMass (v i) = 1)
    (he : ∀ i j, Complex.normSq (overlap (u i) (u j)) =
      Complex.normSq (overlap (v i) (v j))) (A J : Fin 3 → ι) :
    mixed (rayPanel (u ∘ A)) (rayPanel (u ∘ J)) =
      mixed (rayPanel (v ∘ A)) (rayPanel (v ∘ J)) := by
  ext i j
  change dot3 (bloch (u (A i))) (bloch (u (J j))) =
    dot3 (bloch (v (A i))) (bloch (v (J j)))
  rw [bloch_pair, bloch_pair, hu, hu, hv, hv, he]

/-- For actual ray families, the overlap table and the single
max-pivot imaginary part determine every complex cyclic triangle value.
The zero-pivot branch forces both imaginary parts to vanish. -/
theorem full_triangle_readout {ι : Type*} (u v : ι → Spinor)
    (hu : ∀ i, normMass (u i) = 1) (hv : ∀ i, normMass (v i) = 1)
    (he : ∀ i j, Complex.normSq (overlap (u i) (u j)) =
      Complex.normSq (overlap (v i) (v j)))
    (A : Fin 3 → ι)
    (hm : ∀ J : Fin 3 → ι, (mixed (rayPanel (u ∘ J)) (rayPanel (u ∘ J))).det ≤
      (mixed (rayPanel (u ∘ A)) (rayPanel (u ∘ A))).det)
    (hi : triangleIm (u ∘ A) = triangleIm (v ∘ A))
    (J : Fin 3 → ι) :
    cyclic (u (J 0)) (u (J 1)) (u (J 2)) =
      cyclic (v (J 0)) (v (J 1)) (v (J 2)) := by
  have E := equal_mixed_from_pair u v hu hv he
  have hA := congrArg Matrix.det (E A A)
  have hJ := congrArg Matrix.det (E J J)
  apply same_cycle_of_pair_of_im _ _ _ _ _ _ (hu _) (hu _) (hu _) (hv _) (hv _) (hv _)
  · rw [bloch_pair, bloch_pair, hu, hu, hv, hv, he]
  · rw [bloch_pair, bloch_pair, hu, hu, hv, hv, he]
  · rw [bloch_pair, bloch_pair, hu, hu, hv, hv, he]
  · change triangleIm (u ∘ J) = triangleIm (v ∘ J)
    by_cases ha : (mixed (rayPanel (u ∘ A)) (rayPanel (u ∘ A))).det = 0
    · have hva := hA.symm.trans ha
      have hvm : (mixed (rayPanel (v ∘ J)) (rayPanel (v ∘ J))).det ≤
          (mixed (rayPanel (v ∘ A)) (rayPanel (v ∘ A))).det := by
        rw [← hA, ← hJ]
        exact hm J
      rw [planar_noOrientation _ _ (hm J) ha, planar_noOrientation _ _ hvm hva]
    · exact compare_onePivot _ _ _ _ hA (congrArg Matrix.det (E A J)) ha hi

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.QubitPivot
