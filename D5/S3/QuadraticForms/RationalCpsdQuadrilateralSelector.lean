/- GID: D5/S3/QuadraticForms/RationalCpsdQuadrilateralSelector
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/RationalCpsdQuadrilateralSelector
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal positive-metric three-fiber PSD selector excludes the negative sector of an involutive holonomy and forces irrational rational-loop obstruction. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

open Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false
namespace D5.S3.QuadraticForms.RationalCpsdQuadrilateralSelector

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Flattened quadratic form of a finite block matrix. -/
theorem block_quadratic {k : Type*} [Fintype k]
    (B : Matrix k k (Matrix n n ℝ)) (v : k → n → ℝ) :
    (fun x : k × n => v x.1 x.2) ⬝ᵥ
      (Matrix.comp k k n n ℝ B) *ᵥ (fun x : k × n => v x.1 x.2) =
        ∑ i, ∑ j, v i ⬝ᵥ (B i j *ᵥ v j) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.comp_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Positive-metric form of the actual triangle-123 selector after real star gauge.
The two unmarked couplings are 3/4, with the involution on the 1--2 block. -/
def selectorBlocks (G A : Matrix n n ℝ) (rho : ℝ) :
    Matrix (Fin 3) (Fin 3) (Matrix n n ℝ) :=
  !![G, rho • G, (3/4 : ℝ) • G;
     rho • G, G, (3/4 : ℝ) • (G * A);
     (3/4 : ℝ) • G, (3/4 : ℝ) • (G * A), G]

def selector (G A : Matrix n n ℝ) (rho : ℝ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℝ :=
  Matrix.comp (Fin 3) (Fin 3) n n ℝ (selectorBlocks G A rho)

omit [DecidableEq n] in
/-- The concrete block quadratic form on the negative-sector test vector. -/
theorem negative_sector_value (G A : Matrix n n ℝ) (rho : ℝ)
    (v : n → ℝ) (he : A *ᵥ v = -v) :
    let w : Fin 3 → n → ℝ := ![v, -v, (-3/2 : ℝ) • v]
    (fun x : Fin 3 × n => w x.1 x.2) ⬝ᵥ
      selector G A rho *ᵥ (fun x : Fin 3 × n => w x.1 x.2) =
      (-1/4 - 2 * rho) * (v ⬝ᵥ G *ᵥ v) := by
  dsimp
  unfold selector
  rw [block_quadratic]
  simp [Fin.sum_univ_three, selectorBlocks, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, he, neg_dotProduct, dotProduct_neg,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- A positive-metric PSD selector forces a real involution to be identity. -/
theorem selector_kills_negative (G A : Matrix n n ℝ) (rho : ℝ)
    (hG : G.PosDef) (hr : 0 < rho) (hA : A * A = 1)
    (hPSD : (selector G A rho).PosSemidef) : A = 1 := by
  apply Matrix.mulVec_injective
  funext y
  rw [Matrix.one_mulVec]
  by_contra! hne
  let v : n → ℝ := y - A *ᵥ y
  have hv : v ≠ 0 := by
    intro h
    apply hne
    exact (sub_eq_zero.mp h).symm
  have he : A *ᵥ v = -v := by
    dsimp [v]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
    abel
  let w : Fin 3 → n → ℝ := ![v, -v, (-3/2 : ℝ) • v]
  have hp := hPSD.dotProduct_mulVec_nonneg (fun x : Fin 3 × n => w x.1 x.2)
  have hval := negative_sector_value G A rho v he
  have hq : 0 < v ⬝ᵥ G *ᵥ v := by simpa using hG.dotProduct_mulVec_pos hv
  have hn : (-1/4 - 2*rho) * (v ⬝ᵥ G *ᵥ v) < 0 :=
    mul_neg_of_neg_of_pos (by linarith) hq
  have hh : 0 ≤ (-1/4 - 2*rho) * (v ⬝ᵥ G *ᵥ v) := by
    have hp' : 0 ≤ (fun x : Fin 3 × n => w x.1 x.2) ⬝ᵥ
      selector G A rho *ᵥ (fun x : Fin 3 × n => w x.1 x.2) := by simpa using hp
    exact hval ▸ hp'
  exact (not_lt_of_ge hh) hn

/-- Involutive positive-metric isometries are self-adjoint in that metric, so
the literal block above agrees with the symmetric metric-congruence selector. -/
theorem involution_metric_adjoint (G A : Matrix n n ℝ)
    (hA : A * A = 1) (hIsom : Aᵀ * G * A = G) : Aᵀ * G = G * A := by
  calc
    Aᵀ * G = (Aᵀ * G) * (A * A) := by rw [hA, mul_one]
    _ = (Aᵀ * G * A) * A := by noncomm_ring
    _ = G * A := by rw [hIsom]

/-- A rational loop whose real normalization is an involution cannot satisfy
the literal PSD selector when its squareclass radius is irrational.
The actual rational loop relation, rather than a rational star gauge, is used. -/
theorem no_rational_selected_loop [Nonempty n] (H : Matrix n n ℚ)
    (G A : Matrix n n ℝ) (rho radius : ℝ)
    (hG : G.PosDef) (hr : 0 < rho) (hirr : Irrational radius)
    (hA : A * A = 1) (hPSD : (selector G A rho).PosSemidef)
    (hloop : H.map (Rat.castHom ℝ) = radius • A) : False := by
  have hId := selector_kills_negative G A rho hG hr hA hPSD
  obtain ⟨i⟩ := ‹Nonempty n›
  have hi := congrArg (fun M : Matrix n n ℝ => M i i) hloop
  rw [hId] at hi
  have hv : (H i i : ℝ) = radius := by simpa [Matrix.one_apply] using hi
  exact hirr.ne_rat (H i i) hv.symm

/-- In particular every positive nonsquare rational radius-square is excluded. -/
theorem no_nonsquare_selected_loop [Nonempty n] (H : Matrix n n ℚ)
    (G A : Matrix n n ℝ) (rho : ℝ) (q : ℚ)
    (hq : 0 < q) (hns : ¬ IsSquare q)
    (hG : G.PosDef) (hr : 0 < rho)
    (hA : A * A = 1) (hPSD : (selector G A rho).PosSemidef)
    (hloop : H.map (Rat.castHom ℝ) = Real.sqrt (q : ℝ) • A) : False :=
  no_rational_selected_loop H G A rho (Real.sqrt (q : ℝ)) hG hr
    (irrational_sqrt_ratCast_iff.mpr ⟨hns, hq.le⟩) hA hPSD hloop

/-- A literal positive block contraction with saturated diagonal is a metric isometry. -/
theorem metric_contraction_saturation (W O : Matrix n n ℝ)
    (hW : W.PosDef)
    (hBlock : (Matrix.fromBlocks W (Oᵀ * W) (W * O) W).PosSemidef)
    (hdiag : ∀ i, (Oᵀ * W * O) i i = W i i) :
    Oᵀ * W * O = W := by
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let := Matrix.invertibleOfIsUnitDet W hdet
  have hw : Wᵀ = W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.isHermitian.eq
  have hB : (Oᵀ * W)ᴴ = W * O := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hw,
      Matrix.transpose_transpose]
  have h := (Matrix.PosDef.fromBlocks₂₂ W (Oᵀ * W) hW).mp (hB.symm ▸ hBlock)
  have hprod : Oᵀ * W * W⁻¹ * (W * O) = Oᵀ * W * O := by
    calc
      _ = Oᵀ * (W * W⁻¹) * (W * O) := by noncomm_ring
      _ = _ := by rw [Matrix.mul_nonsing_inv W hdet, mul_one, mul_assoc]
  rw [hB, hprod] at h
  have htr : (W - Oᵀ * W * O).trace = 0 := by
    simp [Matrix.trace, Matrix.sub_apply, hdiag]
  exact (sub_eq_zero.mp (h.trace_eq_zero_iff.mp htr)).symm

/-- Three flat four-cycles force all residual star-gauge transports to coincide
and be involutive. The invertible reverse transports are explicit. -/
theorem three_cycles_force_involution (A B C Ai Ci : Matrix n n ℝ)
    (ha : Ai * A = 1) (hc : C * Ci = 1)
    (h1 : C * A = 1) (h2 : Ci * B = 1) (h3 : B * Ai = 1) :
    B = A ∧ C = A ∧ A * A = 1 := by
  have hBC : B = C := by
    calc
      B = (C * Ci) * B := by rw [hc, one_mul]
      _ = C * (Ci * B) := by rw [mul_assoc]
      _ = C := by rw [h2, mul_one]
  have hBA : B = A := by
    calc
      B = B * (Ai * A) := by rw [ha, mul_one]
      _ = (B * Ai) * A := by rw [mul_assoc]
      _ = A := by rw [h3, one_mul]
  have hCA : C = A := hBC.symm.trans hBA
  exact ⟨hBA, hCA, hCA ▸ h1⟩

/-- Combination of the actual three-cycle equations and literal selector
with a rational nonsquare holonomy. -/
theorem no_nonsquare_three_cycle_loop [Nonempty n] (H : Matrix n n ℚ)
    (G A B C Ai Ci : Matrix n n ℝ) (rho : ℝ) (q : ℚ)
    (hq : 0 < q) (hns : ¬ IsSquare q) (hG : G.PosDef) (hr : 0 < rho)
    (ha : Ai * A = 1) (hc : C * Ci = 1)
    (h1 : C * A = 1) (h2 : Ci * B = 1) (h3 : B * Ai = 1)
    (hPSD : (selector G A rho).PosSemidef)
    (hloop : H.map (Rat.castHom ℝ) = Real.sqrt (q : ℝ) • A) : False :=
  no_nonsquare_selected_loop H G A rho q hq hns hG hr
    (three_cycles_force_involution A B C Ai Ci ha hc h1 h2 h3).2.2 hPSD hloop

end D5.S3.QuadraticForms.RationalCpsdQuadrilateralSelector
