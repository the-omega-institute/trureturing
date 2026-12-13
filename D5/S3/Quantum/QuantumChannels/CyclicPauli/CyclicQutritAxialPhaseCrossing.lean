/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicQutritAxialPhaseCrossing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The axial prescribed-kernel Choi minimum has a unique phase zero at coupling minus four over twenty-one. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritPrescribedKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Matrix
open scoped ComplexOrder

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli.QutritKernelPhase.Axial

noncomputable def phaseKernel (z : ℂ) : Site → ℂ :=
  let r : ℂ := (↑((Real.sqrt 5)⁻¹ : ℝ) : ℂ)
  ![r, z * r, 0, 0]

theorem phaseKernel_mulVec {B : Matrix Site Site ℂ} {z : ℂ} :
    B *ᵥ phaseKernel z = 0 ↔ ∀ i, B i 0 = -(z * B i 1) := by
  let r : ℂ := (↑((Real.sqrt 5)⁻¹ : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
  have h (i : Site) : (B *ᵥ phaseKernel z) i = (B i 0 + z * B i 1) * r := by
    simp [phaseKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_four, r]
    ring
  constructor
  · intro hB i
    have heq := (h i).symm.trans (congrFun hB i)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp heq).resolve_right hr)
  · intro hB
    funext i
    simp [h, hB i]

noncomputable def phaseCubic (ρ x : ℝ) : ℝ :=
  x ^ 3 + (2/5) * x ^ 2 + (-(173/100) + ρ/2) * x - 16/25

private noncomputable def score (B : Matrix Site Site ℂ) : ℝ := -(pairing sector2 B).re / 2

private noncomputable def centralScore (z a b g : ℂ) : ℝ :=
  2 * Complex.normSq (z*a) - Complex.normSq a - Complex.normSq (z*b) -
    Complex.normSq (z*a+b+2*g)/2 + Complex.normSq (a+z*b)/2

private noncomputable def centralNorm (a b g : ℂ) : ℝ :=
  5 * Complex.normSq a + 5 * Complex.normSq b + 2 * Complex.normSq g

private noncomputable def tripleScore (z y v x : ℂ) : ℝ :=
  (Complex.normSq (v-x) - Complex.normSq (y-z*x))/2

private noncomputable def tripleNorm (y v x : ℂ) : ℝ :=
  Complex.normSq y + Complex.normSq v + 5 * Complex.normSq x

private theorem normSq_sub_le (a b : ℂ) :
    Complex.normSq (a-b) ≤ 2 * (Complex.normSq a + Complex.normSq b) := by
  have h := Complex.normSq_nonneg (a+b)
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at *
  nlinarith only [h]

private theorem tripleScore_le (z y v x : ℂ) :
    tripleScore z y v x ≤ tripleNorm y v x := by
  unfold tripleScore tripleNorm
  linarith only [normSq_sub_le v x, Complex.normSq_nonneg (y-z*x),
    Complex.normSq_nonneg y, Complex.normSq_nonneg x]

private theorem phaseScore_decompose {z : ℂ} {B : Matrix Site Site ℂ}
    (hB : B *ᵥ phaseKernel z = 0) :
    score B =
      centralScore z (B 0 1) (B 1 1) ((B 2 2 + B 3 3)/2) +
      tripleScore z (B 0 2) (B 1 2) (B 2 1) +
      tripleScore z (B 0 3) (B 1 3) (B 3 1) +
      Complex.normSq (B 2 3 - B 3 2)/2 := by
  have hcol := phaseKernel_mulVec.mp hB
  have hs := sector_square_completion 0 B
  simp only [zero_mul, zero_sub] at hs
  unfold score
  rw [show -(pairing sector2 B).re / 2 = -((pairing sector2 B).re / 2) by ring, hs]
  norm_num [centralScore, tripleScore, weightedFrobSq, mixedSq, mixedSkewSq,
    tripletSkewSq, signedTrace, hcol, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.div_re, Complex.div_im]
  ring

private theorem phaseNorm_decompose {z : ℂ} {B : Matrix Site Site ℂ}
    (hB : B *ᵥ phaseKernel z = 0) (hz : Complex.normSq z = 4) :
    frobSq B =
      centralNorm (B 0 1) (B 1 1) ((B 2 2 + B 3 3)/2) +
      2 * Complex.normSq ((B 2 2 - B 3 3)/2) +
      tripleNorm (B 0 2) (B 1 2) (B 2 1) +
      tripleNorm (B 0 3) (B 1 3) (B 3 1) +
      Complex.normSq (B 2 3) + Complex.normSq (B 3 2) := by
  have hcol := phaseKernel_mulVec.mp hB
  norm_num [frobSq, centralNorm, tripleNorm, Fin.sum_univ_four, hcol,
    Complex.normSq_neg, Complex.normSq_mul, hz]
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.div_re, Complex.div_im]
  ring

/-- Schur completion of the twice-score pencil in the independent endpoint audit coordinates. -/
private theorem central_gap (x : ℝ) (z a b g : ℂ) (hz : Complex.normSq z = 4) :
    let G : ℝ := 4*x+4
    let P : ℝ := G*(10*x+5)-4
    let K : ℂ := (G : ℂ)*(z - star z) - 4*z
    G*P*(2*(x*centralNorm a b g-centralScore z a b g)) =
      P*Complex.normSq ((G : ℂ)*g + 2*z*a + 2*b) +
      Complex.normSq ((P : ℂ)*b + K*a) +
      G*(400*phaseCubic ((z^2).re/25) x)*Complex.normSq a := by
  dsimp only
  norm_num [centralNorm, centralScore, phaseCubic, Complex.normSq_mul, hz, pow_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  simp only [Complex.normSq_apply] at hz
  linear_combination (norm := ring)
    ((4*x+4)*((4*x+4)*(10*x+5)-4) * (b.re*b.re + b.im*b.im) -
      (4*x+4)*(120*x^2+228*x+68) * (a.re*a.re + a.im*a.im)) * hz

private theorem pencil_pos {x : ℝ} (hx : 1 < x) :
    0 < 4*x+4 ∧ 0 < (4*x+4)*(10*x+5)-4 := by
  constructor
  · linarith
  · nlinarith only [hx, mul_pos (sub_pos.mpr hx) (sub_pos.mpr hx)]

private theorem centralScore_le {x : ℝ} {z : ℂ} (hx : 1 < x)
    (hz : Complex.normSq z = 4) (hC : 0 ≤ phaseCubic ((z^2).re/25) x) (a b g : ℂ) :
    centralScore z a b g ≤ x * centralNorm a b g := by
  let G : ℝ := 4*x+4
  let P : ℝ := G*(10*x+5)-4
  let K : ℂ := (G : ℂ)*(z - star z) - 4*z
  obtain ⟨hG, hP⟩ := pencil_pos hx
  have he := central_gap x z a b g hz
  change G*P*(2*(x*centralNorm a b g-centralScore z a b g)) =
    P*Complex.normSq ((G : ℂ)*g + 2*z*a + 2*b) +
    Complex.normSq ((P : ℂ)*b + K*a) +
    G*(400*phaseCubic ((z^2).re/25) x)*Complex.normSq a at he
  have hprod : 0 ≤ G*P*(2*(x*centralNorm a b g-centralScore z a b g)) := by
    rw [he]
    exact add_nonneg (add_nonneg (mul_nonneg hP.le (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)) (mul_nonneg (mul_nonneg hG.le
        (mul_nonneg (by norm_num) hC)) (Complex.normSq_nonneg _))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right hprod (mul_pos hG hP)) (by norm_num))

private theorem score_le_of_cubic_nonneg {x : ℝ} {z : ℂ} {B : Matrix Site Site ℂ}
    (hx : 1 < x) (hz : Complex.normSq z = 4) (hB : B *ᵥ phaseKernel z = 0)
    (hC : 0 ≤ phaseCubic ((z^2).re/25) x) : score B ≤ x * frobSq B := by
  rw [phaseScore_decompose hB, phaseNorm_decompose hB hz, mul_add, mul_add, mul_add,
    mul_add, mul_add]
  have hscale (n : ℝ) (hn : 0 ≤ n) : n ≤ x * n := by
    simpa using mul_le_mul_of_nonneg_right hx.le hn
  have hn (y v w : ℂ) : 0 ≤ tripleNorm y v w := by
    unfold tripleNorm
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  linarith only [centralScore_le hx hz hC (B 0 1) (B 1 1) ((B 2 2 + B 3 3)/2),
    (tripleScore_le z (B 0 2) (B 1 2) (B 2 1)).trans (hscale _ (hn _ _ _)),
    (tripleScore_le z (B 0 3) (B 1 3) (B 3 1)).trans (hscale _ (hn _ _ _)),
    hscale _ (Complex.normSq_nonneg (B 2 3)), hscale _ (Complex.normSq_nonneg (B 3 2)),
    normSq_sub_le (B 2 3) (B 3 2),
    mul_nonneg (show 0 ≤ x by linarith) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (Complex.normSq_nonneg ((B 2 2 - B 3 3)/2)))]

private def centralTest (z a b g : ℂ) : Matrix Site Site ℂ :=
  !![-(z*a), a, 0, 0; -(z*b), b, 0, 0; 0, 0, g, 0; 0, 0, 0, g]

private theorem centralTest_kernel (z a b g : ℂ) :
    centralTest z a b g *ᵥ phaseKernel z = 0 := by
  apply phaseKernel_mulVec.mpr
  intro i
  fin_cases i <;> simp [centralTest]

private theorem centralTest_rank {z a b g : ℂ} (ha : a ≠ 0) (hg : g ≠ 0) :
    (centralTest z a b g).rank = 3 := by
  let left : Matrix Site (Fin 3) ℂ := !![a, 0, 0; b, 0, 0; 0, g, 0; 0, 0, g]
  let right : Matrix (Fin 3) Site ℂ := !![-z, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  have hfactor : left * right = centralTest z a b g := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [left, right, centralTest, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]
  have hupper : (centralTest z a b g).rank ≤ 3 := by
    rw [← hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  let rows : Fin 3 → Site := ![0, 2, 3]
  let cols : Fin 3 → Site := ![1, 2, 3]
  have hminor := Matrix.rank_submatrix_le (centralTest z a b g) rows cols
  have hdet : ((centralTest z a b g).submatrix rows cols).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simpa [Matrix.submatrix_apply, rows, cols, centralTest] using
      mul_ne_zero (mul_ne_zero ha hg) hg
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hminor
  exact le_antisymm hupper hminor

private theorem centralTest_values {z : ℂ} (hz : Complex.normSq z = 4) (a b g : ℂ) :
    frobSq (centralTest z a b g) = centralNorm a b g ∧
    score (centralTest z a b g) = centralScore z a b g := by
  have hB := centralTest_kernel z a b g
  have hg : (g+g)/2 = g := by ring
  constructor
  · rw [phaseNorm_decompose hB hz]
    simp [centralTest, hg, tripleNorm]
  · rw [phaseScore_decompose hB]
    simp [centralTest, hg, tripleScore]

private theorem root_attained_at_rank_three {x : ℝ} {z : ℂ} (hx : 1 < x)
    (hz : Complex.normSq z = 4) (hC : phaseCubic ((z^2).re/25) x = 0) :
    ∃ B : Matrix Site Site ℂ, B.rank = 3 ∧
      B *ᵥ phaseKernel z = 0 ∧ frobSq B = 1 ∧ score B = x := by
  let G : ℝ := 4*x+4
  let P : ℝ := G*(10*x+5)-4
  let K : ℂ := (G : ℂ)*(z - star z) - 4*z
  let a : ℂ := (G : ℂ)*(P : ℂ)
  let b : ℂ := -(G : ℂ)*K
  let g : ℂ := -2*z*(P : ℂ)+2*K
  obtain ⟨hG, hP⟩ := pencil_pos hx
  have hapos : 0 < Complex.normSq a := by
    dsimp only [a]
    rw [← Complex.ofReal_mul, Complex.normSq_ofReal]
    exact mul_pos (mul_pos hG hP) (mul_pos hG hP)
  have hN : 0 < centralNorm a b g := by
    unfold centralNorm
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hapos)
        (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
  let r := (Real.sqrt (centralNorm a b g))⁻¹
  let A := centralTest z ((r : ℂ)*a) ((r : ℂ)*b) ((r : ℂ)*g)
  obtain ⟨hAn, hAs⟩ := centralTest_values hz ((r : ℂ)*a) ((r : ℂ)*b) ((r : ℂ)*g)
  have hr : r^2 * centralNorm a b g = 1 := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have hunit : frobSq A = 1 := by
    rw [show frobSq A = centralNorm ((r : ℂ)*a) ((r : ℂ)*b) ((r : ℂ)*g) from hAn, ← hr]
    simp only [centralNorm, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  have hfirst : (G : ℂ)*((r : ℂ)*g) + 2*z*((r : ℂ)*a) + 2*((r : ℂ)*b) = 0 := by
    dsimp only [a, b, g]
    ring
  have hsecond : (P : ℂ)*((r : ℂ)*b) + K*((r : ℂ)*a) = 0 := by
    dsimp only [a, b]
    ring
  have he := central_gap x z ((r : ℂ)*a) ((r : ℂ)*b) ((r : ℂ)*g) hz
  change G*P*(2*(x*centralNorm ((r : ℂ)*a) ((r : ℂ)*b) ((r : ℂ)*g) -
    centralScore z ((r : ℂ)*a) ((r : ℂ)*b) ((r : ℂ)*g))) = _ at he
  change _ = P*Complex.normSq ((G : ℂ)*((r : ℂ)*g) + 2*z*((r : ℂ)*a) + 2*((r : ℂ)*b)) +
    Complex.normSq ((P : ℂ)*((r : ℂ)*b) + K*((r : ℂ)*a)) +
    G*(400*phaseCubic ((z^2).re/25) x)*Complex.normSq ((r : ℂ)*a) at he
  simp only [hfirst, hsecond, hC, Complex.normSq_zero, mul_zero, zero_mul, add_zero,
    ← hAn, ← hAs] at he
  change G*P*(2*(x*frobSq A-score A)) = 0 at he
  rw [hunit, mul_one] at he
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcastG : ‖(G : ℂ)‖ = G := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
  have hcastP : ‖(P : ℂ)‖ = P := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP]
  have hK : ‖K‖ ≤ (2 * G + 4) * ‖z‖ := by
    have hsub : ‖z - star z‖ ≤ 2 * ‖z‖ := by
      calc
        _ ≤ ‖z‖ + ‖star z‖ := norm_sub_le _ _
        _ = _ := by rw [norm_star, two_mul]
    dsimp only [K]
    calc
      _ ≤ ‖(G : ℂ) * (z - star z)‖ + ‖(4 : ℂ) * z‖ := norm_sub_le _ _
      _ = G * ‖z - star z‖ + 4 * ‖z‖ := by rw [norm_mul, hcastG, norm_mul, Complex.norm_ofNat]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsub hG.le]
  have hmargin : 2 * G + 4 < P := by
    dsimp only [P]
    have hGh : 8 < G := by dsimp only [G]; linarith only [hx]
    nlinarith only [hGh, mul_pos (sub_pos.mpr hx) hG]
  have hg : g ≠ 0 := by
    intro hzero
    have hk : K = z * (P : ℂ) := by
      dsimp only [g] at hzero
      linear_combination hzero / 2
    rw [hk, norm_mul, hcastP] at hK
    have hstrict := mul_lt_mul_of_pos_left hmargin hnz
    nlinarith only [hK, hstrict]
  have ha : a ≠ 0 := fun hzero => hapos.ne' (by rw [hzero, Complex.normSq_zero])
  have hr0 : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr hN))
  have hrank : A.rank = 3 := centralTest_rank (mul_ne_zero hr0 ha) (mul_ne_zero hr0 hg)
  refine ⟨A, hrank, centralTest_kernel _ _ _ _, hunit, ?_⟩
  have hzero := (mul_eq_zero.mp he).resolve_left (mul_pos hG hP).ne'
  change score A = x
  linarith only [hzero]

private theorem root_mem_scores {x : ℝ} {z : ℂ} (hx : 1 < x)
    (hz : Complex.normSq z = 4) (hC : phaseCubic ((z^2).re/25) x = 0) :
    x ∈ rightKernelScores (phaseKernel z) := by
  obtain ⟨B, _, hB, hunit, hscore⟩ := root_attained_at_rank_three hx hz hC
  exact ⟨B, hB, hunit, hscore⟩

private theorem phaseCubic_root_order {ρ L x : ℝ} (hL : 0 < L) (hx : 0 < x)
    (hroot : phaseCubic ρ L = 0) :
    (0 < phaseCubic ρ x ↔ L < x) ∧ (phaseCubic ρ x = 0 ↔ L = x) ∧
      (phaseCubic ρ x < 0 ↔ x < L) := by
  have hfactor : phaseCubic ρ x =
      (x-L) * (x*(x+L+2/5) + 16/(25*L)) := by
    have hne : L ≠ 0 := hL.ne'
    unfold phaseCubic at *
    field_simp
    linear_combination 25000*x*hroot
  have hp : 0 < x*(x+L+2/5) + 16/(25*L) := by positivity
  rw [hfactor]
  exact ⟨(mul_pos_iff_of_pos_right hp).trans sub_pos,
    ⟨fun h => (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hp.ne')).symm,
      fun h => by rw [h, sub_self, zero_mul]⟩,
    by rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hp, neg_pos, sub_neg]⟩

theorem phase_invariant (z : ℂ) :
    relativePhase (phaseKernel z) = (z^2).re/25 := by
  let r := (Real.sqrt 5)⁻¹
  have hr : r^2 = (1/5 : ℝ) := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have hrc : (r : ℂ)^2 = (1/5 : ℂ) := by
    rw [← Complex.ofReal_pow, hr]
    norm_num
  have hb : tripletBilinear (phaseKernel z) = z^2/5 := by
    simp only [tripletBilinear, Fin.sum_univ_three]
    have h₁ : phaseKernel z (0 : Fin 3).succ = z * (r : ℂ) := by simp [phaseKernel, r]
    have h₂ : phaseKernel z (1 : Fin 3).succ = 0 := by simp [phaseKernel]
    have h₃ : phaseKernel z (2 : Fin 3).succ = 0 := by simp [phaseKernel]
    rw [h₁, h₂, h₃, mul_pow, hrc]
    ring
  rw [relativePhase, hb, show phaseKernel z 0 = (r : ℂ) by simp [phaseKernel, r],
    Complex.star_def, Complex.conj_ofReal, hrc]
  norm_num [Complex.mul_re, Complex.div_re]
  ring

theorem phaseCubic_threshold (ρ : ℝ) :
    phaseCubic ρ (21/16) = (21/32)*(ρ + 4037/67200) := by
  unfold phaseCubic
  ring

/-- The greatest actual score is the positive root of the phase cubic.
The interval follows from the sign change at scores one and two. -/
theorem actual_score_cubic {z : ℂ} (hz : Complex.normSq z = 4) :
    ∃ L ∈ Set.Ioo (1 : ℝ) 2, IsGreatest (rightKernelScores (phaseKernel z)) L ∧
      phaseCubic (relativePhase (phaseKernel z)) L = 0 := by
  let ρ := (z^2).re/25
  have hρ : -(4/25) ≤ ρ ∧ ρ ≤ 4/25 := by
    dsimp only [ρ]
    simp only [pow_two, Complex.mul_re, Complex.normSq_apply] at *
    constructor <;> nlinarith only [hz, sq_nonneg z.re, sq_nonneg z.im]
  have h1 : phaseCubic ρ 1 < 0 := by unfold phaseCubic; linarith only [hρ.2]
  have h2 : 0 < phaseCubic ρ 2 := by unfold phaseCubic; linarith only [hρ.1]
  have hcont : Continuous (phaseCubic ρ) := by unfold phaseCubic; fun_prop
  obtain ⟨L, hL, hroot⟩ :=
    intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (phaseCubic ρ 1) (phaseCubic ρ 2) from ⟨h1.le, h2.le⟩)
  have hlo : 1 < L := lt_of_le_of_ne hL.1 (fun h => h1.ne (h ▸ hroot))
  have hhi : L < 2 := lt_of_le_of_ne hL.2 (fun h => h2.ne' (h ▸ hroot))
  refine ⟨L, ⟨hlo, hhi⟩, ⟨root_mem_scores hlo hz hroot, ?_⟩, ?_⟩
  · rintro v ⟨B, hB, hunit, hv⟩
    change score B = v at hv
    have h := score_le_of_cubic_nonneg hlo hz hB hroot.ge
    simpa only [hunit, mul_one, hv] using h
  · simpa only [phase_invariant] using hroot

/-- The best score along the axial arc is attained by a test of exact rank three. -/
theorem exists_rank_three_score_maximizer {z : ℂ} (hz : Complex.normSq z = 4) :
    ∃ B : Matrix Site Site ℂ, B.rank = 3 ∧ B *ᵥ phaseKernel z = 0 ∧ frobSq B = 1 ∧
      IsGreatest (rightKernelScores (phaseKernel z)) (-(pairing sector2 B).re / 2) := by
  obtain ⟨L, hL, hg, hroot⟩ := actual_score_cubic hz
  rw [phase_invariant] at hroot
  obtain ⟨B, hrank, hker, hunit, hscore⟩ := root_attained_at_rank_three hL.1 hz hroot
  change -(pairing sector2 B).re / 2 = L at hscore
  exact ⟨B, hrank, hker, hunit, hscore ▸ hg⟩

noncomputable def physicalMinimum (z : ℂ) : ℝ :=
  (21/16 - sSup (rightKernelScores (phaseKernel z)))/21

/-- At physical coupling −4/21 both orientations have the same attained minimum.
Its sign is the sign of the canonical relative phase minus the exact threshold. -/
theorem physical_threshold {z : ℂ} (hz : Complex.normSq z = 4) (c : Bool) :
    let m := physicalMinimum z
    let ρ := relativePhase (phaseKernel z)
    IsLeast (rightKernelPairings c (4/21) (phaseKernel z)) (m : ℂ) ∧
      (0 < m ↔ -(4037/67200) < ρ) ∧ (m = 0 ↔ ρ = -(4037/67200)) ∧
      (m < 0 ↔ ρ < -(4037/67200)) := by
  dsimp only
  obtain ⟨L, hL, hg, hroot⟩ := actual_score_cubic hz
  have hm : physicalMinimum z = (21/16 - L)/21 := by
    unfold physicalMinimum
    rw [hg.csSup_eq]
  have hs := phaseCubic_root_order (show 0 < L from lt_trans zero_lt_one hL.1)
    (by norm_num : (0:ℝ) < 21/16) hroot
  rw [phaseCubic_threshold] at hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have ht := sharp_transported_pairing c (u := 4/21) (by norm_num) hg
    rw [hm, show (21/16-L)/21 = (1-4*(4/21)*L)/16 by ring]
    exact ht
  · rw [hm, div_pos_iff_of_pos_right (by norm_num), sub_pos, ← hs.1,
      mul_pos_iff_of_pos_left (by norm_num)]
    constructor <;> intro h <;> linarith only [h]
  · rw [hm, div_eq_zero_iff, or_iff_left (by norm_num : (21:ℝ) ≠ 0), sub_eq_zero,
      eq_comm, ← hs.2.1, mul_eq_zero, or_iff_right (by norm_num : (21/32:ℝ) ≠ 0)]
    constructor <;> intro h <;> linarith only [h]
  · rw [hm, div_lt_iff₀ (by norm_num), zero_mul, sub_neg, ← hs.2.2]
    constructor <;> intro h
    · linarith only [h]
    · linarith only [h]

/-- Exact endpoint intervals in score and normalized Choi units. -/
theorem independent_endpoint_intervals :
    ∃ Lr Li : ℝ,
      IsGreatest (rightKernelScores (phaseKernel 2)) Lr ∧
      IsGreatest (rightKernelScores (phaseKernel (2*Complex.I))) Li ∧
      Lr ∈ Set.Ioo (1279/1000) (32/25) ∧ Li ∈ Set.Ioo (1327/1000) (166/125) ∧
      physicalMinimum 2 ∈ Set.Ioo (13/8400) (67/42000) ∧
      physicalMinimum (2*Complex.I) ∈ Set.Ioo (-(31/42000)) (-(29/42000)) := by
  obtain ⟨Lr, hLr, hr, hCr⟩ := actual_score_cubic (z := 2)
    (by norm_num [Complex.normSq_apply])
  obtain ⟨Li, hLi, hi, hCi⟩ := actual_score_cubic (z := 2*Complex.I)
    (by norm_num [Complex.normSq_mul, Complex.normSq_apply])
  have hρr : relativePhase (phaseKernel 2) = 4/25 := by
    rw [phase_invariant]
    norm_num
  have hρi : relativePhase (phaseKernel (2*Complex.I)) = -(4/25) := by
    rw [phase_invariant, mul_pow, Complex.I_sq]
    norm_num
  rw [hρr] at hCr
  rw [hρi] at hCi
  have bound {ρ L a b : ℝ} (hL : L ∈ Set.Ioo 1 2) (hC : phaseCubic ρ L = 0)
      (ha : 0 < a) (hb : 0 < b) (hla : phaseCubic ρ a < 0) (hub : 0 < phaseCubic ρ b) :
      L ∈ Set.Ioo a b :=
    ⟨(phaseCubic_root_order (lt_trans zero_lt_one hL.1) ha hC).2.2.mp hla,
      (phaseCubic_root_order (lt_trans zero_lt_one hL.1) hb hC).1.mp hub⟩
  have hbr : Lr ∈ Set.Ioo (1279/1000) (32/25) :=
    bound hLr hCr (by norm_num) (by norm_num) (by norm_num [phaseCubic]) (by norm_num [phaseCubic])
  have hbi : Li ∈ Set.Ioo (1327/1000) (166/125) :=
    bound hLi hCi (by norm_num) (by norm_num) (by norm_num [phaseCubic]) (by norm_num [phaseCubic])
  refine ⟨Lr, Li, hr, hi, hbr, hbi, ?_, ?_⟩
  · unfold physicalMinimum
    rw [hr.csSup_eq]
    exact ⟨by linarith only [hbr.2], by linarith only [hbr.1]⟩
  · unfold physicalMinimum
    rw [hi.csSup_eq]
    exact ⟨by linarith only [hbi.2], by linarith only [hbi.1]⟩

noncomputable def angleParameter (θ : ℝ) : ℂ :=
  2 * Complex.exp ((θ : ℂ) * Complex.I)

private theorem angleParameter_re (θ : ℝ) : (angleParameter θ).re = 2 * Real.cos θ := by
  simp [angleParameter, Complex.mul_re, Complex.exp_ofReal_mul_I_re]

private theorem angleParameter_im (θ : ℝ) : (angleParameter θ).im = 2 * Real.sin θ := by
  simp [angleParameter, Complex.mul_im, Complex.exp_ofReal_mul_I_im]

private theorem angleParameter_normSq (θ : ℝ) : Complex.normSq (angleParameter θ) = 4 := by
  rw [Complex.normSq_apply, angleParameter_re, angleParameter_im]
  nlinarith only [Real.cos_sq_add_sin_sq θ]

theorem angle_invariant (θ : ℝ) :
    relativePhase (phaseKernel (angleParameter θ)) = (4/25) * Real.cos (2*θ) := by
  rw [phase_invariant, pow_two, Complex.mul_re, angleParameter_re, angleParameter_im,
    Real.cos_two_mul']
  ring

noncomputable def crossingAngle : ℝ := Real.arccos (-(4037/10752))/2

theorem crossingAngle_mem : crossingAngle ∈ Set.Ioo (0 : ℝ) (Real.pi/2) := by
  unfold crossingAngle
  exact ⟨half_pos (Real.arccos_pos.mpr (by norm_num)),
    (div_lt_div_iff_of_pos_right (by norm_num)).mpr (Real.arccos_lt_pi.mpr (by norm_num))⟩

/-- The signs on the entire real-to-imaginary arc in both orientations, with an exact zero. -/
theorem angle_crossing {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi/2)) (c : Bool) :
    let z := angleParameter θ
    let m := physicalMinimum z
    IsLeast (rightKernelPairings c (4/21) (phaseKernel z)) (m : ℂ) ∧
      (0 < m ↔ θ < crossingAngle) ∧ (m = 0 ↔ θ = crossingAngle) ∧
      (m < 0 ↔ crossingAngle < θ) := by
  dsimp only
  obtain ⟨hmin, hpos, hzero, hneg⟩ := physical_threshold (angleParameter_normSq θ) c
  rw [angle_invariant] at hpos hzero hneg
  have hstar : Real.cos (2*crossingAngle) = -(4037/10752) := by
    rw [show 2*crossingAngle = Real.arccos (-(4037/10752)) by unfold crossingAngle; ring]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hθ' : 2*θ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hs' : 2*crossingAngle ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by linarith only [crossingAngle_mem.1], by linarith only [crossingAngle_mem.2]⟩
  have hposAngle :
      (4/25)*Real.cos (2*crossingAngle) < (4/25)*Real.cos (2*θ) ↔ θ < crossingAngle := by
    rw [mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 4/25),
      Real.strictAntiOn_cos.lt_iff_gt hs' hθ', mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  have hnegAngle :
      (4/25)*Real.cos (2*θ) < (4/25)*Real.cos (2*crossingAngle) ↔ crossingAngle < θ := by
    rw [mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 4/25),
      Real.strictAntiOn_cos.lt_iff_gt hθ' hs', mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  have hρstar : (4/25)*Real.cos (2*crossingAngle) = -(4037/67200) := by rw [hstar]; norm_num
  have hzeroAngle : (4/25)*Real.cos (2*θ) = (4/25)*Real.cos (2*crossingAngle) ↔
      θ = crossingAngle := by
    constructor
    · intro h
      exact le_antisymm (le_of_not_gt fun h' => (ne_of_lt (hnegAngle.mpr h')) h)
        (le_of_not_gt fun h' => (ne_of_lt (hposAngle.mpr h')) h.symm)
    · rintro rfl
      rfl
  rw [hρstar] at hposAngle hnegAngle hzeroAngle
  exact ⟨hmin, hpos.trans hposAngle, hzero.trans hzeroAngle, hneg.trans hnegAngle⟩

/-- An exact-rank-three physical test attains the prescribed-kernel minimum
at coupling −4/21 in either orientation. -/
theorem physical_rank_three_attainment {z : ℂ} (hz : Complex.normSq z = 4) (c : Bool) :
    ∃ B : Matrix Site Site ℂ,
      let A := unitFrame c * B * (unitFrame c)ᴴ
      B *ᵥ phaseKernel z = 0 ∧ A.rank = 3 ∧ frobSq A = 1 ∧
        pairing (normalizedChoi c (-(4/21))) A = (physicalMinimum z : ℂ) ∧
        IsLeast (rightKernelPairings c (4/21) (phaseKernel z)) (physicalMinimum z : ℂ) := by
  obtain ⟨B, hrank, hker, hnorm, hscore⟩ := exists_rank_three_score_maximizer hz
  obtain ⟨hArank, hAnorm, hpair⟩ := normalized_rank_test_transport c (-(4/21)) B
  refine ⟨B, hker, hArank.trans hrank, hAnorm.trans hnorm, ?_, (physical_threshold hz c).1⟩
  rw [hpair, hnorm, physicalMinimum, hscore.csSup_eq]
  congr 1
  ring

#print axioms physical_rank_three_attainment
#print axioms actual_score_cubic
#print axioms physical_threshold
#print axioms independent_endpoint_intervals
#print axioms angle_crossing

end D5.S3.Quantum.QuantumChannels.CyclicPauli.QutritKernelPhase.Axial

#print axioms D5.S3.Quantum.QuantumChannels.CyclicPauli.QutritKernelPhase.Axial.exists_rank_three_score_maximizer
