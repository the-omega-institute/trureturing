/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersConstantFaceModes
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal constant flat components force the complementary mode-square identities. -/
import D5.S3.Quantum.FourierCircuit.Axial.KramersTwoChirpInterference
import D5.S3.Quantum.FourierCircuit.KramersTripleVandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
noncomputable section
set_option autoImplicit false
open scoped ComplexConjugate
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersConstantFaceModes
open KramersTwoChirpInterference KramersTripleVandermonde KramersCommonPhaseAutocorrelation

private def unitRow (w : ℂ) (i j : Fin 3) : Fin 3 → ℂ :=
  fun l => if l = 0 then 1 else if l = 1 then w ^ i.val else w ^ j.val

private theorem root_choice (w : ℂ) (i j : Fin 3)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2)
    (hf : cross (unitRow w i j) (unitRow w i j) = 0) :
    ∃ z : ℂ, (z = 1 ∨ z = w ∨ z = w ^ 2) ∧
      ((directedCubeCoefficient (unitRow w i j) w = z ∧
       directedCubeCoefficient (unitRow w i j) (conj w) = 0) ∨
       (directedCubeCoefficient (unitRow w i j) w = 0 ∧
        directedCubeCoefficient (unitRow w i j) (conj w) = z)) := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have hw4 : w ^ 4 = w := by linear_combination w * hw3
  have hw5 : w ^ 5 = w ^ 2 := by linear_combination w ^ 2 * hw3
  have hw6 : w ^ 6 = 1 := by linear_combination (w ^ 3 + 1) * hw3
  have hw7 : w ^ 7 = w := by linear_combination w * hw6
  have hw8 : w ^ 8 = w ^ 2 := by linear_combination w ^ 2 * hw6
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; norm_num at hw
  fin_cases i <;> fin_cases j
  · norm_num [unitRow,cross] at hf
  · refine ⟨w,Or.inr (Or.inl rfl),Or.inl ⟨?_,?_⟩⟩
    all_goals norm_num [unitRow,directedCubeCoefficient,hcw,map_pow]
    all_goals ring_nf
    all_goals simp only [*]
    all_goals first | linear_combination hw | ring
  · refine ⟨w ^ 2,Or.inr (Or.inr rfl),Or.inr ⟨?_,?_⟩⟩
    all_goals norm_num [unitRow,directedCubeCoefficient,hcw,map_pow]
    all_goals ring_nf
    all_goals simp only [*]
    all_goals first | linear_combination hw | ring
  · refine ⟨w ^ 2,Or.inr (Or.inr rfl),Or.inl ⟨?_,?_⟩⟩
    all_goals norm_num [unitRow,directedCubeCoefficient,hcw,map_pow]
    all_goals ring_nf
    all_goals simp only [*]
    all_goals linear_combination hw
  · refine ⟨1,Or.inl rfl,Or.inr ⟨?_,?_⟩⟩
    all_goals norm_num [unitRow,directedCubeCoefficient,hcw,map_pow]
    all_goals ring_nf
    all_goals simp only [*]
    all_goals first | linear_combination hw | ring
  · have h : (3:ℂ) * w ^ 2 = 0 := by
      norm_num [unitRow,cross,hcw,map_pow] at hf
      ring_nf at hf
      simp only [hw5] at hf
      linear_combination hf
    exact False.elim ((mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) (pow_ne_zero _ hw0)) h)
  · refine ⟨w,Or.inr (Or.inl rfl),Or.inr ⟨?_,?_⟩⟩
    all_goals norm_num [unitRow,directedCubeCoefficient,hcw,map_pow]
    all_goals ring_nf
    all_goals simp only [*]
    all_goals linear_combination hw
  · have h : (3:ℂ) * w = 0 := by
      norm_num [unitRow,cross,hcw,map_pow] at hf
      ring_nf at hf
      simp only [hw4] at hf
      linear_combination hf
    exact False.elim ((mul_ne_zero (by norm_num : (3:ℂ) ≠ 0) hw0) h)
  · refine ⟨1,Or.inl rfl,Or.inl ⟨?_,?_⟩⟩
    all_goals norm_num [unitRow,directedCubeCoefficient,hcw,map_pow]
    all_goals ring_nf
    all_goals simp only [*]
    all_goals first | linear_combination hw | ring

/-- The actual constant flat component has a single Fourier mode:
the square of its two directed mode - mass difference is the fourth
power of its literal common squared mass, including zero support. -/
theorem constant_flat_mode_square (w : ℂ) (a : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwn : Complex.normSq w = 1)
    (hm : ∀ i, Complex.normSq (a i) = Complex.normSq (a 0))
    (hf : cross a a = 0) :
    (Complex.normSq (directedCubeCoefficient a w) -
      Complex.normSq (directedCubeCoefficient a (conj w))) ^ 2 =
        (Complex.normSq (a 0)) ^ 4 := by
  by_cases hz : a 0 = 0
  · have ha : ∀ i, a i = 0 := by
      intro i
      apply Complex.normSq_eq_zero.mp
      rw [hm,hz]
      simp
    simp [directedCubeCoefficient,ha]
  · obtain ⟨e,he0,he⟩ := constant_flat_phase_roots w a hw hz hm hf
    let u := unitRow w (e 1) (e 2)
    have ha : ∀ i, a i = a 0 * u i := by
      intro i
      rw [he i]
      fin_cases i <;> simp [u,unitRow,he0]
    have hu0 : u 0 = 1 := by simp [u,unitRow]
    have hcross : cross a a = (Complex.normSq (a 0):ℂ) * cross u u := by
      calc
        _ = (a 0 * conj (a 0)) * cross u u := by
          unfold cross
          rw [ha 1,ha 2,hu0]
          simp only [map_mul,map_one,mul_one,one_mul]
          ring
        _ = _ := by rw [Complex.mul_conj]
    have hfu : cross u u = 0 := by
      rw [hf] at hcross
      have hn : (Complex.normSq (a 0):ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Complex.normSq_pos.mpr hz))
      exact (mul_eq_zero.mp hcross.symm).resolve_left hn
    have hcoef (v : ℂ) : directedCubeCoefficient a v =
        (Complex.normSq (a 0):ℂ) * directedCubeCoefficient u v := by
      calc
        _ = (a 0 * conj (a 0)) * directedCubeCoefficient u v := by
          unfold directedCubeCoefficient
          rw [ha 1,ha 2,hu0]
          simp only [map_mul,map_one,mul_one,one_mul]
          ring
        _ = _ := by rw [Complex.mul_conj]
    obtain ⟨z,hz',hmodes⟩ := root_choice w (e 1) (e 2) hw hcw hfu
    have hnz : Complex.normSq z = 1 := by
      rcases hz' with h|h|h
      · simp [h]
      · rw [h,hwn]
      · rw [h,pow_two,Complex.normSq_mul,hwn]
        norm_num
    change (directedCubeCoefficient u w = z ∧ directedCubeCoefficient u (conj w) = 0) ∨
      (directedCubeCoefficient u w = 0 ∧ directedCubeCoefficient u (conj w) = z) at hmodes
    rw [hcoef w,hcoef (conj w),Complex.normSq_mul,Complex.normSq_mul,
      Complex.normSq_ofReal]
    rcases hmodes with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp [h1,h2,hnz]
      ring
    · simp [h1,h2,hnz]
      ring


/-- Actual complementary constant component rows supply both signed
mode - square identities used in the pure - face dichotomy. -/
theorem constant_complementary_mode_squares (w : ℂ) (a b : Fin 3 → ℂ)
    (hw : w ^ 2 + w + 1 = 0) (hcw : conj w = w ^ 2) (hwn : Complex.normSq w = 1)
    (hm : ∀ i, Complex.normSq (a i) = Complex.normSq (a 0))
    (hu : ∀ i, Complex.normSq (a i) + Complex.normSq (b i) = 1)
    (ha : cross a a = 0) (hb : cross b b = 0) :
    (Complex.normSq (directedCubeCoefficient a w) -
      Complex.normSq (directedCubeCoefficient a (conj w))) ^ 2 =
        (Complex.normSq (a 0)) ^ 4 ∧
    (Complex.normSq (directedCubeCoefficient b w) -
      Complex.normSq (directedCubeCoefficient b (conj w))) ^ 2 =
        (1 - Complex.normSq (a 0)) ^ 4 := by
  have hmb : ∀ i, Complex.normSq (b i) = Complex.normSq (b 0) := by
    intro i
    linarith only [hu i,hu 0,hm i]
  have hb0 : Complex.normSq (b 0) = 1 - Complex.normSq (a 0) := by
    linarith only [hu 0]
  refine ⟨constant_flat_mode_square w a hw hcw hwn hm ha,?_⟩
  rw [← hb0]
  exact constant_flat_mode_square w b hw hcw hwn hmb hb

#print axioms constant_complementary_mode_squares

#print axioms constant_flat_mode_square

end D5.S3.Quantum.FourierCircuit.Axial.KramersConstantFaceModes
