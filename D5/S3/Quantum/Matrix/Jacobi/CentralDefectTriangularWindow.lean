/- GID: D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Triangular-window endpoint probability for the actual central-defect evolution. -/

import D5.S3.Quantum.Matrix.Jacobi.ReflectedSpectralWindow
import D5.S3.Quantum.Matrix.Jacobi.TriangularSpectralWindow

/-! Apply the relative spectral window estimate to the real eigenvector
coefficients of the central square-root-two defect. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
open WithLp Finset
namespace D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow

open CentralSqrtTwoDefectGap ReflectedSpectralWindow TriangularSpectralWindow

/-- The actual endpoint transition of a real symmetric matrix with simple
spectrum and a reflection symmetry has the triangular-window lower bound. -/
theorem reflected_triangular_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : _root_.Matrix ι ι ℝ} (hA : A.IsHermitian)
    (ρ : ι ≃ ι) (hinv : Function.Involutive ρ)
    (hρ : ∀ x y, A (ρ x) (ρ y) = A x y) (x : ι)
    (T δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hgap : ∀ i j, i ≠ j → δ ≤ |hA.eigenvalues i - hA.eigenvalues j|)
    (hT : Real.pi / (δ * Real.sqrt ε) ≤ T) :
    (1-ε)/(Fintype.card ι : ℝ) ≤
      triangularMean T (fun t => ‖evolution A t (ρ x) x‖^2) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have ht : 0 < T := (div_pos Real.pi_pos (mul_pos hδ hs)).trans_le hT
  by_cases hε1 : ε < 1
  swap
  · apply (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
    apply intervalIntegral.integral_nonneg ht.le
    intro t htmem
    exact mul_nonneg (div_nonneg (by linarith [htmem.2]) (sq_nonneg _)) (sq_nonneg _)
  let : Nonempty ι := ⟨x⟩
  have hinj : Function.Injective hA.eigenvalues := by
    intro i j hij
    by_contra hn
    have h := hgap i j hn
    rw [hij, sub_self, abs_zero] at h
    linarith
  let c (j : ι) := ofLp (hA.eigenvectorBasis j) (ρ x) * ofLp (hA.eigenvectorBasis j) x
  have hc : ∑ j, |c j| = 1 := by
    simp only [c, abs_mul, fun j => reflected_entry_abs hA hinj ρ hinv hρ j x, ← sq, sq_abs]
    have h := congrArg (fun M : _root_.Matrix ι ι ℝ => M x x)
      (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, sq] using h
  let D := ∑ j, c j^2
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hcs : 1 ≤ (Fintype.card ι : ℝ)*D := by
    simpa [hc, sq_abs, D] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |c i|))
  have hdiag : 1/(Fintype.card ι : ℝ) ≤ D := (div_le_iff₀ hcard).2 (by simpa [mul_comm] using hcs)
  have hsquare : Real.pi^2 ≤ (δ*T)^2*ε := by
    have hh := (div_le_iff₀ (mul_pos hδ hs)).mp hT
    have hp : Real.pi ≤ (δ*T)*Real.sqrt ε := by linarith only [show T*(δ*Real.sqrt ε) = δ*T*Real.sqrt ε by ring, hh]
    have hh' := pow_le_pow_left₀ Real.pi_pos.le hp 2
    rwa [mul_pow, Real.sq_sqrt hε.le] at hh'
  have herr : Real.pi^2/(δ*T)^2 ≤ ε := (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hsquare)
  have hf : ∀ i j, i ≠ j → δ ≤ |-hA.eigenvalues i - -hA.eigenvalues j| := by
    intro i j hne
    simpa only [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm] using hgap i j hne
  have h := triangular_relative_error (fun j => -hA.eigenvalues j) c T δ ht hδ hf
  have hentry (t : ℝ) :
      ‖evolution A t (ρ x) x‖^2 =
        ∑ i, ∑ j, c i*c j*Real.cos ((-hA.eigenvalues i - -hA.eigenvalues j)*t) := by
    rw [evolution_entry hA, amplitude_energy]
  change |triangularMean T _ - D| ≤ _ * D at h
  have hm : (1-ε)*D ≤ triangularMean T (fun t => ‖evolution A t (ρ x) x‖^2) := by
    have hl := (abs_le.mp h).1
    simp_rw [hentry]
    nlinarith only [hl, mul_le_mul_of_nonneg_right herr hD]
  calc
    _ = (1-ε)*(1/(Fintype.card ι : ℝ)) := by ring
    _ ≤ (1-ε)*D := mul_le_mul_of_nonneg_left hdiag (by linarith)
    _ ≤ _ := hm

/-- The actual central-defect matrix has positive minimum spectral spacing
and the triangular endpoint bound at horizon π/(δ√ε). The explicit
inverse-cubic spacing is supplied by the frozen central gap theorem. -/
theorem central_defect_triangular_average (n : ℕ) (T ε : ℝ) (hε : 0 < ε) :
    letI : Nontrivial (Fin (2 * (n + 1) - 1 + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let A := centralDefect (n+1) (by omega)
    let δ := actualGap (central_hermitian n).eigenvalues
    0 < δ ∧ (2 * Real.sqrt 2 / (1 + Real.sqrt 2)^2) / (n+1 : ℝ)^3 ≤ δ ∧
    (Real.pi / (δ * Real.sqrt ε) ≤ T →
      (1-ε)/(2*(n+1 : ℝ)) ≤
        triangularMean T (fun t => ‖evolution A t (Fin.last _) 0‖^2)) := by
  classical
  let : Nontrivial (Fin (2 * (n + 1) - 1 + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let A := centralDefect (n+1) (by omega)
  let hA : A.IsHermitian := central_hermitian n
  let δ := actualGap hA.eigenvalues
  change 0 < δ ∧ _ ≤ δ ∧ _
  have hchoice : Finset.univ.val.map hA.eigenvalues = A.charpoly.roots := by
    simpa using hA.roots_charpoly_eq_eigenvalues.symm
  have hgap_const : (2 * Real.sqrt 2 / (1 + Real.sqrt 2)^2) / (n+1 : ℝ)^3 ≤ δ := by
    have h := (spectralDifferences hA.eigenvalues).min'_mem (spectralDifferences_nonempty hA.eigenvalues)
    obtain ⟨⟨i,j⟩, hij, heq⟩ := Finset.mem_image.mp h
    have hne : i ≠ j := (Finset.mem_filter.mp hij).2
    change |hA.eigenvalues i - hA.eigenvalues j| = δ at heq
    rw [← heq]
    exact central_spectral_gap n hA.eigenvalues hchoice i j hne
  have hδ : 0 < δ := (by positivity :
    0 < (2 * Real.sqrt 2 / (1 + Real.sqrt 2)^2) / (n+1 : ℝ)^3).trans_le hgap_const
  refine ⟨hδ,hgap_const,fun ht => ?_⟩
  have hgap (i j : Fin (2*(n+1)-1+1)) (hij : i ≠ j) :
      δ ≤ |hA.eigenvalues i - hA.eigenvalues j| :=
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(i,j),by simp [hij],rfl⟩)
  have hcard : (Fintype.card (Fin (2*(n+1)-1+1)) : ℝ) = 2*(n+1 : ℝ) := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega : 1 ≤ 2*(n+1))]
    push_cast
    ring
  have result := reflected_triangular_average hA Fin.revPerm Fin.rev_rev
    (central_reflection n) 0 T δ ε hδ hε hgap ht
  rwa [hcard, show Fin.revPerm (0 : Fin (2*(n+1)-1+1)) = Fin.last _ from by
    apply Fin.ext
    simp] at result

#print axioms reflected_triangular_average
#print axioms central_defect_triangular_average
end D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow
