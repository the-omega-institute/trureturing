/- GID: D5/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Jacobi/CentralDefectTriangularWindow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Triangular-window endpoint probability for the actual central-defect evolution. -/

import D5.S3.Quantum.Matrix.Jacobi.ReflectedSpectralWindow
import D5.S3.Quantum.Matrix.Jacobi.TriangularSpectralWindow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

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

private theorem alternating_square (i : ℕ) : ((-1 : ℝ)^i)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

private theorem orthogonal_alternating_rows (m : ℕ) (hm : 0 < m) :
    ∃ (Q : _root_.Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (x y : Fin (2*m)),
      x ≠ y ∧ Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧
        ∀ j, Q y j * Q x j = (-1 : ℝ)^j.val / (2*m : ℕ) := by
  classical
  let N := 2*m
  let x : Fin N := ⟨0, by dsimp [N]; omega⟩
  let y : Fin N := ⟨1, by dsimp [N]; omega⟩
  have hxy : x ≠ y := by
    intro h
    have := congrArg Fin.val h
    contradiction
  let r := Real.sqrt N
  have hN : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have hr : r^2 = (N : ℝ) := Real.sq_sqrt hN.le
  let a : EuclideanSpace ℝ (Fin N) := toLp 2 (fun _ => 1 / r)
  let b : EuclideanSpace ℝ (Fin N) := toLp 2 (fun j => (-1)^j.val / r)
  have ha : inner ℝ a a = 1 := by
    change (∑ _ : Fin N, (1/r)*(1/r)) = 1
    rw [div_mul_div_comm, one_mul, ← sq, hr]
    simp [hN.ne']
  have hb : inner ℝ b b = 1 := by
    change (∑ j : Fin N, ((-1:ℝ)^j.val/r)*((-1:ℝ)^j.val/r)) = 1
    simp_rw [div_mul_div_comm, ← sq, alternating_square, hr]
    simp [hN.ne']
  have hab : inner ℝ a b = 0 := by
    change (∑ j : Fin N, ((-1:ℝ)^j.val/r)*(1/r)) = 0
    simp_rw [div_mul_div_comm, mul_one, ← sq, hr, ← sum_div]
    rw [Fin.sum_neg_one_pow, ite_eq_left (even_two_mul m), zero_div]
  let v (i : Fin N) := if i = y then b else a
  let s : Set (Fin N) := {x, y}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
    rcases (show i = x ∨ i = y by simpa [s] using hi) with rfl | rfl <;>
      rcases (show j = x ∨ j = y by simpa [s] using hj) with rfl | rfl <;>
      simp only [Set.domRestrict, v, ite_eq_right hxy, ite_eq_left rfl, ha, hb, hab, hba,
        Subtype.ext_iff, hxy, hxy.symm, ite_false, ite_true]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let std := EuclideanSpace.basisFun (Fin N) ℝ
  let P := std.toBasis.toMatrix B
  let Q := P.transpose
  have hP (i j : Fin N) : P i j = B j i := rfl
  have h₁ : P.transpose * P = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      std.toMatrix_orthonormalBasis_conjTranspose_mul_self B
  have h₂ : P * P.transpose = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      std.toMatrix_orthonormalBasis_self_mul_conjTranspose B
  refine ⟨Q, x, y, hxy, ?_, ?_, fun j => ?_⟩
  · simpa [Q] using h₂
  · simpa [Q] using h₁
  · change P j y * P j x = _
    rw [hP, hP, hB x (by simp [s]), hB y (by simp [s])]
    simp only [v, ite_eq_right hxy, ite_eq_left rfl, a, b, ofLp_toLp, div_mul_div_comm,
      mul_one, ← sq, hr, N]

private theorem conjugated_evolution_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : _root_.Matrix ι ι ℝ) (h₁ : Q.transpose * Q = 1) (h₂ : Q * Q.transpose = 1)
    (freq : ι → ℝ) (x y : ι) (t : ℝ) :
    evolution (Q * _root_.Matrix.diagonal freq * Q.transpose) t y x =
      ∑ j, ((Q y j * Q x j : ℝ) : ℂ) * Complex.exp ((-freq j * t : ℝ) * Complex.I) := by
  let f : _root_.Matrix ι ι ℝ →+* _root_.Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  let U : (_root_.Matrix ι ι ℂ)ˣ :=
    ⟨f Q, f Q.transpose, by rw [← map_mul, h₂, map_one], by rw [← map_mul, h₁, map_one]⟩
  let z : ℂ := -Complex.I * (t : ℂ)
  have hdiag : f (_root_.Matrix.diagonal freq) = _root_.Matrix.diagonal (fun j => (freq j : ℂ)) :=
    Matrix.diagonal_map (map_zero _)
  have hs : z • f (_root_.Matrix.diagonal freq) =
      _root_.Matrix.diagonal (fun j => ((-freq j * t : ℝ) : ℂ) * Complex.I) := by
    rw [hdiag]
    ext i j
    by_cases h : i = j
    · subst j
      simp [z]
      ring
    · simp [h]
  unfold evolution
  change (NormedSpace.exp (z • f (Q * _ * Q.transpose))) y x = _
  rw [map_mul, map_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
  change (NormedSpace.exp ((U : _root_.Matrix ι ι ℂ) * (z • f (_root_.Matrix.diagonal freq)) *
    (↑U⁻¹ : _root_.Matrix ι ι ℂ))) y x = _
  rw [Matrix.exp_units_conj, hs, Matrix.exp_diagonal, Pi.exp_def]
  change (f Q * _root_.Matrix.diagonal
    (fun j => NormedSpace.exp (((-freq j * t : ℝ) : ℂ) * Complex.I)) * f Q.transpose) y x = _
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal]
  change (Q y j : ℂ) * NormedSpace.exp (((-freq j * t : ℝ) : ℂ) * Complex.I) *
      (Q x j : ℂ) = _
  rw [← Complex.exp_eq_exp_ℂ]
  push_cast
  ring

set_option maxHeartbeats 500000 in
/-- The coefficient π² is sharp for the transition between distinct coordinates
of a real symmetric matrix with simple spectrum consisting of consecutive integers. -/
theorem triangular_matrix_coefficient_sharp (C : ℝ) (hC : C < Real.pi^2) :
    ∃ m : ℕ, 0 < m ∧
      ∃ (A Q : _root_.Matrix (Fin (2*m)) (Fin (2*m)) ℝ) (x y : Fin (2*m)),
        x ≠ y ∧ A.IsSymm ∧ Q.transpose * Q = 1 ∧
        A = Q * _root_.Matrix.diagonal (fun i => (i.val : ℝ)) * Q.transpose ∧
        A.charpoly.roots = Finset.univ.val.map (fun i : Fin (2*m) => (i.val : ℝ)) ∧
        let c (i : Fin (2*m)) := Q y i * Q x i
        let D := ∑ i, c i^2
        let M := triangularMean Real.pi (fun t => ‖evolution A t y x‖^2)
        D = 1 / (2*m : ℕ) ∧ C * D < Real.pi^2 * (D - M) := by
  classical
  obtain ⟨m, hm, hmodal⟩ := triangular_coefficient_sharp C hC
  obtain ⟨Q, x, y, hxy, h₁, h₂, hrow⟩ := orthogonal_alternating_rows m hm
  let N := 2*m
  let f (i : Fin N) : ℝ := i.val
  let a (i : Fin N) : ℝ := (-1)^i.val
  let A := Q * _root_.Matrix.diagonal f * Q.transpose
  have hsym : A.IsSymm := by
    change A.transpose = A
    simp [A, Matrix.transpose_mul, mul_assoc]
  have hroots : A.charpoly.roots = Finset.univ.val.map f := by
    have hchar : A.charpoly = (_root_.Matrix.diagonal f).charpoly := by
      change (Q * _root_.Matrix.diagonal f * Q.transpose).charpoly = _
      rw [Matrix.charpoly_mul_comm, ← mul_assoc, h₁, one_mul]
    rw [hchar, Matrix.charpoly_diagonal]
    change ((Finset.univ.val.map (fun i => Polynomial.X - Polynomial.C (f i))).prod).roots = _
    simpa only [Multiset.map_map, Function.comp_apply] using
      Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
  let c (i : Fin N) := Q y i * Q x i
  let D := ∑ i, c i^2
  let M := triangularMean Real.pi (fun t => ‖evolution A t y x‖^2)
  let E (t : ℝ) := ∑ i, ∑ j, a i*a j*Real.cos ((f i-f j)*t)
  have hN : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by dsimp [N]; omega)
  have ha : (∑ i, a i^2) = (N : ℝ) := by simp [a, alternating_square]
  have hscale : D = (∑ i, a i^2) / (N : ℝ)^2 := by
    simp only [D, c, hrow, div_pow, ← sum_div, a, N]
  have henergy (t : ℝ) : ‖evolution A t y x‖^2 = E t / (N : ℝ)^2 := by
    have hE : ‖evolution A t y x‖^2 =
        ∑ i, ∑ j, c i*c j*Real.cos ((-f i - -f j)*t) := by
      rw [← amplitude_energy, conjugated_evolution_entry Q h₁ h₂]
      rfl
    have hphase (i j : Fin N) :
        Real.cos ((-f i - -f j)*t) = Real.cos ((f i - f j)*t) := by
      rw [show (-f i - -f j)*t = -((f i - f j)*t) by ring, Real.cos_neg]
    rw [hE]
    simp only [E, c, hrow, hphase, a, N, sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [div_mul_div_comm, div_mul_eq_mul_div, ← sq]
  have hM : M = triangularMean Real.pi E / (N : ℝ)^2 := by
    simp_rw [M, henergy, triangularMean, ← mul_div_assoc]
    exact intervalIntegral.integral_div _ _
  refine ⟨m, hm, A, Q, x, y, hxy, hsym, h₁, rfl, hroots, ?_, ?_⟩
  · change D = 1 / (N : ℝ)
    rw [hscale, ha]
    field_simp
  · change C * D < Real.pi^2 * (D - M)
    rw [hscale, hM, ← sub_div, ← mul_div_assoc, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hmodal (by positivity)

#print axioms triangular_matrix_coefficient_sharp
#print axioms reflected_triangular_average
#print axioms central_defect_triangular_average
end D5.S3.Quantum.Matrix.Jacobi.CentralDefectTriangularWindow
