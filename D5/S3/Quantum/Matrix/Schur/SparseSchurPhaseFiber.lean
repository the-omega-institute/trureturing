/- GID: D5/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Schur/SparseSchurPhaseFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Basis-projector-fixed Kraus channels and exact phase-locking of a finite Schur correlation fibre. -/
import D5.S3.Quantum.Foundation.FiniteKrausChannel

noncomputable section
open scoped BigOperators ComplexOrder Matrix
namespace D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteStateChannel
variable {V R : Type*} [Fintype V] [DecidableEq V] [Fintype R]

def coeff (K : R → Matrix V V ℂ) : Matrix V V ℂ :=
  fun i j => ∑ r, K r i i * star (K r j j)

theorem projector_entry (K : R → Matrix V V ℂ) (i j : V) :
    (∑ r, K r * Matrix.single i i (1 : ℂ) * (K r)ᴴ) j j =
      ∑ r, (Complex.normSq (K r j i) : ℂ) := by
  classical
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.conjTranspose_apply, Complex.star_def]
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.normSq_eq_conj_mul_self]
  simp [mul_ite, ite_and]
  ring

theorem diagonal_of_fixed_projectors (K : R → Matrix V V ℂ)
    (h : ∀ i, ∑ r, K r * Matrix.single i i (1 : ℂ) * (K r)ᴴ =
      Matrix.single i i 1) :
    ∀ r i j, i ≠ j → K r i j = 0 := by
  classical
  intro r i j hij
  have he := congrArg (fun M : Matrix V V ℂ => M i i) (h j)
  rw [projector_entry] at he
  simp [hij, eq_comm] at he
  have hs : ∑ q, Complex.normSq (K q i j) = 0 := by
    apply Complex.ofReal_injective
    push_cast
    simpa using he.symm
  have hz : Complex.normSq (K r i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Complex.normSq_nonneg _)).mp hs r
      (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp hz

theorem kraus_schur_action (K : R → Matrix V V ℂ)
    (h : ∀ r i j, i ≠ j → K r i j = 0) (X : Matrix V V ℂ) :
    ∑ r, K r * X * (K r)ᴴ = coeff K ⊙ X := by
  classical
  have hd (r : R) : K r = Matrix.diagonal (fun i => K r i i) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij, h r i j hij]
  ext i j
  simp only [Matrix.sum_apply, coeff, Matrix.hadamard_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  calc
    (K r * X * (K r)ᴴ) i j =
      (Matrix.diagonal (fun i => K r i i) * X *
        (Matrix.diagonal (fun i => K r i i))ᴴ) i j := by
          rw [← hd r]
    _ = _ := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply,
        ite_mul, mul_ite]
      ring

/-- Actual canonical finite Kraus channel, not an abstract entrywise map. -/
theorem fixed_projector_channel_schur (K : R → Matrix V V ℂ)
    (hK : ∑ r, (K r)ᴴ * K r = 1)
    (h : ∀ i, ∑ r, K r * Matrix.single i i (1 : ℂ) * (K r)ᴴ =
      Matrix.single i i 1) :
    ∃ channel : QuantumChannel V V, ∀ X : Matrix V V ℂ,
      CStarMatrix.ofMatrix.symm
        (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix X)) = coeff K ⊙ X := by
  obtain ⟨channel, hc⟩ := finite_kraus_quantum_channel K hK
  exact ⟨channel, fun X => (hc X).trans
    (kraus_schur_action K (diagonal_of_fixed_projectors K h) X)⟩

/-- Exact scalar phase pinning, with arbitrary nonzero real arc coefficients. -/
theorem phase_pin (z : ℂ) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a^2 + b^2 = 1)
    (hz : Complex.normSq z = 1)
    (h : Complex.normSq ((a : ℂ) + (b : ℂ) * z) = 1) :
    z = Complex.I ∨ z = -Complex.I := by
  have hnorm : z.re^2 + z.im^2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using hz
  have hmix : (a+b*z.re)^2 + (b*z.im)^2 = 1 := by
    simpa [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two] using h
  have hzero : (2*a*b)*z.re = 0 := by
    linear_combination hmix - b^2 * hnorm - hab
  have hre : z.re = 0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have him : z.im ^ 2 = 1 := by simpa [hre] using hnorm
  have hf : (z.im-1)*(z.im+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h1 | h2
  · left; apply Complex.ext
    · simp [hre]
    · simp; linarith
  · right; apply Complex.ext
    · simp [hre]
    · simp; linarith

/-- Faithful finite positive mixtures transfer every linear residual of the
full phase Gram to every phase atom. -/
theorem zero_residual_of_mixture (p : R → ℝ) (hp : ∀ r, 0 < p r)
    (z : R → ℂ) (h : ∑ r, p r * Complex.normSq (z r) = 0) :
    ∀ r, z r = 0 := by
  intro r
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun q _ => mul_nonneg (hp q).le (Complex.normSq_nonneg _))).mp h r (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hp r).ne')

/-- A finite phase mixture with the actual observed weighted Gram residual
locks every atom to the two sign choices, with no floating-point tolerance. -/
theorem locked_phase_atoms (p : R → ℝ) (hp : ∀ r, 0 < p r)
    (z w : R → ℂ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a^2 + b^2 = 1)
    (hz : ∀ r, Complex.normSq (z r) = 1)
    (hw : ∀ r, Complex.normSq (w r) = 1)
    (h : ∑ r, p r * Complex.normSq
      (w r - ((a : ℂ) + (b : ℂ) * z r)) = 0) :
    ∀ r, z r = Complex.I ∨ z r = -Complex.I := by
  intro r
  have he := zero_residual_of_mixture p hp _ h r
  exact phase_pin (z r) a b ha hb hab (hz r) (by rw [← sub_eq_zero.mp he]; exact hw r)


/-- A normalized phase locked to the imaginary axis yields an exact binary
sign. Its product with the conjugate of another locked phase is real. -/
theorem locked_pair_real (z w : ℂ)
    (hz : z = Complex.I ∨ z = -Complex.I)
    (hw : w = Complex.I ∨ w = -Complex.I) :
    ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      z = (a : ℂ) * Complex.I ∧ w = (b : ℂ) * Complex.I ∧
      z * star w = ((a*b : ℝ) : ℂ) := by
  rcases hz with hz | hz <;> rcases hw with hw | hw
  · refine ⟨1,1,Or.inl rfl,Or.inl rfl,?_,?_,?_⟩ <;> simp [hz,hw,Complex.I_mul_I]
  · refine ⟨1,-1,Or.inl rfl,Or.inr rfl,?_,?_,?_⟩ <;> simp [hz,hw,Complex.I_mul_I]
  · refine ⟨-1,1,Or.inr rfl,Or.inl rfl,?_,?_,?_⟩ <;> simp [hz,hw,Complex.I_mul_I]
  · refine ⟨-1,-1,Or.inr rfl,Or.inr rfl,?_,?_,?_⟩ <;> simp [hz,hw,Complex.I_mul_I]

omit [Fintype V] [DecidableEq V] in
/-- The phase-pinned moment matrix has zero imaginary part for every pair,
independent of the number of atoms or weights. -/
theorem locked_mixture_real (p : R → ℝ) (z : R → V → ℂ)
    (h : ∀ r i, z r i = Complex.I ∨ z r i = -Complex.I) :
    ∀ i j, (∑ r, (p r : ℂ) * z r i * star (z r j)).im = 0 := by
  intro i j
  change Complex.imCLM (∑ r, (p r : ℂ) * z r i * star (z r j)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro r _
  obtain ⟨a,b,_,_,_,_,hp⟩ := locked_pair_real (z r i) (z r j) (h r i) (h r j)
  rw [mul_assoc, hp]
  simp [Complex.mul_im]

end D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.projector_entry
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.diagonal_of_fixed_projectors
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.kraus_schur_action
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.fixed_projector_channel_schur
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.phase_pin
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.zero_residual_of_mixture
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.locked_phase_atoms
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.locked_pair_real
#print axioms D5.S3.Quantum.Matrix.Schur.SparseSchurPhaseFiber.locked_mixture_real
