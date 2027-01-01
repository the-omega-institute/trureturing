/- GID: D5/S3/QuadraticForms/NineCpsdComplexBridge
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdComplexBridge
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact positive realification and trace Gram transport, equality of the actual complex and real order-nine CPSD cones, and complex nonclosedness. -/
import D5.S3.QuadraticForms.NineCpsdNonclosure
import D5.S3.LinearAlgebra.Matrix.ComplexRealification
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped Matrix MatrixOrder ComplexOrder BigOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace D5.S3.QuadraticForms.NineCpsdComplexBridge
open OmegaMath.ComplexRealification NineCpsdRecovery NineCpsdNonclosure
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem realificationPsd (A : Matrix n n ℂ) (h : A.PosSemidef) : (realification A).PosSemidef := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  have hB' : A=Bᴴ*B := hB
  rw [hB', realification_mul, realification_conjTranspose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem realificationTrace (A : Matrix n n ℂ) : (realification A).trace=2*A.trace.re := by
  simp [Matrix.trace,Matrix.diag,realification,Fintype.sum_sum_type,Complex.re_sum]
  ring

def complexTraceGram (A : Fin 9→Matrix n n ℂ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => (A i*A j).trace.re

def realGramFactor (A : Matrix n n ℂ) : Matrix (n⊕n) (n⊕n) ℝ :=
  ((Real.sqrt 2)⁻¹:ℝ) • realification A

theorem realGramFactorPsd (A : Matrix n n ℂ) (h : A.PosSemidef) : (realGramFactor A).PosSemidef :=
  (realificationPsd A h).smul (by positivity)

theorem realGramFactor_trace (A B : Matrix n n ℂ) :
    (realGramFactor A*realGramFactor B).trace=(A*B).trace.re := by
  rw [realGramFactor,realGramFactor,Matrix.smul_mul,Matrix.mul_smul,← realification_mul,
    Matrix.trace_smul,Matrix.trace_smul,realificationTrace,smul_eq_mul,smul_eq_mul]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn := ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))
  field_simp [hn]
  rw [hs]

theorem complexGramRealization (A : Fin 9→Matrix n n ℂ) (hA : ∀ i,(A i).PosSemidef) :
    ∃ B : Fin 9→Matrix (n⊕n) (n⊕n) ℝ, (∀ i,(B i).PosSemidef) ∧ traceGram B=complexTraceGram A := by
  refine ⟨fun i => realGramFactor (A i),fun i => realGramFactorPsd (A i) (hA i),?_⟩
  ext i j
  exact realGramFactor_trace (A i) (A j)

theorem complexGramForcesRational (A : Fin 9→Matrix n n ℂ) (t : ℝ)
    (hA : ∀ i,(A i).PosSemidef) (h : NineGramConditions (complexTraceGram A) t) : ¬ Irrational t := by
  obtain ⟨B,hB,hGram⟩ := complexGramRealization A hA
  rw [← hGram] at h
  exact gramForcesRational B t hB h



theorem complexificationPsd (A : Matrix n n ℝ) (h : A.PosSemidef) :
    (A.map Complex.ofRealHom).PosSemidef := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  have hB' : A=Bᴴ*B := hB
  rw [hB',Matrix.map_mul,Matrix.conjTranspose_map Complex.ofRealHom (by intro x; simp)]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem complexificationTraceGram (A : Fin 9→Matrix n n ℝ) :
    complexTraceGram (fun i => (A i).map Complex.ofRealHom)=traceGram A := by
  ext i j
  change (((A i).map Complex.ofRealHom*(A j).map Complex.ofRealHom).trace).re=(A i*A j).trace
  rw [← Matrix.map_mul]
  simp [Matrix.trace,Matrix.diag,Complex.re_sum]

theorem hermitianTraceReal (A B : Matrix n n ℂ) (ha : A.IsHermitian) (hb : B.IsHermitian) :
    ((A*B).trace.re:ℂ)=(A*B).trace := by
  have hh := Matrix.trace_conjTranspose (A*B)
  rw [Matrix.conjTranspose_mul,ha.eq,hb.eq,Matrix.trace_mul_comm] at hh
  have him := congrArg Complex.im hh
  simp at him
  apply Complex.ext
  · simp
  · simp
    linarith

/-- Order-nine trace Grams of nine complex Hermitian PSD matrices of arbitrary finite size. -/
def ComplexCpsd9 : Set Gram9 := {G | ∃ d : ℕ, ∃ A : Fin 9→Matrix (Fin d) (Fin d) ℂ,
  (∀ i,(A i).PosSemidef) ∧ complexTraceGram A=G}

theorem realComplexCpsd9Eq : RealCpsd9=ComplexCpsd9 := by
  ext G
  constructor
  · intro hG
    obtain ⟨d,A,hA,rfl⟩ := hG
    exact ⟨d,fun i => (A i).map Complex.ofRealHom,fun i => complexificationPsd (A i) (hA i),complexificationTraceGram A⟩
  · intro hG
    obtain ⟨d,A,hA,rfl⟩ := hG
    obtain ⟨B,hB,hGram⟩ := complexGramRealization A hA
    let e : Fin d ⊕ Fin d ≃ Fin (d+d) := finSumFinEquiv
    let C : Fin 9→Matrix (Fin (d+d)) (Fin (d+d)) ℝ := fun i => (B i).submatrix e.symm e.symm
    refine ⟨d+d,C,fun i => (hB i).submatrix e.symm,?_⟩
    rw [← hGram]
    ext i j
    change ((B i).submatrix e.symm e.symm*(B j).submatrix e.symm e.symm).trace=(B i*B j).trace
    rw [Matrix.submatrix_mul_equiv]
    simp only [Matrix.trace,Matrix.diag,Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => (B i*B j) k k)

theorem complexCpsd9NotClosed : ¬ IsClosed ComplexCpsd9 := by
  rw [← realComplexCpsd9Eq]
  exact realCpsd9NotClosed

end D5.S3.QuadraticForms.NineCpsdComplexBridge
