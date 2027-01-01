/- GID: D5/S3/QuadraticForms/NineCpsdWeightedPair
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdWeightedPair
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal two-row weighted tetris projections and irrational finite projection-trace obstruction for the order-nine CPSD nonclosure construction. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
open Matrix
noncomputable section
set_option autoImplicit false
namespace D5.S3.QuadraticForms.NineCpsdWeightedPair
def firstCol (x y t : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt x * Real.sqrt t, Real.sqrt y * Real.sqrt (1-t)]
def secondRaw (x y t : ℝ) : Fin 2 → ℝ :=
  ![-(Real.sqrt x * Real.sqrt (1-t)), Real.sqrt y * Real.sqrt t]
def outer (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec v v

theorem firstNorm (x y t : ℝ) (hx : 0≤x) (hy : 0≤y) (ht : 0≤t) (ht' : t≤1) :
    firstCol x y t ⬝ᵥ firstCol x y t = x*t+y*(1-t) := by
  rw [dotProduct, Fin.sum_univ_two]
  simp [firstCol, mul_pow, ← pow_two, Real.sq_sqrt hx, Real.sq_sqrt hy,
    Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]

theorem secondNorm (x y t : ℝ) (hx : 0≤x) (hy : 0≤y) (ht : 0≤t) (ht' : t≤1) :
    secondRaw x y t ⬝ᵥ secondRaw x y t = x*(1-t)+y*t := by
  rw [dotProduct, Fin.sum_univ_two]
  simp [secondRaw, mul_pow, ← pow_two, Real.sq_sqrt hx, Real.sq_sqrt hy,
    Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]

theorem outerSymm (v : Fin 2 → ℝ) : (outer v)ᵀ=outer v := by
  ext i j
  simp [outer,vecMulVec, mul_comm]

theorem outerPos (v : Fin 2 → ℝ) : (outer v).PosSemidef := by
  simpa [outer] using Matrix.posSemidef_vecMulVec_self_star v

theorem outerSquare (v : Fin 2 → ℝ) :
    outer v * outer v = (v ⬝ᵥ v) • outer v := by
  unfold outer
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec, mul_left_comm]

theorem rowSum (x y t : ℝ) (hx : 0≤x) (hy : 0≤y) (ht : 0≤t) (ht' : t≤1) :
    outer (firstCol x y t)+outer (secondRaw x y t)=Matrix.diagonal ![x,y] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [outer,vecMulVec,firstCol,secondRaw, mul_pow, ← pow_two,
      Real.sq_sqrt hx, Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]
    ring
  · simp [outer,vecMulVec,firstCol,secondRaw]
    ring
  · simp [outer,vecMulVec,firstCol,secondRaw]
    ring
  · simp [outer,vecMulVec,firstCol,secondRaw, mul_pow, ← pow_two,
      Real.sq_sqrt hy, Real.sq_sqrt ht, Real.sq_sqrt (sub_nonneg.mpr ht')]
    ring

theorem weightedPair (x y t w : ℝ) (hx : 0≤x) (hy : 0≤y) (ht : 0≤t) (ht' : t≤1)
    (hw : 0<w) (hSum : x+y=1+w) (hFirst : x*t+y*(1-t)=1) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
    Pᵀ=P ∧ Qᵀ=Q ∧ P.PosSemidef ∧ Q.PosSemidef ∧ P*P=P ∧ Q*Q=Q ∧
    P+w • Q=Matrix.diagonal ![x,y] := by
  let u := firstCol x y t
  let v := secondRaw x y t
  have hu : u ⬝ᵥ u = 1 := (firstNorm x y t hx hy ht ht').trans hFirst
  have hv : v ⬝ᵥ v = w := by
    dsimp [v]
    rw [secondNorm x y t hx hy ht ht']
    linarith
  refine ⟨outer u, w⁻¹ • outer v, outerSymm u, ?_, outerPos u, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul,outerSymm]
  · exact (outerPos v).smul (inv_nonneg.mpr hw.le)
  · rw [outerSquare,hu,one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, outerSquare, hv, smul_smul, smul_smul]
    have hw0 : w≠0 := ne_of_gt hw
    congr 1
    field_simp
  · rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hw), one_smul]
    exact rowSum x y t hx hy ht ht'


theorem normalPair (x : ℝ) (hx : 0≤x) (hx2 : x≤2) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      Pᵀ=P ∧ Qᵀ=Q ∧ P.PosSemidef ∧ Q.PosSemidef ∧ P*P=P ∧ Q*Q=Q ∧
      P+Q=Matrix.diagonal ![x,2-x] := by
  obtain ⟨P,Q,hP,hQ,hp,hq,hi,hj,hs⟩ :=
    weightedPair x (2-x) (1/2) 1 hx (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by ring) (by ring)
  exact ⟨P,Q,hP,hQ,hp,hq,hi,hj,by simpa using hs⟩

theorem highPair (x : ℝ) (hx : 0≤x) (hx1 : x≤1) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      Pᵀ=P ∧ Qᵀ=Q ∧ P.PosSemidef ∧ Q.PosSemidef ∧ P*P=P ∧ Q*Q=Q ∧
      P+(5/4:ℝ) • Q=Matrix.diagonal ![x,9/4-x] := by
  have hd : (0:ℝ)<9/4-2*x := by linarith
  let t := (5/4-x)/(9/4-2*x)
  have ht : 0≤t := div_nonneg (by linarith) hd.le
  have ht' : t≤1 := (div_le_one hd).2 (by linarith)
  apply weightedPair x (9/4-x) t (5/4) hx (by linarith) ht ht' (by norm_num) (by ring)
  have htMul : (9/4-2*x)*t=5/4-x := by
    dsimp [t]
    rw [← mul_div_assoc, mul_comm (9/4-2*x), mul_div_cancel_right₀ _ (ne_of_gt hd)]
  linarith [htMul]

theorem integerTraceOfIdempotent {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (h : P*P=P) : ∃ k : ℕ, P.trace=(k:ℝ) := by
  classical
  have hi : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin'=P.toLin'
    rw [← Matrix.toLin'_mul,h]
  have hp := (LinearMap.isProj_range_iff_isIdempotentElem P.toLin').2 hi
  refine ⟨Module.finrank ℝ (LinearMap.range P.toLin'),?_⟩
  rw [← Matrix.trace_toLin'_eq]
  exact hp.trace

theorem irrationalWeightedSumImpossible {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A B C D E : Matrix n n ℝ) (t : ℝ)
    (ha : A*A=A) (hb : B*B=B) (hc : C*C=C) (hd : D*D=D) (he : E*E=E)
    (hSum : (4:ℝ) • (A+B+C+D)+(5:ℝ) • E = (8+t/2) • (1:Matrix n n ℝ)) :
    ¬ Irrational t := by
  intro ht
  obtain ⟨a,ha'⟩ := integerTraceOfIdempotent A ha
  obtain ⟨b,hb'⟩ := integerTraceOfIdempotent B hb
  obtain ⟨c,hc'⟩ := integerTraceOfIdempotent C hc
  obtain ⟨d,hd'⟩ := integerTraceOfIdempotent D hd
  obtain ⟨e,he'⟩ := integerTraceOfIdempotent E he
  have ht' := congrArg Matrix.trace hSum
  simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    ha',hb',hc',hd',he'] at ht'
  let k : ℕ := Fintype.card n
  have hk : (0:ℝ)<k := by exact_mod_cast Fintype.card_pos
  have hneq : (k:ℝ)≠0 := ne_of_gt hk
  apply ht.ne_rational (2*(4*((a:ℤ)+b+c+d)+5*e)-16*(k:ℤ)) (k:ℤ)
  push_cast
  field_simp [hneq]
  dsimp [k] at *
  linarith

end D5.S3.QuadraticForms.NineCpsdWeightedPair
