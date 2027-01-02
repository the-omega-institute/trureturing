/- GID: D5/S3/QuadraticForms/NineCpsdRecovery
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/NineCpsdRecovery
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite real CPSD Gram recovery on arbitrary singular common support via literal PSD zero products and diagonal inverse normalization; irrational weighted parameter is impossible. -/
import D5.S3.QuadraticForms.NineCpsdWeightedPair
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators Matrix MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
namespace D5.S3.QuadraticForms.NineCpsdRecovery
open NineCpsdWeightedPair
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem zeroTracePsd (A B : Matrix n n ℝ) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (htrace : (A*B).trace=0) : A*B=0 := by
  obtain ⟨X,hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  have hX' : A=Xᴴ*X := hX
  have hY' : B=Yᴴ*Y := hY
  have hz : ((X*Yᴴ)ᴴ*(X*Yᴴ)).trace=0 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    calc (Y*Xᴴ*(X*Yᴴ)).trace = (Y*(Xᴴ*(X*Yᴴ))).trace := by simp [mul_assoc]
         _ = ((Xᴴ*(X*Yᴴ))*Y).trace := Matrix.trace_mul_comm _ _
         _ = 0 := by rw [hX',hY'] at htrace; simpa [mul_assoc] using htrace
  have hxy := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
  calc A*B=Xᴴ*(X*Yᴴ)*Y := by rw [hX',hY']; simp [mul_assoc]
       _=0 := by rw [hxy,mul_zero,zero_mul]

variable {ι : Type*} [Fintype ι]
def comb (A : ι → Matrix n n ℝ) (c : ι → ℝ) : Matrix n n ℝ := ∑ i,c i • A i

theorem gramZeroRelation (A : ι → Matrix n n ℝ) (c : ι → ℝ)
    (hs : ∀ i,(A i)ᵀ=A i)
    (hz : ∑ i,∑ j,c i*c j*(A i*A j).trace=0) : comb A c=0 := by
  have hc : (comb A c)ᵀ=comb A c := by simp [comb,Matrix.transpose_sum,Matrix.transpose_smul,hs]
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,hc]
  unfold comb
  rw [Matrix.sum_mul, Matrix.trace_sum]
  convert hz using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Matrix.trace_smul,mul_assoc,mul_left_comm]

-- Diagonal normalization: from SB=B²=BS, with diagonal S,
-- the pseudoinverse commutes and kills the zero rows of the PSD B.
def inverseDiagonal (s : n → ℝ) : Matrix n n ℝ := diagonal (fun i => (s i)⁻¹)
def supportDiagonal (s : n → ℝ) : Matrix n n ℝ := diagonal (fun i => if s i=0 then 0 else 1)

theorem inverseDiagonal_mul (s : n → ℝ) : inverseDiagonal s * diagonal s=supportDiagonal s := by
  rw [inverseDiagonal, supportDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : s i=0 <;> simp [h]

theorem inverseDiagonal_comm (s : n → ℝ) (B : Matrix n n ℝ)
    (h : diagonal s * B=B*diagonal s) : inverseDiagonal s * B=B*inverseDiagonal s := by
  ext i j
  simp only [inverseDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal] at hij
  by_cases hEq : s i=s j
  · rw [hEq,mul_comm]
  · have hb : B i j=0 := by
      apply (mul_eq_zero.mp (show (s i-s j)*B i j=0 by linear_combination hij)).resolve_left
      exact sub_ne_zero.mpr hEq
    simp [hb]

theorem supportDiagonal_fix (s : n → ℝ) (B : Matrix n n ℝ)
    (hz : ∀ i j, s i=0 → B i j=0) : supportDiagonal s * B=B := by
  ext i j
  simp only [supportDiagonal,Matrix.diagonal_mul]
  by_cases h : s i=0 <;> simp [h,hz i j]

theorem normalizedDiagonalIdempotent (s : n → ℝ) (B : Matrix n n ℝ)
    (h1 : diagonal s * B=B*B) (h2 : B * diagonal s=B*B)
    (hz : ∀ i j,s i=0 → B i j=0) :
    (inverseDiagonal s*B)*(inverseDiagonal s*B)=inverseDiagonal s*B := by
  have hc := inverseDiagonal_comm s B (h1.trans h2.symm)
  calc (inverseDiagonal s*B)*(inverseDiagonal s*B) = inverseDiagonal s*(B*inverseDiagonal s)*B := by noncomm_ring
       _=inverseDiagonal s*(inverseDiagonal s*B)*B := by rw [hc]
       _=inverseDiagonal s*(inverseDiagonal s*(B*B)) := by noncomm_ring
       _=inverseDiagonal s*(inverseDiagonal s*(diagonal s*B)) := by rw [h1]
       _=inverseDiagonal s*((inverseDiagonal s*diagonal s)*B) := by noncomm_ring
       _=inverseDiagonal s*B := by rw [inverseDiagonal_mul,supportDiagonal_fix s B hz]


theorem zeroRowOfSquare (s : n → ℝ) (B : Matrix n n ℝ) (hs : Bᵀ=B)
    (h1 : diagonal s*B=B*B) (i j : n) (hi : s i=0) : B i j=0 := by
  have hsij (k : n) : B k i=B i k := congrFun (congrFun hs i) k
  have h := congrFun (congrFun h1 i) i
  rw [Matrix.diagonal_mul,hi,zero_mul] at h
  simp only [Matrix.mul_apply,hsij] at h
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (B i k))).mp h.symm j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hj).elim id id

theorem diagonalIdempotent (s : n → ℝ) (B : Matrix n n ℝ) (hs : Bᵀ=B)
    (h1 : diagonal s*B=B*B) (h2 : B*diagonal s=B*B) :
    (inverseDiagonal s*B)*(inverseDiagonal s*B)=inverseDiagonal s*B :=
  normalizedDiagonalIdempotent s B h1 h2 (zeroRowOfSquare s B hs h1)

theorem supportDiagonal_idem (s : n→ℝ) : supportDiagonal s*supportDiagonal s=supportDiagonal s := by
  unfold supportDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h:s i=0 <;> simp [h]

theorem supportDiagonal_trace_pos (s : n→ℝ) (h : s≠0) : 0<(supportDiagonal s).trace := by
  rw [supportDiagonal,Matrix.trace_diagonal]
  obtain ⟨i,hi⟩ : ∃ i,s i≠0 := by
    by_contra! hn
    exact h (funext hn)
  apply Finset.sum_pos' (fun j _ => by split <;> norm_num)
  exact ⟨i,Finset.mem_univ i,by simp [hi]⟩

theorem irrationalIdempotentSupport (A B C D E H : Matrix n n ℝ) (t : ℝ)
    (ha : A*A=A) (hb : B*B=B) (hc : C*C=C) (hd : D*D=D) (he : E*E=E)
    (hh : H*H=H) (hpos : 0<H.trace)
    (hSum : (4:ℝ) • (A+B+C+D)+(5:ℝ) • E = (8+t/2) • H) : ¬ Irrational t := by
  intro ht
  obtain ⟨a,ha'⟩ := integerTraceOfIdempotent A ha
  obtain ⟨b,hb'⟩ := integerTraceOfIdempotent B hb
  obtain ⟨c,hc'⟩ := integerTraceOfIdempotent C hc
  obtain ⟨d,hd'⟩ := integerTraceOfIdempotent D hd
  obtain ⟨e,he'⟩ := integerTraceOfIdempotent E he
  obtain ⟨k,hk'⟩ := integerTraceOfIdempotent H hh
  have ht' := congrArg Matrix.trace hSum
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,ha',hb',hc',hd',he',hk'] at ht'
  rw [hk'] at hpos
  apply ht.ne_rational (2*(4*((a:ℤ)+b+c+d)+5*e)-16*(k:ℤ)) (k:ℤ)
  push_cast
  field_simp [ne_of_gt hpos]
  linarith


theorem weightedNonzeroSupportImpossible (S : Matrix n n ℝ) (F : Fin 5→Matrix n n ℝ) (t : ℝ)
    (hS : S.IsHermitian) (hSn : S≠0) (hs : ∀ i,(F i).IsHermitian)
    (h1 : ∀ i,S*F i=F i*F i) (h2 : ∀ i,F i*S=F i*F i)
    (hw : (4:ℝ) • (F 0+F 1+F 2+F 3)+(5:ℝ) • F 4=(8+t/2) • S) : ¬ Irrational t := by
  let f := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hS.eigenvectorUnitary)
  let s := hS.eigenvalues
  have hdiag : f S=diagonal s := by
    exact hS.conjStarAlgAut_star_eigenvectorUnitary
  have hn : s≠0 := by
    intro h
    apply hSn
    apply f.injective
    change f S=f 0
    rw [hdiag,h,map_zero]
    simp
  let B := fun i => f (F i)
  have hBs (i : Fin 5) : (B i)ᵀ=B i := by
    have hh := congrArg f (hs i).eq
    rw [← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    exact hh
  have hB1 (i : Fin 5) : diagonal s*B i=B i*B i := by
    have hh := congrArg f (h1 i)
    simpa only [map_mul,hdiag,B] using hh
  have hB2 (i : Fin 5) : B i*diagonal s=B i*B i := by
    have hh := congrArg f (h2 i)
    simpa only [map_mul,hdiag,B] using hh
  let Q := fun i => inverseDiagonal s*B i
  have hQ (i : Fin 5) : Q i*Q i=Q i := diagonalIdempotent s (B i) (hBs i) (hB1 i) (hB2 i)
  have hBw : (4:ℝ) • (B 0+B 1+B 2+B 3)+(5:ℝ) • B 4=(8+t/2) • diagonal s := by
    have hh := congrArg f hw
    simpa only [map_add,map_smul,hdiag,B] using hh
  have hQw : (4:ℝ) • (Q 0+Q 1+Q 2+Q 3)+(5:ℝ) • Q 4=(8+t/2) • supportDiagonal s := by
    have hh := congrArg (fun M => inverseDiagonal s*M) hBw
    simpa only [Matrix.mul_add,Matrix.mul_smul,inverseDiagonal_mul,Q] using hh
  exact irrationalIdempotentSupport _ _ _ _ _ _ t (hQ 0) (hQ 1) (hQ 2) (hQ 3) (hQ 4)
    (supportDiagonal_idem s) (supportDiagonal_trace_pos s hn) hQw



/-- Literal real PSD trace Gram. -/
def traceGram (A : Fin 9→Matrix n n ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  fun i j => (A i*A j).trace

def gramQuad (G : Matrix (Fin 9) (Fin 9) ℝ) (c : Fin 9→ℝ) : ℝ :=
  ∑ i, ∑ j,c i*c j*G i j

def question (i : Fin 9) : Fin 4 := (![0,0,1,1,2,2,3,3,3]:Fin 9→Fin 4) i

def part0 : Fin 9→ℝ := ![1,1,0,0,0,0,0,0,0]
def part1 : Fin 9→ℝ := ![1,1,-1,-1,0,0,0,0,0]
def part2 : Fin 9→ℝ := ![1,1,0,0,-1,-1,0,0,0]
def part3 : Fin 9→ℝ := ![1,1,0,0,0,0,-1,-1,-1]
def weighted (t : ℝ) : Fin 9→ℝ := ![4-(8+t/2),-(8+t/2),4,0,4,0,0,4,5]

theorem part0_comb (A : Fin 9→Matrix n n ℝ) : comb A part0=A 0+A 1 := by
  simp [comb,part0,Fin.sum_univ_succ]
theorem part1_comb (A : Fin 9→Matrix n n ℝ) : comb A part1=A 0+A 1-(A 2+A 3) := by
  simp [comb,part1,Fin.sum_univ_succ]; abel
theorem part2_comb (A : Fin 9→Matrix n n ℝ) : comb A part2=A 0+A 1-(A 4+A 5) := by
  simp [comb,part2,Fin.sum_univ_succ]; abel
theorem part3_comb (A : Fin 9→Matrix n n ℝ) : comb A part3=A 0+A 1-(A 6+A 7+A 8) := by
  simp [comb,part3,Fin.sum_univ_succ]; abel
theorem weighted_comb (A : Fin 9→Matrix n n ℝ) (t : ℝ) :
    comb A (weighted t)=(4:ℝ) • (A 0+A 2+A 4+A 7)+(5:ℝ) • A 8-(8+t/2) • (A 0+A 1) := by
  ext i j
  simp [comb,weighted,Fin.sum_univ_succ,Matrix.smul_apply]; ring

/-- Every required equality is a literal polynomial (or constant) in Gram entries. -/
def NineGramConditions (G : Matrix (Fin 9) (Fin 9) ℝ) (t : ℝ) : Prop :=
  gramQuad G part0=1 ∧ gramQuad G part1=0 ∧ gramQuad G part2=0 ∧ gramQuad G part3=0 ∧
  gramQuad G (weighted t)=0 ∧ (∀ i j,i≠j→question i=question j→G i j=0)

theorem comb_trace_square (A : Fin 9→Matrix n n ℝ) (c : Fin 9→ℝ) :
    (comb A c*comb A c).trace=gramQuad (traceGram A) c := by
  unfold comb gramQuad traceGram
  rw [Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_sum,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Matrix.trace_smul,mul_assoc,mul_left_comm]

theorem gramForcesRational (A : Fin 9→Matrix n n ℝ) (t : ℝ)
    (hA : ∀ i,(A i).PosSemidef) (hG : NineGramConditions (traceGram A) t) : ¬ Irrational t := by
  obtain ⟨h0,h1,h2,h3,hw,ho⟩ := hG
  let S := A 0+A 1
  have hAs (i : Fin 9) : (A i)ᵀ=A i := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA i).isHermitian.eq
  have hSn : S≠0 := by
    intro hz
    rw [← comb_trace_square,part0_comb] at h0
    change (S*S).trace=1 at h0
    rw [hz,mul_zero,Matrix.trace_zero] at h0
    norm_num at h0
  have hS : S.IsHermitian := ((hA 0).add (hA 1)).isHermitian
  have hrel (c : Fin 9→ℝ) (h : gramQuad (traceGram A) c=0) : comb A c=0 :=
    gramZeroRelation A c hAs h
  have hS1 : A 2+A 3=S := by
    have h := hrel part1 h1
    rw [part1_comb,sub_eq_zero] at h
    exact h.symm
  have hS2 : A 4+A 5=S := by
    have h := hrel part2 h2
    rw [part2_comb,sub_eq_zero] at h
    exact h.symm
  have hS3 : A 6+A 7+A 8=S := by
    have h := hrel part3 h3
    rw [part3_comb,sub_eq_zero] at h
    exact h.symm
  have horth (i j : Fin 9) (hij : i≠j) (hq : question i=question j) : A i*A j=0 :=
    zeroTracePsd _ _ (hA i) (hA j) (ho i j hij hq)
  have h01 := horth 0 1 (by decide) rfl
  have h10 := horth 1 0 (by decide) rfl
  have h23 := horth 2 3 (by decide) rfl
  have h32 := horth 3 2 (by decide) rfl
  have h45 := horth 4 5 (by decide) rfl
  have h54 := horth 5 4 (by decide) rfl
  have h67 := horth 6 7 (by decide) rfl
  have h76 := horth 7 6 (by decide) rfl
  have h68 := horth 6 8 (by decide) rfl
  have h86 := horth 8 6 (by decide) rfl
  have h78 := horth 7 8 (by decide) rfl
  have h87 := horth 8 7 (by decide) rfl
  let F : Fin 5→Matrix n n ℝ := ![A 0,A 2,A 4,A 7,A 8]
  have hF1 (i : Fin 5) : S*F i=F i*F i := by
    fin_cases i
    · simp [F,S,add_mul,h10]
    · simp [F,← hS1,add_mul,h32]
    · simp [F,← hS2,add_mul,h54]
    · simp [F,← hS3,add_mul,h67,h87]
    · simp [F,← hS3,add_mul,h68,h78]
  have hF2 (i : Fin 5) : F i*S=F i*F i := by
    fin_cases i
    · simp [F,S,mul_add,h01]
    · simp [F,← hS1,mul_add,h23]
    · simp [F,← hS2,mul_add,h45]
    · simp [F,← hS3,mul_add,h76,h78]
    · simp [F,← hS3,mul_add,h86,h87]
  have hFw : (4:ℝ) • (F 0+F 1+F 2+F 3)+(5:ℝ) • F 4=(8+t/2) • S := by
    have h := hrel (weighted t) hw
    rw [weighted_comb,sub_eq_zero] at h
    simpa [F,S] using h
  exact weightedNonzeroSupportImpossible S F t hS hSn (by intro i; fin_cases i <;> exact (hA _).isHermitian) hF1 hF2 hFw

end D5.S3.QuadraticForms.NineCpsdRecovery
