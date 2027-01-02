/- GID: D5/S3/QuadraticForms/RationalCpsdWeightedCalibration
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/RationalCpsdWeightedCalibration
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted matrix trace calibration recovers a full three-fiber graph projection from two selected equal-graph complement contacts. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace D5.S3.QuadraticForms.RationalCpsdWeightedCalibration

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Actual weighted squared Frobenius trace simplifies on a symmetric projection. -/
theorem weighted_projection_trace (W P : Matrix n n ℝ)
    (hs : Pᵀ=P) (hp : P*P=P) :
    ((W*P)ᵀ*(W*P)).trace = (Wᵀ*W*P).trace := by
  rw [transpose_mul,hs]
  calc (P * Wᵀ * (W*P)).trace = (P * (Wᵀ*W*P)).trace := by simp [Matrix.mul_assoc]
       _ = ((Wᵀ*W*P)*P).trace := Matrix.trace_mul_comm _ _
       _ = (Wᵀ*W*(P*P)).trace := by rw [mul_assoc]
       _ = (Wᵀ*W*P).trace := by rw [hp]

/-- Weighted trace equality calibrates a nested pair of genuine matrix projections.
No scalar weight, commutativity of the weight, or rank assumption is used. -/
theorem weighted_nested_projection_eq (W P T : Matrix n n ℝ) (hW : W.PosDef)
    (hP : Pᵀ=P) (hPP : P*P=P) (hT : Tᵀ=T) (hTT : T*T=T)
    (hPT : P*T=T)
    (htrace : ((W*P)ᵀ*(W*P)).trace = ((W*T)ᵀ*(W*T)).trace) : P=T := by
  have hTP : T*P=T := by
    have h := congrArg Matrix.transpose hPT
    simpa [transpose_mul,hP,hT] using h
  have hDs : (P-T)ᵀ=P-T := by simp [hP,hT]
  have hDp : (P-T)*(P-T)=P-T := by
    rw [sub_mul,mul_sub,mul_sub,hPP,hPT,hTP,hTT]
    abel
  rw [weighted_projection_trace W P hP hPP,weighted_projection_trace W T hT hTT] at htrace
  have hz : ((W*(P-T))ᵀ*(W*(P-T))).trace = 0 := by
    rw [weighted_projection_trace W _ hDs hDp, Matrix.mul_sub, Matrix.trace_sub, htrace, sub_self]
  have hzero : W*(P-T)=0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hz
  have hd : P-T = 0 := hW.isUnit.mul_left_cancel (hzero.trans (mul_zero W).symm)
  exact sub_eq_zero.mp hd

/-- Actual graph column for two isometries on three vertex fibers. -/
def graphColumn (A B : Matrix n n ℝ) : Matrix (n ⊕ (n ⊕ n)) n ℝ :=
  fun i j => Sum.elim (fun k => (1 : Matrix n n ℝ) k j)
    (Sum.elim (fun k => A k j) (fun k => B k j)) i

/-- The graph column has its exact three-fold Gram. -/
theorem graphColumn_gram (A B : Matrix n n ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) :
    (graphColumn A B)ᵀ * graphColumn A B = (3:ℝ) • (1:Matrix n n ℝ) := by
  have h : (graphColumn A B)ᵀ * graphColumn A B = (1:Matrix n n ℝ)+Aᵀ*A+Bᵀ*B := by
    ext i j
    simp [graphColumn, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    by_cases h : i=j <;> simp [h,eq_comm]
    ring
  rw [h,hA,hB]
  module

/-- The graph comparison projection, with no square roots in its entries. -/
def graphProjection (A B : Matrix n n ℝ) : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ :=
  (1/3:ℝ) • (graphColumn A B * (graphColumn A B)ᵀ)

theorem graphProjection_symm (A B : Matrix n n ℝ) :
    (graphProjection A B)ᵀ = graphProjection A B := by
  simp [graphProjection, Matrix.transpose_mul]

theorem graphProjection_idem (A B : Matrix n n ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1) :
    graphProjection A B * graphProjection A B = graphProjection A B := by
  let C := graphColumn A B
  have hC : Cᵀ*C = (3:ℝ) • (1:Matrix n n ℝ) := graphColumn_gram A B hA hB
  change ((1/3:ℝ) • (C*Cᵀ)) * ((1/3:ℝ) • (C*Cᵀ)) = (1/3:ℝ) • (C*Cᵀ)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (C*Cᵀ)*(C*Cᵀ) = (3:ℝ) • (C*Cᵀ) := by
    calc (C*Cᵀ)*(C*Cᵀ) = C*(Cᵀ*C)*Cᵀ := by simp [Matrix.mul_assoc]
         _ = (3:ℝ) • (C*Cᵀ) := by rw [hC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [h,smul_smul]
  norm_num

/-- The graph projection fixes every matrix whose columns satisfy the graph
coordinate relation, here represented by an actual rectangular factor C D. -/
theorem graphProjection_mul_graphColumn (A B : Matrix n n ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (D : Matrix n (n ⊕ (n ⊕ n)) ℝ) :
    graphProjection A B * (graphColumn A B * D) = graphColumn A B * D := by
  let C := graphColumn A B
  have hC : Cᵀ*C = (3:ℝ) • (1:Matrix n n ℝ) := graphColumn_gram A B hA hB
  change ((1/3:ℝ) • (C*Cᵀ))*(C*D) = C*D
  rw [Matrix.smul_mul]
  have h : (C*Cᵀ)*(C*D) = (3:ℝ) • (C*D) := by
    calc (C*Cᵀ)*(C*D) = (C*(Cᵀ*C))*D := by simp [Matrix.mul_assoc]
         _ = (3:ℝ) • (C*D) := by rw [hC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [h, smul_smul]
  norm_num

/-- Extract the three block rows of an actual triangle projection. -/
def graphRow0 (T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) : Matrix n (n ⊕ (n ⊕ n)) ℝ :=
  fun i j => T (Sum.inl i) j

def graphRow1 (T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) : Matrix n (n ⊕ (n ⊕ n)) ℝ :=
  fun i j => T (Sum.inr (Sum.inl i)) j

def graphRow2 (T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) : Matrix n (n ⊕ (n ⊕ n)) ℝ :=
  fun i j => T (Sum.inr (Sum.inr i)) j

/-- The two literal selected edge row constraints give graph range inclusion. -/
theorem graph_rows_factor (A B : Matrix n n ℝ) (T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ)
    (hA : graphRow1 T = A * graphRow0 T) (hB : graphRow2 T = B * graphRow0 T) :
    T = graphColumn A B * graphRow0 T := by
  ext i j
  rcases i with i | (i|i)
  · simp [graphColumn, Matrix.mul_apply, Matrix.one_apply, graphRow0]
  · simpa [graphColumn, graphRow0,graphRow1, Matrix.mul_apply] using congrFun (congrFun hA i) j
  · simpa [graphColumn, graphRow0,graphRow2, Matrix.mul_apply] using congrFun (congrFun hB i) j

/-- The exact weighted norm of the full graph isometry equals that on a single fiber. -/
theorem graphProjection_weighted_trace (A B : Matrix n n ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (W : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) (W0 : Matrix n n ℝ)
    (hW : W*graphColumn A B = graphColumn A B*W0) :
    ((W*graphProjection A B)ᵀ*(W*graphProjection A B)).trace = (W0ᵀ*W0).trace := by
  let C := graphColumn A B
  change W*C=C*W0 at hW
  have hC : Cᵀ*C=(3:ℝ) • (1:Matrix n n ℝ) := graphColumn_gram A B hA hB
  have hWt : Cᵀ*Wᵀ=W0ᵀ*Cᵀ := by
    have h := congrArg Matrix.transpose hW
    simpa [transpose_mul] using h
  rw [weighted_projection_trace W _ (graphProjection_symm A B) (graphProjection_idem A B hA hB)]
  change (Wᵀ*W*((1/3:ℝ) • (C*Cᵀ))).trace = _
  rw [mul_smul_comm, Matrix.trace_smul]
  have hcalc : Wᵀ*W*(C*Cᵀ) = (Wᵀ*(W*C))*Cᵀ := by simp [Matrix.mul_assoc]
  rw [hcalc,hW, Matrix.trace_mul_comm]
  have hcalc' : Cᵀ*(Wᵀ*(C*W0)) = (Cᵀ*Wᵀ)*C*W0 := by simp [Matrix.mul_assoc]
  rw [hcalc',hWt]
  have hcalc'' : W0ᵀ*Cᵀ*C*W0 = (3:ℝ) • (W0ᵀ*W0) := by
    calc W0ᵀ*Cᵀ*C*W0 = (W0ᵀ*(Cᵀ*C))*W0 := by rw [←Matrix.mul_assoc]
         _ = (3:ℝ) • (W0ᵀ*W0) := by rw [hC,mul_smul_comm,mul_one,smul_mul_assoc]
  rw [hcalc'',Matrix.trace_smul,smul_smul]
  norm_num

/-- The exact 59-label calibration step: two graph row constraints and the
weighted norm of one fiber force the kept triangle to be the full graph
projection, with no assumed alternative factor rank. -/
theorem calibrated_graph_projection (A B : Matrix n n ℝ) (hA : Aᵀ*A=1) (hB : Bᵀ*B=1)
    (W T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) (W0 : Matrix n n ℝ)
    (hWpos : W.PosDef) (hW : W*graphColumn A B = graphColumn A B*W0)
    (hT : Tᵀ=T) (hTT : T*T=T)
    (hrowA : graphRow1 T=A*graphRow0 T) (hrowB : graphRow2 T=B*graphRow0 T)
    (htrace : ((W*T)ᵀ*(W*T)).trace=(W0ᵀ*W0).trace) : T=graphProjection A B := by
  have hfac := graph_rows_factor A B T hrowA hrowB
  have hPT : graphProjection A B*T=T := by
    rw [hfac]
    exact graphProjection_mul_graphColumn A B hA hB _
  exact (weighted_nested_projection_eq W _ T hWpos (graphProjection_symm A B)
    (graphProjection_idem A B hA hB) hT hTT hPT
    ((graphProjection_weighted_trace A B hA hB W W0 hW).trans htrace.symm)).symm

/-- A zero weighted trace between two projections forces their actual
orthogonality, provided the common positive weight commutes with the known edge projection. -/
theorem weighted_zero_trace_projection_mul (W E T : Matrix n n ℝ) (hW : W.PosDef)
    (hE : Eᵀ=E) (hEE : E*E=E) (hT : Tᵀ=T) (hTT : T*T=T)
    (hWE : W*E=E*W) (hz : ((W*T)*(W*E)).trace=0) : E*T=0 := by
  have hWs : Wᵀ=W := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1
  have hA : (W*E)ᵀ=W*E := by rw [transpose_mul,hE,hWs,←hWE]
  have hA2 : (W*E)*(W*E)=W*W*E := by
    calc (W*E)*(W*E) = W*(E*W)*E := by simp [Matrix.mul_assoc]
         _ = W*W*(E*E) := by rw [←hWE]; simp [Matrix.mul_assoc]
         _ = W*W*E := by rw [hEE]
  have htrace : (((W*E)*T)ᵀ*((W*E)*T)).trace=0 := by
    rw [weighted_projection_trace _ T hT hTT,hA,hA2]
    have hcalc : (W*E)*(W*T)=W*W*E*T := by
      calc (W*E)*(W*T) = W*(E*W)*T := by simp [Matrix.mul_assoc]
           _ = W*W*E*T := by rw [←hWE]; simp [Matrix.mul_assoc]
    rw [←hcalc,Matrix.trace_mul_comm]
    exact hz
  have hz0 : (W*E)*T=0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using htrace)
  have hzero : W*(E*T)=0 := by
    simpa [Matrix.mul_assoc] using hz0
  exact hW.isUnit.mul_left_cancel (hzero.trans (mul_zero W).symm)

/-- Actual rectangular matrices testing the two selected graph constraints. -/
def graphConstraint1 (A : Matrix n n ℝ) : Matrix n (n ⊕ (n ⊕ n)) ℝ :=
  fun i j => Sum.elim (fun k => -A i k)
    (Sum.elim (fun k => (1 : Matrix n n ℝ) i k) (fun _ => 0)) j

def graphConstraint2 (B : Matrix n n ℝ) : Matrix n (n ⊕ (n ⊕ n)) ℝ :=
  fun i j => Sum.elim (fun k => -B i k)
    (Sum.elim (fun _ => 0) (fun k => (1 : Matrix n n ℝ) i k)) j

theorem graphConstraint1_gram (A : Matrix n n ℝ) (h : A*Aᵀ=1) :
    graphConstraint1 A * (graphConstraint1 A)ᵀ = (2:ℝ) • (1 : Matrix n n ℝ) := by
  have hh : graphConstraint1 A * (graphConstraint1 A)ᵀ = A*Aᵀ+1 := by
    ext i j
    simp [graphConstraint1,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  rw [hh,h]
  module

theorem graphConstraint2_gram (B : Matrix n n ℝ) (h : B*Bᵀ=1) :
    graphConstraint2 B * (graphConstraint2 B)ᵀ = (2:ℝ) • (1 : Matrix n n ℝ) := by
  have hh : graphConstraint2 B * (graphConstraint2 B)ᵀ = B*Bᵀ+1 := by
    ext i j
    simp [graphConstraint2,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply]
  rw [hh,h]
  module

/-- Equal-graph complement on an actual block edge, expressed as half the
constraint matrix's Gram. -/
def rowProjection {m : Type*} [Fintype m] (K : Matrix n m ℝ) : Matrix m m ℝ :=
  (1/2:ℝ) • (Kᵀ*K)

omit [DecidableEq n] in
theorem rowProjection_symm {m : Type*} [Fintype m] (K : Matrix n m ℝ) :
    (rowProjection K)ᵀ = rowProjection K := by simp [rowProjection,Matrix.transpose_mul]

theorem rowProjection_idem {m : Type*} [Fintype m] (K : Matrix n m ℝ)
    (hK : K*Kᵀ=(2:ℝ) • (1:Matrix n n ℝ)) : rowProjection K * rowProjection K = rowProjection K := by
  change ((1/2:ℝ) • (Kᵀ*K))*((1/2:ℝ) • (Kᵀ*K))=(1/2:ℝ) • (Kᵀ*K)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  have h : (Kᵀ*K)*(Kᵀ*K) = (2:ℝ) • (Kᵀ*K) := by
    calc (Kᵀ*K)*(Kᵀ*K) = Kᵀ*(K*Kᵀ)*K := by simp [Matrix.mul_assoc]
         _ = (2:ℝ) • (Kᵀ*K) := by rw [hK,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  rw [h,smul_smul]
  norm_num

theorem rowProjection_constraint {m : Type*} [Fintype m] (K : Matrix n m ℝ)
    (hK : K*Kᵀ=(2:ℝ) • (1:Matrix n n ℝ)) : K*rowProjection K = K := by
  rw [rowProjection,Matrix.mul_smul,← Matrix.mul_assoc,hK,Matrix.smul_mul,Matrix.one_mul,smul_smul]
  norm_num

theorem graphConstraint1_rows (A : Matrix n n ℝ) (T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) :
    graphConstraint1 A*T=graphRow1 T-A*graphRow0 T := by
  ext i j
  simp [graphConstraint1,graphRow0,graphRow1,Matrix.mul_apply,Fintype.sum_sum_type,
    Matrix.one_apply,Finset.sum_neg_distrib]
  ring

theorem graphConstraint2_rows (B : Matrix n n ℝ) (T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) :
    graphConstraint2 B*T=graphRow2 T-B*graphRow0 T := by
  ext i j
  simp [graphConstraint2,graphRow0,graphRow2,Matrix.mul_apply,Fintype.sum_sum_type,
    Matrix.one_apply,Finset.sum_neg_distrib]
  ring

/-- Weighted zero contacts with the actual selected equal-graph complements,
plus the kept weighted triangle norm, force the full three-fiber graph projection. -/
theorem calibrated_graph_projection_from_weighted_contacts
    (A B : Matrix n n ℝ) (hA : Aᵀ*A=1) (hAr : A*Aᵀ=1)
    (hB : Bᵀ*B=1) (hBr : B*Bᵀ=1)
    (W T : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) (W0 : Matrix n n ℝ)
    (hWpos : W.PosDef) (hW : W*graphColumn A B=graphColumn A B*W0)
    (hT : Tᵀ=T) (hTT : T*T=T)
    (hWE : W*rowProjection (graphConstraint1 A)=rowProjection (graphConstraint1 A)*W)
    (hWF : W*rowProjection (graphConstraint2 B)=rowProjection (graphConstraint2 B)*W)
    (hzeroE : ((W*T)*(W*rowProjection (graphConstraint1 A))).trace=0)
    (hzeroF : ((W*T)*(W*rowProjection (graphConstraint2 B))).trace=0)
    (htrace : ((W*T)ᵀ*(W*T)).trace=(W0ᵀ*W0).trace) : T=graphProjection A B := by
  have hKA := graphConstraint1_gram A hAr
  have hKB := graphConstraint2_gram B hBr
  have hET := weighted_zero_trace_projection_mul W _ T hWpos
    (rowProjection_symm _) (rowProjection_idem _ hKA) hT hTT hWE hzeroE
  have hFT := weighted_zero_trace_projection_mul W _ T hWpos
    (rowProjection_symm _) (rowProjection_idem _ hKB) hT hTT hWF hzeroF
  have hArow : graphConstraint1 A*T=0 := by
    calc graphConstraint1 A*T = (graphConstraint1 A*rowProjection (graphConstraint1 A))*T := by rw [rowProjection_constraint _ hKA]
         _ = 0 := by rw [Matrix.mul_assoc,hET,Matrix.mul_zero]
  have hBrow : graphConstraint2 B*T=0 := by
    calc graphConstraint2 B*T = (graphConstraint2 B*rowProjection (graphConstraint2 B))*T := by rw [rowProjection_constraint _ hKB]
         _ = 0 := by rw [Matrix.mul_assoc,hFT,Matrix.mul_zero]
  rw [graphConstraint1_rows] at hArow
  rw [graphConstraint2_rows] at hBrow
  exact calibrated_graph_projection A B hA hB W T W0 hWpos hW hT hTT
    (sub_eq_zero.mp hArow) (sub_eq_zero.mp hBrow) htrace

/-- The actual off-diagonal block between the two non-anchor fibers. -/
def missingBlock (P : Matrix (n ⊕ (n ⊕ n)) (n ⊕ (n ⊕ n)) ℝ) : Matrix n n ℝ :=
  fun i j => P (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j))

theorem graphProjection_missingBlock (A B : Matrix n n ℝ) :
    missingBlock (graphProjection A B) = (1/3:ℝ) • (B*Aᵀ) := by
  ext i j
  simp [missingBlock, graphProjection, graphColumn, Matrix.mul_apply]

/-- The missing transport of a calibrated graph is an actual orthogonal map. -/
theorem missing_transport_isometry (A B : Matrix n n ℝ)
    (hA : Aᵀ*A=1) (hAr : A*Aᵀ=1) (hB : Bᵀ*B=1) (hBr : B*Bᵀ=1) :
    (B*Aᵀ)ᵀ*(B*Aᵀ)=1 ∧ (B*Aᵀ)*(B*Aᵀ)ᵀ=1 := by
  rw [transpose_mul,transpose_transpose]
  constructor
  · calc (A*Bᵀ)*(B*Aᵀ) = A*(Bᵀ*B)*Aᵀ := by simp [Matrix.mul_assoc]
         _ = 1 := by rw [hB,mul_one,hAr]
  · calc (B*Aᵀ)*(A*Bᵀ) = B*(Aᵀ*A)*Bᵀ := by simp [Matrix.mul_assoc]
         _ = 1 := by rw [hA,mul_one,hBr]

end D5.S3.QuadraticForms.RationalCpsdWeightedCalibration
