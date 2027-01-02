/- GID: D5/S3/Combinatorics/Probability/Topology/TetrahedralIcosahedralRank
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/TetrahedralIcosahedralRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual tetrahedral oriented flag icosahedral geometry and exact signed inertia factor certificate for arbitrary-rank orthogonal ranges. -/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

open scoped BigOperators ComplexOrder
open Matrix
namespace D5.S3.Combinatorics.Probability.Topology.TetrahedralIcosahedralRank
noncomputable section
set_option autoImplicit false

/-- Start, next, third vertex of the actual coherently oriented tetrahedral
faces, in the literal positive flag order. -/
def corners : Fin 12 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0,1,2),(1,2,0),(2,0,1),(0,3,1),(3,1,0),(1,0,3),
    (0,2,3),(2,3,0),(3,0,2),(1,3,2),(3,2,1),(2,1,3)]

def flagVertex (i : Fin 12) : Fin 4 := (corners i).1
def flagEdge (i : Fin 12) : Finset (Fin 4) := {(corners i).1,(corners i).2.1}
def flagFace (i : Fin 12) : Finset (Fin 4) := {(corners i).1,(corners i).2.1,(corners i).2.2}

def conflict (i j : Fin 12) : Prop :=
  i≠j ∧ (flagVertex i=flagVertex j ∨ flagEdge i=flagEdge j ∨ flagFace i=flagFace j)

private instance conflictDecidable (i j : Fin 12) : Decidable (conflict i j) := by
  unfold conflict
  infer_instance

/-- The three actual shared-rank graph adjacency weights. -/
def weighted : Matrix (Fin 12) (Fin 12) ℤ :=
  fun i j => if i=j then 0 else
    (if flagVertex i=flagVertex j then 3 else 0)+
    (if flagEdge i=flagEdge j then -3 else 0)+
    (if flagFace i=flagFace j then -2 else 0)

theorem weighted_diag (i : Fin 12) : weighted i i=0 := by simp [weighted]

theorem weighted_nonedges_zero (i j : Fin 12) (h : ¬ conflict i j) : weighted i j=0 := by
  by_cases he : i=j
  · subst j; exact weighted_diag i
  · have hh : ¬ (flagVertex i=flagVertex j ∨ flagEdge i=flagEdge j ∨ flagFace i=flagFace j) :=
      fun h' => h ⟨he,h'⟩
    push Not at hh
    simp [weighted,he,hh.1,hh.2.1,hh.2.2]

/-- Integer-coefficient arithmetic in Z[phi], phi²=phi+1. -/
def phiMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)

def phiCoord : Fin 12 → Fin 3 → ℤ × ℤ :=
  ![![(0,0),(-1,0),(0,-1)],![(-1,0),(0,-1),(0,0)],![(0,-1),(0,0),(-1,0)],
    ![(0,1),(0,0),(-1,0)],![(0,1),(0,0),(1,0)],![(1,0),(0,-1),(0,0)],
    ![(0,0),(1,0),(0,-1)],![(-1,0),(0,1),(0,0)],![(1,0),(0,1),(0,0)],
    ![(0,0),(-1,0),(0,1)],![(0,0),(1,0),(0,1)],![(0,-1),(0,0),(1,0)]]

def phiDot (i j : Fin 12) : ℤ × ℤ :=
  (∑ k : Fin 3, (phiMul (phiCoord i k) (phiCoord j k)).1,
   ∑ k : Fin 3, (phiMul (phiCoord i k) (phiCoord j k)).2)

theorem actual_phi_conflict (i j : Fin 12) :
    conflict i j ↔ phiDot i j=(0,1) := by
  revert i j
  decide

theorem actual_phi_norm (i : Fin 12) : phiDot i i=(2,1) := by
  revert i
  decide

/-- Integer row factors of the exactly scaled signed inertia decomposition.
The factors were obtained by finite rational congruence and verified below. -/
def posCoeff : Matrix (Fin 3) (Fin 12) ℤ :=
  !![3,-5,1,5,-1,-3,1,3,-5,-1,-3,5;
     0,10,-17,10,-17,0,17,0,-10,17,0,-10;
     3,-5,-5,5,5,-3,5,-3,5,-5,3,-5]

def negCoeff : Matrix (Fin 9) (Fin 12) ℤ :=
  !![3,-1,-1,-1,-1,3,-1,3,-1,-1,3,-1;
     0,-1,2,-1,2,0,2,0,-1,2,0,-1;
     0,1,0,1,0,0,0,0,1,0,0,1;
     0,1,1,-1,-1,0,1,0,1,-1,0,-1;
     0,-1,0,1,0,0,0,0,-1,0,0,1;
     3,-1,5,-1,5,3,-5,-3,1,-5,-3,1;
     0,1,0,1,0,0,0,0,-1,0,0,-1;
     0,-11,-8,11,8,0,8,0,11,-8,0,-11;
     0,-1,0,1,0,0,0,0,1,0,0,-1]

def posWeight : Fin 3 → ℤ := ![68,8,68]
def negWeight : Fin 9 → ℤ := ![68,136,408,680,408,68,120,17,255]

theorem pos_weight_pos (i : Fin 3) : 0 < posWeight i := by revert i; decide
theorem neg_weight_pos (i : Fin 9) : 0 < negWeight i := by revert i; decide

/-- Exact signed Gram subtraction entry certificate, no floating eigenvalues. -/
theorem weighted_factor_certificate (i j : Fin 12) :
    (∑ k : Fin 3, posWeight k*posCoeff k i*posCoeff k j) -
      (∑ k : Fin 9, negWeight k*negCoeff k i*negCoeff k j) =
      816*weighted i j := by
  revert i j
  decide

/-- Exact integer left inverse certificate after scale 80. -/
def inverse80 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-70,7,7,27,3,18,27,-18,-57,-57,30,3;
      7,-70,7,-18,-57,27,3,-57,30,27,3,18;
      7,7,-70,-57,30,3,18,27,3,-18,-57,27;
      27,-18,-57,-70,7,7,27,3,18,3,-57,30;
      3,-57,30,7,-70,7,-18,-57,27,18,27,3;
      18,27,3,7,7,-70,-57,30,3,27,-18,-57;
      27,3,18,27,-18,-57,-70,7,7,30,3,-57;
      -18,-57,27,3,-57,30,7,-70,7,3,18,27;
      -57,30,3,18,27,3,7,7,-70,-57,27,-18;
      -57,27,-18,3,18,27,30,3,-57,-70,7,7;
      30,3,-57,-57,27,-18,3,18,27,7,-70,7;
      3,18,27,30,3,-57,-57,27,-18,7,7,-70]

theorem weighted_inverse_certificate (i j : Fin 12) :
    (∑ k : Fin 12,inverse80 i k*weighted k j) = if i=j then 80 else 0 := by
  revert i j
  decide

def posFactor : Matrix (Fin 3) (Fin 12) ℂ :=
  fun i j => (Real.sqrt (posWeight i:ℝ):ℂ)*(posCoeff i j:ℂ)

def negFactor : Matrix (Fin 9) (Fin 12) ℂ :=
  fun i j => (Real.sqrt (negWeight i:ℝ):ℂ)*(negCoeff i j:ℂ)

private theorem scaled_int_product (w a b : ℤ) (hw:0≤w) :
    star ((Real.sqrt (w:ℝ):ℂ)*(a:ℂ))*((Real.sqrt (w:ℝ):ℂ)*(b:ℂ))=
      (w:ℂ)*(a:ℂ)*(b:ℂ) := by
  have hs : (Real.sqrt (w:ℝ):ℂ)^2=(w:ℂ) := by
    have h : 0≤(w:ℝ) := by exact_mod_cast hw
    exact_mod_cast Real.sq_sqrt h
  simp only [star_mul',star_intCast,Complex.star_def,Complex.conj_ofReal]
  rw [←hs]
  ring

theorem pos_gram_formula (i j : Fin 12) :
    (posFactorᴴ*posFactor) i j = ∑ k : Fin 3,
      (posWeight k:ℂ)*(posCoeff k i:ℂ)*(posCoeff k j:ℂ) := by
  change (∑ k : Fin 3, star (posFactor k i)*posFactor k j)=_
  apply Finset.sum_congr rfl
  intro k _
  exact scaled_int_product (posWeight k) (posCoeff k i) (posCoeff k j) (pos_weight_pos k).le

theorem neg_gram_formula (i j : Fin 12) :
    (negFactorᴴ*negFactor) i j = ∑ k : Fin 9,
      (negWeight k:ℂ)*(negCoeff k i:ℂ)*(negCoeff k j:ℂ) := by
  change (∑ k : Fin 9, star (negFactor k i)*negFactor k j)=_
  apply Finset.sum_congr rfl
  intro k _
  exact scaled_int_product (negWeight k) (negCoeff k i) (negCoeff k j) (neg_weight_pos k).le

def weightedComplex : Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j=>(weighted i j:ℂ)

theorem actual_signed_gram (i j : Fin 12) :
    (posFactorᴴ*posFactor) i j - (negFactorᴴ*negFactor) i j =
      (816:ℂ)*weightedComplex i j := by
  rw [pos_gram_formula,neg_gram_formula]
  unfold weightedComplex
  exact_mod_cast weighted_factor_certificate i j

theorem weighted_complex_injective : Function.Injective weightedComplex.mulVec := by
  let V : Matrix (Fin 12) (Fin 12) ℂ := fun i j=>(inverse80 i j:ℂ)
  have h : V * weightedComplex = (80:ℂ) • (1:Matrix (Fin 12) (Fin 12) ℂ) := by
    ext i j
    change (∑ k : Fin 12, (inverse80 i k:ℂ)*(weighted k j:ℂ)) =
      ((80:ℂ) • (1:Matrix (Fin 12) (Fin 12) ℂ)) i j
    simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    have hi := weighted_inverse_certificate i j
    by_cases h : i=j
    · simp [h] at hi ⊢
      exact_mod_cast hi
    · simp [h] at hi ⊢
      exact_mod_cast hi
  intro x y he
  have hh := congrArg (fun z : Fin 12→ℂ => V *ᵥ z) he
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h] at hh
  simp only [Matrix.smul_mulVec,Matrix.one_mulVec] at hh
  funext i
  have hi := congrFun hh i
  change (80:ℂ)*x i=(80:ℂ)*y i at hi
  exact mul_left_cancel₀ (by norm_num : (80:ℂ)≠0) hi

section Lifted
variable {I : Type*} [Fintype I] [DecidableEq I] {r m : ℕ}

/-- Lift one signed row-factor family through the literal block isometries.
Columns are the direct sum of all actual flag outcome fibres. -/
def liftFactor (P : Matrix (Fin m) (Fin 12) ℂ)
    (U : Fin 12 → Matrix I (Fin r) ℂ) :
    Matrix (Fin m × I) (Fin 12 × Fin r) ℂ :=
  fun a b => P a.1 b.1*U b.1 a.2 b.2

omit [DecidableEq I] in
theorem lifted_gram_entry (P : Matrix (Fin m) (Fin 12) ℂ)
    (U : Fin 12 → Matrix I (Fin r) ℂ)
    (i j : Fin 12) (a b : Fin r) :
    ((liftFactor P U)ᴴ*liftFactor P U) (i,a) (j,b) =
      (Pᴴ*P) i j * ((U i)ᴴ*U j) a b := by
  change (∑ kl : Fin m × I, star (P kl.1 i*U i kl.2 a)*(P kl.1 j*U j kl.2 b))=_
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k : Fin m, (star (P k i)*P k j) *
        (∑ l : I, star (U i l a)*U j l b) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [star_mul']
      ring
    _ = _ := by
      rw [←Finset.sum_mul]
      rfl

omit [DecidableEq I] in
theorem lifted_grams_equal (U : Fin 12 → Matrix I (Fin r) ℂ)
    (hU : ∀ i j, conflict i j → (U i)ᴴ*U j=0) :
    (liftFactor posFactor U)ᴴ*liftFactor posFactor U =
      (liftFactor negFactor U)ᴴ*liftFactor negFactor U := by
  ext x y
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  rw [lifted_gram_entry,lifted_gram_entry]
  by_cases h : conflict i j
  · simp [hU i j h]
  · have he := actual_signed_gram i j
    rw [weightedComplex,weighted_nonedges_zero i j h,Int.cast_zero,mul_zero] at he
    rw [sub_eq_zero.mp he]

omit [Fintype I] [DecidableEq I] in
/-- The lifted map is the literal factor acting on each physical coordinate
of the 12-tuple of original isometry images. -/
theorem lifted_mulVec_fibre (P : Matrix (Fin m) (Fin 12) ℂ)
    (U : Fin 12 → Matrix I (Fin r) ℂ)
    (x : Fin 12 × Fin r → ℂ) (k : Fin m) (l : I) :
    ((liftFactor P U) *ᵥ x) (k,l)=
      (P *ᵥ fun i => (U i *ᵥ fun a=>x (i,a)) l) k := by
  change (∑ ia : Fin 12 × Fin r,P k ia.1*U ia.1 l ia.2*x ia)=_
  rw [Fintype.sum_prod_type]
  change _ = ∑ i : Fin 12, P k i * (∑ a : Fin r,U i l a*x (i,a))
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem signed_factors_joint_kernel (z : Fin 12 → ℂ)
    (hp : posFactor *ᵥ z=0) (hn : negFactor *ᵥ z=0) : z=0 := by
  have he : posFactorᴴ*posFactor - negFactorᴴ*negFactor =
      (816:ℂ) • weightedComplex := by
    ext i j
    exact actual_signed_gram i j
  have hz : (posFactorᴴ*posFactor - negFactorᴴ*negFactor)*ᵥ z=0 := by
    rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hp,hn,
      Matrix.mulVec_zero,Matrix.mulVec_zero,sub_zero]
  rw [he,Matrix.smul_mulVec] at hz
  have hz' : weightedComplex *ᵥ z=0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
  apply weighted_complex_injective
  simpa using hz'

omit [DecidableEq I] in
/-- Actual rank-r isometries on flags that are orthogonal on every conflict
admit an injective positive transformed block map into 3 copies of the
ambient Hilbert space. This proves the weighted inertia lower bound. -/
theorem lifted_pos_kernel_zero (U : Fin 12 → Matrix I (Fin r) ℂ)
    (hIso : ∀ i,(U i)ᴴ*U i=1)
    (hU : ∀ i j, conflict i j → (U i)ᴴ*U j=0)
    (x : Fin 12 × Fin r → ℂ) (hx : liftFactor posFactor U *ᵥ x=0) : x=0 := by
  have hneg : liftFactor negFactor U *ᵥ x=0 := by
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero (liftFactor negFactor U) x).1
    rw [←lifted_grams_equal U hU,←Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
  have hz (l : I) : (fun i : Fin 12 => (U i *ᵥ fun a=>x (i,a)) l)=0 := by
    apply signed_factors_joint_kernel
    · funext k
      rw [←lifted_mulVec_fibre posFactor U x k l,hx]
      rfl
    · funext k
      rw [←lifted_mulVec_fibre negFactor U x k l,hneg]
      rfl
  funext a
  rcases a with ⟨i,j⟩
  have hy : U i *ᵥ (fun a=>x (i,a))=0 := by
    funext l
    exact congrFun (hz l) i
  have hh := congrArg (fun z : I→ℂ => (U i)ᴴ *ᵥ z) hy
  rw [Matrix.mulVec_mulVec,hIso,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact congrFun hh j

omit [DecidableEq I] in
theorem lifted_pos_injective (U : Fin 12 → Matrix I (Fin r) ℂ)
    (hIso : ∀ i,(U i)ᴴ*U i=1)
    (hU : ∀ i j, conflict i j → (U i)ᴴ*U j=0) :
    Function.Injective (liftFactor posFactor U).mulVec := by
  intro x y he
  apply sub_eq_zero.mp
  apply lifted_pos_kernel_zero U hIso hU
  rw [Matrix.mulVec_sub,he,sub_self]

omit [DecidableEq I] in
/-- The full projective rank lower bound for every r: ambient dimension
at least 4r, with no commuting or rank-one ansatz. -/
theorem actual_icosahedral_projective_lower (U : Fin 12 → Matrix I (Fin r) ℂ)
    (hIso : ∀ i,(U i)ᴴ*U i=1)
    (hU : ∀ i j, conflict i j → (U i)ᴴ*U j=0) :
    4*r ≤ Fintype.card I := by
  have hi : Function.Injective (liftFactor posFactor U).mulVecLin := lifted_pos_injective U hIso hU
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simp at hh
  omega

/-- Literal proper four-coloring of the positive flag graph. -/
def endpointColor : Fin 12 → Fin 4 := ![0,1,2,1,3,2,3,0,2,0,1,3]

theorem endpoint_color_proper (i j : Fin 12) : conflict i j → endpointColor i≠endpointColor j := by
  revert i j
  decide

/-- Coordinate isometries into exactly four r-dimensional color blocks. -/
def endpointUpper (i : Fin 12) : Matrix (Fin 4 × Fin r) (Fin r) ℂ :=
  fun a b => if a.1=endpointColor i ∧ a.2=b then 1 else 0

theorem endpoint_upper_isometry (i : Fin 12) :
    (endpointUpper (r:=r) i)ᴴ*endpointUpper (r:=r) i=(1:Matrix (Fin r) (Fin r) ℂ) := by
  classical
  ext a b
  change (∑ cl : Fin 4 × Fin r,
    star (if cl.1=endpointColor i ∧ cl.2=a then (1:ℂ) else 0)*
      (if cl.1=endpointColor i ∧ cl.2=b then 1 else 0))=_
  by_cases he : a=b
  · subst b
    rw [Matrix.one_apply_eq,Finset.sum_eq_single (endpointColor i,a)]
    · simp
    · intro c _ hn
      have hn' : ¬(c.1=endpointColor i ∧ c.2=a) := fun h=>hn (Prod.ext h.1 h.2)
      simp [hn']
    · simp
  · rw [Matrix.one_apply_ne he]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : c.1=endpointColor i ∧ c.2=a
    · have hb : ¬(c.1=endpointColor i ∧ c.2=b) := fun h=>he (hc.2.symm.trans h.2)
      rw [ite_eq_left hc,ite_eq_right hb]
      simp
    · rw [ite_eq_right hc]
      simp

theorem endpoint_upper_orthogonal (i j : Fin 12) (h : conflict i j) :
    (endpointUpper (r:=r) i)ᴴ*endpointUpper (r:=r) j=(0:Matrix (Fin r) (Fin r) ℂ) := by
  classical
  ext a b
  change (∑ cl : Fin 4 × Fin r,
    star (if cl.1=endpointColor i ∧ cl.2=a then (1:ℂ) else 0)*
      (if cl.1=endpointColor j ∧ cl.2=b then 1 else 0))=0
  apply Finset.sum_eq_zero
  intro c _
  by_cases h' : c.1=endpointColor i ∧ c.2=a
  · have hn : ¬(c.1=endpointColor j ∧ c.2=b) :=
      fun h''=>endpoint_color_proper i j h (h'.1.symm.trans h''.1)
    rw [ite_eq_left h',ite_eq_right hn]
    simp
  · rw [ite_eq_right h']
    simp

end Lifted

/-- Exact golden ratio, evaluated at its positive real algebraic root. -/
def golden : ℝ := (1+Real.sqrt 5)/2

theorem golden_pos : 0<golden := by unfold golden; positivity

theorem golden_square : golden^2=golden+1 := by
  unfold golden
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  nlinarith

def phiEval (x : ℤ×ℤ) : ℝ := x.1+x.2*golden

theorem phi_eval_mul (x y : ℤ×ℤ) :
    phiEval (phiMul x y)=phiEval x*phiEval y := by
  unfold phiEval phiMul
  push_cast
  calc
    _ = (x.1:ℝ)*(y.1:ℝ)+ (x.1:ℝ)*(y.2:ℝ)*golden +
        (x.2:ℝ)*(y.1:ℝ)*golden+(x.2:ℝ)*(y.2:ℝ)*(golden+1) := by ring
    _ = _ := by rw [←golden_square]; ring

def goldenCoord (i : Fin 12) : Fin 3 → ℝ := fun j=>phiEval (phiCoord i j)

theorem golden_coord_dot (i j : Fin 12) :
    (∑ k : Fin 3,goldenCoord i k*goldenCoord j k)=phiEval (phiDot i j) := by
  unfold goldenCoord phiDot phiEval
  push_cast
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact (phi_eval_mul (phiCoord i k) (phiCoord j k)).symm

theorem phi_dot_classes (i j : Fin 12) :
    i=j ∨ conflict i j ∨ phiDot i j=(0,-1) ∨ phiDot i j=(-2,-1) := by
  revert i j
  decide

theorem conflict_iff_golden_dot (i j : Fin 12) :
    conflict i j ↔ (∑ k : Fin 3,goldenCoord i k*goldenCoord j k)=golden := by
  rw [golden_coord_dot]
  constructor
  · intro h
    rw [(actual_phi_conflict i j).1 h]
    simp [phiEval]
  · intro h
    rcases phi_dot_classes i j with he|hc|hd|hd
    · subst j
      rw [actual_phi_norm] at h
      simp [phiEval] at h
    · exact hc
    · rw [hd] at h
      have hp := golden_pos
      simp [phiEval] at h
      linarith
    · rw [hd] at h
      have hp := golden_pos
      simp [phiEval] at h
      linarith

theorem golden_norm (i : Fin 12) :
    (∑ k : Fin 3,goldenCoord i k^2)=golden+2 := by
  simp_rw [pow_two]
  rw [golden_coord_dot,actual_phi_norm]
  simp [phiEval,add_comm]

end
end D5.S3.Combinatorics.Probability.Topology.TetrahedralIcosahedralRank
