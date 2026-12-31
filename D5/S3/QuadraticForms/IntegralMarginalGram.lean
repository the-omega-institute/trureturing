/- GID: D5/S3/QuadraticForms/IntegralMarginalGram
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/IntegralMarginalGram
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Literal integer marginal incidence fibers as complete PSD Gram fibers with exact rank/support, additive target and protected categorical two-fiber transfer. -/
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Star.Real

open Matrix
open scoped Matrix
set_option autoImplicit false
namespace D5.S3.QuadraticForms.IntegralMarginalGram
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairBase {K : Type*} [CommRing K] (H : K) (x : ι → K) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) K :=
  fromBlocks (diagonal (fun _ => H)) (diagonal (fun i => x i-H))
    (diagonal (fun i => x i-H)) (diagonal (fun _ => H))

noncomputable def spin : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks 1 1 1 (-1)

noncomputable def spinInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (1/2 : ℝ) • spin

omit [Fintype ι] in
theorem spin_transpose : (spin : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).transpose = spin := by
  simp [spin, Matrix.fromBlocks_transpose]

theorem spin_sq : (spin : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spin = (2 : ℝ) • 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [spin,Matrix.fromBlocks_multiply,Matrix.one_apply] <;> split <;> ring

theorem spinInv_mul_spin : (spinInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spin = 1 := by
  rw [spinInv,Matrix.smul_mul,spin_sq,smul_smul]
  norm_num

theorem spin_mul_spinInv : (spin : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spinInv = 1 := by
  rw [spinInv,Matrix.mul_smul,spin_sq,smul_smul]
  norm_num

theorem spin_diagonal (H : ℝ) (x : ι → ℝ) :
    (spin : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) * pairBase H x * spin.transpose =
      diagonal (Sum.elim (fun i => 2*x i) (fun i => 2*(2*H-x i))) := by
  rw [spin_transpose]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    by_cases hij : i=j <;>
    simp [spin,pairBase,Matrix.fromBlocks_multiply,hij] <;> ring

theorem pairBase_psd_iff (H : ℝ) (x : ι → ℝ) :
    (pairBase H x).PosSemidef ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 2*H := by
  let D := diagonal (Sum.elim (fun i : ι => 2*x i) (fun i => 2*(2*H-x i)))
  have hD : spin * pairBase H x * spin.transpose = D := spin_diagonal H x
  have hback : spinInv * D * spinInv.transpose = pairBase H x := by
    rw [← hD]
    calc
      spinInv*(spin*pairBase H x*spin.transpose)*spinInv.transpose =
          ((spinInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spin)*pairBase H x*((spinInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spin).transpose := by
        simp [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = pairBase H x := by rw [spinInv_mul_spin]; simp
  constructor
  · intro hp i
    have h := hp.mul_mul_conjTranspose_same spin
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,hD] at h
    have h1 := (posSemidef_diagonal_iff.mp h) (Sum.inl i)
    have h2 := (posSemidef_diagonal_iff.mp h) (Sum.inr i)
    change 0 ≤ 2*x i at h1
    change 0 ≤ 2*(2*H-x i) at h2
    constructor <;> linarith
  · intro h
    have hp : D.PosSemidef := posSemidef_diagonal_iff.mpr (by
      intro z
      cases z with
      | inl i => exact mul_nonneg (by norm_num) (h i).1
      | inr i => exact mul_nonneg (by norm_num) (sub_nonneg.mpr (h i).2))
    have h' := hp.mul_mul_conjTranspose_same spinInv
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,hback] at h'
    exact h'

theorem pairBase_rank (H : ℝ) (x : ι → ℝ) (hx : ∀ i, x i < 2*H) :
    (pairBase H x).rank = Fintype.card ι + Fintype.card {i // x i ≠ 0} := by
  classical
  let D := diagonal (Sum.elim (fun i : ι => 2*x i) (fun i => 2*(2*H-x i)))
  have hD : spin * pairBase H x * spin.transpose = D := spin_diagonal H x
  have hback : spinInv * D * spinInv.transpose = pairBase H x := by
    rw [← hD]
    calc
      spinInv*(spin*pairBase H x*spin.transpose)*spinInv.transpose =
          ((spinInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spin)*pairBase H x*((spinInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)*spin).transpose := by
        simp [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = pairBase H x := by rw [spinInv_mul_spin]; simp
  have hr : (pairBase H x).rank = D.rank := by
    apply le_antisymm
    · rw [← hback]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [← hD]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [hr]
  change (diagonal (Sum.elim (fun i : ι => 2*x i) (fun i => 2*(2*H-x i)))).rank = _
  rw [rank_diagonal]
  let e : {z : ι ⊕ ι // Sum.elim (fun i => 2*x i) (fun i => 2*(2*H-x i)) z ≠ 0} ≃
      ({i // x i ≠ 0} ⊕ ι) :=
    { toFun := fun z => match z with
      | ⟨Sum.inl i,h⟩ => Sum.inl ⟨i,by simpa using h⟩
      | ⟨Sum.inr i,_⟩ => Sum.inr i
      invFun := fun z => match z with
      | Sum.inl i => ⟨Sum.inl i.val,by simpa using i.property⟩
      | Sum.inr i => ⟨Sum.inr i,by simp; linarith [hx i]⟩
      left_inv := by intro z; obtain ⟨z,hz⟩ := z; cases z <;> rfl
      right_inv := by intro z; cases z <;> rfl }
  rw [Fintype.card_congr e,Fintype.card_sum,add_comm]


section Auxiliary
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A literal base block, with all auxiliary vectors defined by the rows of W. -/
def augment {K : Type*} [CommRing K] (B : Matrix ι ι K) (W : Matrix κ ι K) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) K :=
  fromBlocks B (B*W.transpose) (W*B) (W*B*W.transpose)

def augRows {K : Type*} [CommRing K] (W : Matrix κ ι K) : Matrix (ι ⊕ κ) ι K :=
  Sum.elim (fun i => (1 : Matrix ι ι K) i) W

def augProject {K : Type*} [CommRing K] : Matrix ι (ι ⊕ κ) K :=
  fun i => Sum.elim ((1 : Matrix ι ι K) i) (fun _ => 0)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem augRows_inl {K : Type*} [CommRing K] (W : Matrix κ ι K) (i j : ι) :
    augRows W (Sum.inl i) j = (1 : Matrix ι ι K) i j := rfl

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
@[simp] theorem augRows_inr {K : Type*} [CommRing K] (W : Matrix κ ι K) (i : κ) (j : ι) :
    augRows W (Sum.inr i) j = W i j := rfl

omit [DecidableEq κ] in
theorem augProject_left {K : Type*} [CommRing K] (W : Matrix κ ι K) :
    augProject * augRows W = (1 : Matrix ι ι K) := by
  ext i j
  change (∑ k : ι ⊕ κ, augProject i k * augRows W k j) = _
  rw [Fintype.sum_sum_type]
  simp [augProject,Matrix.one_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem augment_eq {K : Type*} [CommRing K] (B : Matrix ι ι K) (W : Matrix κ ι K) :
    augment B W = augRows W * B * (augRows W).transpose := by
  ext i j
  cases i <;> cases j <;> simp [augment,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Finset.sum_mul]

omit [DecidableEq κ] in
theorem augment_recover {K : Type*} [CommRing K] (B : Matrix ι ι K) (W : Matrix κ ι K) :
    augProject * augment B W * (augProject : Matrix ι (ι ⊕ κ) K).transpose = B := by
  rw [augment_eq]
  calc
    augProject*(augRows W*B*(augRows W).transpose)*augProject.transpose =
        (augProject*augRows W)*B*(augProject*augRows W).transpose := by
      simp [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = B := by rw [augProject_left]; simp

omit [DecidableEq κ] in
theorem augment_psd_iff (B : Matrix ι ι ℝ) (W : Matrix κ ι ℝ) :
    (augment B W).PosSemidef ↔ B.PosSemidef := by
  constructor
  · intro h
    have h' := h.mul_mul_conjTranspose_same (augProject : Matrix ι (ι ⊕ κ) ℝ)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,augment_recover] at h'
    exact h'
  · intro h
    have h' := h.mul_mul_conjTranspose_same (augRows W)
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial,augment_eq] using h'

omit [DecidableEq κ] in
theorem augment_rank (B : Matrix ι ι ℝ) (W : Matrix κ ι ℝ) :
    (augment B W).rank = B.rank := by
  apply le_antisymm
  · rw [augment_eq]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

  · calc
      B.rank = (augProject*augment B W*(augProject : Matrix ι (ι ⊕ κ) ℝ).transpose).rank :=
        congrArg Matrix.rank (augment_recover B W).symm
      _ ≤ (augment B W).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem psd_zero_diag_col {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    (v : ι) (hv : G v v = 0) : ∀ i, G i v = 0 := by
  have h : star (Pi.single v (1:ℝ)) ⬝ᵥ (G *ᵥ Pi.single v 1) = 0 := by
    simpa using hv
  have hz := hG.dotProduct_mulVec_zero_iff.mp h
  intro i
  simpa using congrFun hz i

/-- Only the supporting base entries and the auxiliary norms are observed. -/
theorem augment_forced {G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hG : G.PosSemidef)
    (B : Matrix ι ι ℝ) (W : Matrix κ ι ℝ)
    (hB : G.toBlocks₁₁ = B)
    (hcross : ∀ a i, W a i ≠ 0 → G (Sum.inr a) (Sum.inl i) = (W*B) a i)
    (hdiag : ∀ a, G (Sum.inr a) (Sum.inr a) = (W*B*W.transpose) a a) :
    G = augment B W := by
  let C := G.toBlocks₁₂
  let D := G.toBlocks₂₁
  let E := G.toBlocks₂₂
  have hrep : G = fromBlocks B C D E := by
    nth_rw 1 [← G.fromBlocks_toBlocks]
    rw [hB]
  have hDC : C = D.transpose := by
    ext i j
    have h := congrFun (congrFun hG.isHermitian.eq (Sum.inl i)) (Sum.inr j)
    simpa [C,D,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁] using h.symm
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 (-W) 1
  let U : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 0 W 1
  let H := T*G*T.transpose
  have hH : H.PosSemidef := by
    simpa [H,Matrix.conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same T
  have hmul : ∀ a, (D*W.transpose) a a = (W*B*W.transpose) a a := by
    intro a
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : W a i = 0
    · simp [hi]
    · rw [show D a i = (W*B) a i from hcross a i hi,Matrix.mul_apply]
  have hmul' : ∀ a, (W*C) a a = (W*B*W.transpose) a a := by
    intro a
    rw [hDC]
    calc
      (W*D.transpose) a a = (D*W.transpose) a a := by
        simp [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]
      _ = (W*B*W.transpose) a a := hmul a
  have hHblock : H = fromBlocks B (-(B*W.transpose)+C) (-W*B+D)
      (W*B*W.transpose-D*W.transpose-W*C+E) := by
    change T*G*T.transpose = _
    rw [hrep]
    simp [T,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
      Matrix.add_mul,Matrix.neg_mul,Matrix.mul_neg,sub_eq_add_neg,Matrix.mul_assoc,add_comm,add_left_comm,add_assoc]
  have hzero : ∀ a, H (Sum.inr a) (Sum.inr a) = 0 := by
    intro a
    rw [hHblock]
    change (W*B*W.transpose) a a - (D*W.transpose) a a - (W*C) a a + E a a = 0
    rw [hmul,hmul',show E a a = (W*B*W.transpose) a a from hdiag a]
    ring
  have hz : ∀ i a, H i (Sum.inr a) = 0 := fun i a => psd_zero_diag_col hH _ (hzero a) i
  have hz' : ∀ i a, H (Sum.inr a) i = 0 := by
    intro i a
    have h := congrFun (congrFun hH.isHermitian.eq (Sum.inr a)) i
    simpa [hz i a] using h.symm
  have hcut : H = fromBlocks B 0 0 0 := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => rw [hHblock]; rfl
      | inr j => simpa using hz (Sum.inl i) j
    | inr i => cases j with
      | inl j => simpa using hz' (Sum.inl j) i
      | inr j => simpa using hz' (Sum.inr j) i
  have hu : U*T=1 := by simp [U,T,Matrix.fromBlocks_multiply]
  have hback : U*H*U.transpose = G := by
    calc
      U*H*U.transpose = (U*T)*G*(U*T).transpose := by
        simp [H,Matrix.transpose_mul,Matrix.mul_assoc]
      _ = G := by rw [hu]; simp
  rw [← hback,hcut]
  simp [U,augment,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply]

end Auxiliary


section Literal
variable {μ : Type*} [Fintype μ] [DecidableEq μ]
abbrev Vertex (ι μ : Type*) := (ι ⊕ ι) ⊕ (Unit ⊕ μ)

def u (i : ι) : Vertex ι μ := Sum.inl (Sum.inl i)
def v (i : ι) : Vertex ι μ := Sum.inl (Sum.inr i)
def p : Vertex ι μ := Sum.inr (Sum.inl ())
def q (a : μ) : Vertex ι μ := Sum.inr (Sum.inr a)

def rows {K : Type*} [Ring K] (A : Matrix μ ι K) : Matrix (Unit ⊕ μ) (ι ⊕ ι) K :=
  fun a i => match a,i with
  | Sum.inl _,Sum.inl _ => 1
  | Sum.inl _,Sum.inr _ => 0
  | Sum.inr _,Sum.inl _ => 0
  | Sum.inr a,Sum.inr i => A a i

def lift {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) :
    Matrix (Vertex ι μ) (Vertex ι μ) K := augment (pairBase H x) (rows A)

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_u_u {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (i j : ι) :
    lift A H x (u i) (u j) = if i=j then H else 0 := by
  simp [lift,augment,pairBase,u,Matrix.diagonal_apply]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_v_v {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (i j : ι) :
    lift A H x (v i) (v j) = if i=j then H else 0 := by
  simp [lift,augment,pairBase,v,Matrix.diagonal_apply]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_u_v {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (i j : ι) :
    lift A H x (u i) (v j) = if i=j then x i-H else 0 := by
  simp [lift,augment,pairBase,u,v,Matrix.diagonal_apply]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_p_u {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (i : ι) :
    lift A H x p (u i) = H := by
  simp [lift,augment,pairBase,rows,p,u,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.diagonal_apply]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_q_v {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (a : μ) (i : ι) :
    lift A H x (q a) (v i) = H*A a i := by
  simp [lift,augment,pairBase,rows,q,v,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.diagonal_apply,mul_comm]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_p_p {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) :
    lift A H x p p = Fintype.card ι * H := by
  simp [lift,augment,pairBase,rows,p,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.diagonal_apply,nsmul_eq_mul]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_q_q {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (a d : μ) :
    lift A H x (q a) (q d) = H * ∑ i, A a i*A d i := by
  simp [lift,augment,pairBase,rows,q,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.diagonal_apply,
    Finset.mul_sum,mul_comm,mul_left_comm]

omit [Fintype μ] [DecidableEq μ] in
@[simp] theorem lift_p_q {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (a : μ) :
    lift A H x p (q a) = (A*ᵥ x) a - H*∑ i, A a i := by
  simp [lift,augment,pairBase,rows,p,q,Matrix.mul_apply,Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type,Matrix.diagonal_apply,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,mul_comm]

/-- All and only prescribed coordinates of the ordinary symmetric partial Gram mask. -/
def Mask {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (b : μ → K)
    (G : Matrix (Vertex ι μ) (Vertex ι μ) K) : Prop :=
  (∀ i j, G (u i) (u j) = if i=j then H else 0) ∧
  (∀ i j, G (v i) (v j) = if i=j then H else 0) ∧
  (∀ i j, i≠j → G (u i) (v j) = 0) ∧
  (∀ i, G p (u i) = H) ∧
  (∀ a i, G (q a) (v i) = H*A a i) ∧
  G p p = Fintype.card ι * H ∧
  (∀ a d, G (q a) (q d) = H*∑ i, A a i*A d i) ∧
  (∀ a, G p (q a) = b a-H*∑ i, A a i)

omit [Fintype μ] [DecidableEq μ] in
theorem lift_mask_iff {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) (b : μ → K) :
    Mask A H b (lift A H x) ↔ A*ᵥ x=b := by
  constructor
  · intro h
    funext a
    have he := h.2.2.2.2.2.2.2 a
    rw [lift_p_q] at he
    exact sub_left_inj.mp he
  · intro h
    simp [Mask,h]
    intro i j hn he
    exact False.elim (hn he)

def recover {K : Type*} [Ring K] (H : K) (G : Matrix (Vertex ι μ) (Vertex ι μ) K) : ι → K :=
  fun i => G (u i) (v i)+H

omit [Fintype μ] [DecidableEq μ] in
theorem recover_lift {K : Type*} [CommRing K] (A : Matrix μ ι K) (H : K) (x : ι → K) :
    recover H (lift A H x) = x := by funext i; simp [recover]

omit [DecidableEq μ] in
theorem lift_psd_iff (A : Matrix μ ι ℝ) (H : ℝ) (x : ι → ℝ) :
    (lift A H x).PosSemidef ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 2*H := by
  rw [lift,augment_psd_iff,pairBase_psd_iff]

omit [DecidableEq μ] in
theorem lift_rank (A : Matrix μ ι ℝ) (H : ℝ) (x : ι → ℝ) (hx : ∀ i, x i < 2*H) :
    (lift A H x).rank = Fintype.card ι + Fintype.card {i // x i ≠ 0} := by
  rw [lift,augment_rank,pairBase_rank H x hx]

theorem mask_forces_lift {G : Matrix (Vertex ι μ) (Vertex ι μ) ℝ} (hG : G.PosSemidef)
    (A : Matrix μ ι ℝ) (H : ℝ) (b : μ → ℝ) (h : Mask A H b G) :
    G = lift A H (recover H G) := by
  let x := recover H G
  have hsym (a d : Vertex ι μ) : G a d = G d a := by
    have he := congrFun (congrFun hG.isHermitian.eq a) d
    simpa using he.symm
  have hbase : G.toBlocks₁₁ = pairBase H x := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · exact h.1 i j
    · by_cases hij : i=j
      · subst j
        simp [pairBase,Matrix.toBlocks₁₁,u,v,x,recover]
      · simpa [pairBase,Matrix.toBlocks₁₁,u,v,hij] using h.2.2.1 i j hij
    · by_cases hij : i=j
      · subst j
        simp [pairBase,Matrix.toBlocks₁₁,u,v,x,recover]
        exact hsym (v i) (u i)
      · have he := (hsym (v i) (u j)).trans (h.2.2.1 j i (Ne.symm hij))
        simpa [pairBase,Matrix.toBlocks₁₁,u,v,hij] using he
    · exact h.2.1 i j
  apply augment_forced hG _ _ hbase
  · intro a i hn
    rcases a with a|a <;> rcases i with i|i
    · have ha : a=() := Subsingleton.elim _ _
      subst a
      exact (h.2.2.2.1 i).trans (lift_p_u A H x i).symm
    · simp [rows] at hn
    · simp [rows] at hn
    · exact (h.2.2.2.2.1 a i).trans (lift_q_v A H x a i).symm
  · intro a
    rcases a with a|a
    · have ha : a=() := Subsingleton.elim _ _
      subst a
      exact h.2.2.2.2.2.1.trans (lift_p_p A H x).symm
    · exact (h.2.2.2.2.2.2.1 a a).trans (lift_q_q A H x a a).symm


/-- The grading is a positive integer-like weight on every generator. -/
def grade {K : Type*} [CommRing K] (A : Matrix μ ι K) (w : μ → K) (i : ι) : K :=
  ∑ a, w a*A a i

def height {K : Type*} [CommRing K] (w b : μ → K) : K :=
  2*(∑ a, w a*b a)

omit [DecidableEq μ] [DecidableEq ι] in
theorem grade_total {K : Type*} [CommRing K] (A : Matrix μ ι K) (w : μ → K) (x : ι → K) :
    ∑ i, grade A w i*x i = ∑ a, w a*(A*ᵥ x) a := by
  simp only [grade,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq μ] [DecidableEq ι] in
theorem positive_grade_height (A : Matrix μ ι ℝ) (w : μ → ℝ) (b : μ → ℝ) (x : ι → ℝ)
    (hw : ∀ i, 1 ≤ grade A w i) (hx : ∀ i, 0 ≤ x i) (hAx : A*ᵥ x=b) :
    0 ≤ height w b ∧ ∀ i, x i ≤ (height w b)/2 := by
  have hnon (i : ι) : 0 ≤ grade A w i*x i :=
    mul_nonneg (le_trans (by norm_num) (hw i)) (hx i)
  have hs : 0 ≤ ∑ i, grade A w i*x i := Finset.sum_nonneg fun i _ => hnon i
  have ht := grade_total A w x
  rw [hAx] at ht
  constructor
  · dsimp [height]
    rw [← ht]
    linarith
  · intro i
    have h1 : x i ≤ grade A w i*x i := by
      simpa using mul_le_mul_of_nonneg_right (hw i) (hx i)
    have h2 : grade A w i*x i ≤ ∑ j, grade A w j*x j :=
      Finset.single_le_sum (f := fun j => grade A w j*x j) (fun j _ => hnon j) (Finset.mem_univ i)
    dsimp [height]
    rw [← ht]
    linarith

/-- The entire literal completion fiber is exactly the nonnegative real linear fiber. -/
theorem real_fiber_iff (A : Matrix μ ι ℝ) (w b : μ → ℝ)
    (hw : ∀ i, 1 ≤ grade A w i) (G : Matrix (Vertex ι μ) (Vertex ι μ) ℝ) :
    (G.PosSemidef ∧ Mask A (height w b) b G) ↔
      ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ A*ᵥ x=b ∧ G=lift A (height w b) x := by
  constructor
  · rintro ⟨hp,hm⟩
    have he := mask_forces_lift hp A (height w b) b hm
    have hpl : (lift A (height w b) (recover (height w b) G)).PosSemidef := he ▸ hp
    have hml : Mask A (height w b) b (lift A (height w b) (recover (height w b) G)) := he ▸ hm
    exact ⟨_,fun i => ((lift_psd_iff _ _ _).mp hpl i).1,(lift_mask_iff _ _ _ _).mp hml,he⟩
  · rintro ⟨x,hx,hAx,rfl⟩
    obtain ⟨hH,hxH⟩ := positive_grade_height A w b x hw hx hAx
    exact ⟨(lift_psd_iff _ _ _).mpr (fun i => ⟨hx i,by linarith [hxH i]⟩),
      (lift_mask_iff _ _ _ _).mpr hAx⟩

theorem real_fiber_rank (A : Matrix μ ι ℝ) (w b : μ → ℝ)
    (hw : ∀ i, 1 ≤ grade A w i) (hH : 0 < height w b)
    (G : Matrix (Vertex ι μ) (Vertex ι μ) ℝ) (hp : G.PosSemidef)
    (hm : Mask A (height w b) b G) :
    G.rank = Fintype.card ι + Fintype.card {i // recover (height w b) G i ≠ 0} := by
  have he := mask_forces_lift hp A (height w b) b hm
  let x := recover (height w b) G
  have hpl : (lift A (height w b) x).PosSemidef := he ▸ hp
  have hx : ∀ i, 0 ≤ x i := fun i => ((lift_psd_iff _ _ _).mp hpl i).1
  have hml : Mask A (height w b) b (lift A (height w b) x) := he ▸ hm
  have hAx := (lift_mask_iff _ _ _ _).mp hml
  obtain ⟨_,hbound⟩ := positive_grade_height A w b x hw hx hAx
  have hr := lift_rank A (height w b) x (fun i => by linarith [hbound i])
  exact (congrArg Matrix.rank he).trans hr

omit [Fintype μ] [DecidableEq μ] in
theorem lift_add {K : Type*} [CommRing K] (A : Matrix μ ι K) (H J : K) (x y : ι → K) :
    lift A (H+J) (x+y) = lift A H x + lift A J y := by
  have he : pairBase (H+J) (x+y) = pairBase H x + pairBase J y := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> by_cases h : i=j <;>
      simp [pairBase,h] <;> ring
  rw [lift,he]
  simp [augment, lift,Matrix.fromBlocks_add,Matrix.mul_add,Matrix.add_mul]

omit [DecidableEq μ] [DecidableEq ι] in
theorem height_add {K : Type*} [CommRing K] (w b d : μ → K) :
    height w (b+d)=height w b+height w d := by
  simp [height,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [DecidableEq μ] in
theorem lift_target_add {K : Type*} [CommRing K] (A : Matrix μ ι K) (w b d : μ → K) (x y : ι → K) :
    lift A (height w (b+d)) (x+y)=lift A (height w b) x+lift A (height w d) y := by
  rw [height_add,lift_add]



section Cast
variable {K L : Type*} [CommRing K] [CommRing L]

omit [DecidableEq μ] [Fintype μ] [Fintype ι] in
theorem pairBase_map (f : K →+* L) (H : K) (x : ι → K) :
    (pairBase H x).map f = pairBase (f H) (f ∘ x) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> by_cases h : i=j <;>
    simp [pairBase,h]

omit [Fintype μ] [DecidableEq μ] [Fintype ι] [DecidableEq ι] in
theorem rows_map (f : K →+* L) (A : Matrix μ ι K) :
    (rows A).map f = rows (A.map f) := by
  ext i j
  cases i <;> cases j <;> simp [rows]

omit [DecidableEq μ] [Fintype μ] in
theorem lift_map (f : K →+* L) (A : Matrix μ ι K) (H : K) (x : ι → K) :
    (lift A H x).map f = lift (A.map f) (f H) (f ∘ x) := by
  have ht : ((rows A).transpose).map f = (rows (A.map f)).transpose := by
    ext i j
    change f (rows A j i) = rows (A.map f) j i
    rw [← rows_map f A]
    rfl
  simp [lift,augment,Matrix.fromBlocks_map, pairBase_map f H x, rows_map f A,
    Matrix.map_mul,ht]

omit [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] in
theorem recover_map (f : K →+* L) (H : K) (G : Matrix (Vertex ι μ) (Vertex ι μ) K) :
    f ∘ recover H G = recover (f H) (G.map f) := by
  funext i; simp [recover]

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] in
theorem height_map (f : K →+* L) (w b : μ → K) :
    f (height w b)=height (f ∘ w) (f ∘ b) := by simp [height,map_sum,map_ofNat]

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] in
theorem grade_map (f : K →+* L) (A : Matrix μ ι K) (w : μ → K) (i : ι) :
    f (grade A w i)=grade (A.map f) (f ∘ w) i := by simp [grade,map_sum]

omit [Fintype μ] [DecidableEq μ] in
theorem mask_map_iff (f : K →+* L) (hf : Function.Injective f)
    (A : Matrix μ ι K) (H : K) (b : μ → K) (G : Matrix (Vertex ι μ) (Vertex ι μ) K) :
    Mask (A.map f) (f H) (f ∘ b) (G.map f) ↔ Mask A H b G := by
  unfold Mask
  simp only [Matrix.map_apply,Function.comp_apply, ← map_mul, ← map_sub,← map_sum,
    hf.eq_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    refine ⟨?_,?_,?_,h4,h5,?_,h7,h8⟩
    · intro i j
      by_cases hij : i=j
      · simpa [hij,hf.eq_iff] using h1 i j
      · exact hf (by simpa [hij] using h1 i j)
    · intro i j
      by_cases hij : i=j
      · simpa [hij,hf.eq_iff] using h2 i j
      · exact hf (by simpa [hij] using h2 i j)
    · intro i j hn
      exact hf (by simpa using h3 i j hn)
    · exact hf (by simpa using h6)
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    refine ⟨?_,?_,?_,h4,h5,?_,h7,h8⟩
    · intro i j
      by_cases hij : i=j <;> simpa [hij] using congrArg f (h1 i j)
    · intro i j
      by_cases hij : i=j <;> simpa [hij] using congrArg f (h2 i j)
    · intro i j hn
      simpa using congrArg f (h3 i j hn)
    · simpa using congrArg f h6

end Cast


section IntegerFiber

abbrev intReal := Int.castRingHom ℝ

/-- Integral literal completion: the integer matrix itself carries the mask; PSD is real PSD. -/
def IntegralCompletion (A : Matrix μ ι ℤ) (w b : μ → ℤ)
    (G : Matrix (Vertex ι μ) (Vertex ι μ) ℤ) : Prop :=
  (G.map intReal).PosSemidef ∧ Mask A (height w b) b G

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] in
theorem cast_grade (A : Matrix μ ι ℤ) (w : μ → ℤ)
    (hw : ∀ i, 1 ≤ grade A w i) :
    ∀ i, 1 ≤ grade (A.map intReal) (intReal ∘ w) i := by
  intro i
  rw [← grade_map intReal A w i]
  change (1:ℝ) ≤ ((grade A w i : ℤ) : ℝ)
  exact_mod_cast hw i

/-- Integer matrix entries and all feasible integer joint cells correspond, with no denominator loss. -/
theorem integer_fiber_iff (A : Matrix μ ι ℤ) (w b : μ → ℤ)
    (hw : ∀ i, 1 ≤ grade A w i) (G : Matrix (Vertex ι μ) (Vertex ι μ) ℤ) :
    IntegralCompletion A w b G ↔
      ∃ x : ι → ℤ, (∀ i, 0 ≤ x i) ∧ A*ᵥ x=b ∧ G=lift A (height w b) x := by
  constructor
  · rintro ⟨hp,hm⟩
    have hmask : Mask (A.map intReal) (height (intReal ∘ w) (intReal ∘ b)) (intReal ∘ b) (G.map intReal) := by
      rw [← height_map intReal w b]
      exact (mask_map_iff intReal Int.cast_injective _ _ _ _).mpr hm
    have he := mask_forces_lift hp _ _ _ hmask
    let x := recover (height w b) G
    have he' : G.map intReal = (lift A (height w b) x).map intReal := by
      rw [lift_map intReal A (height w b) x]
      change G.map intReal = lift (A.map intReal) (intReal (height w b)) (intReal ∘ recover (height w b) G)
      rw [recover_map intReal (height w b) G,height_map intReal w b]
      exact he
    have heq : G = lift A (height w b) x := by
      ext i j
      exact Int.cast_injective (α := ℝ) (congrFun (congrFun he' i) j)
    have hAx : A*ᵥ x=b := (lift_mask_iff _ _ _ _).mp (heq ▸ hm)
    have hpl : (lift (A.map intReal) (intReal (height w b)) (intReal ∘ x)).PosSemidef := by
      rw [← lift_map]
      exact he' ▸ hp
    have hx : ∀ i, 0 ≤ x i := by
      intro i
      have h := ((lift_psd_iff _ _ _).mp hpl i).1
      change 0 ≤ (x i : ℝ) at h
      exact_mod_cast h
    exact ⟨x,hx,hAx,heq⟩
  · rintro ⟨x,hx,hAx,rfl⟩
    refine ⟨?_,(lift_mask_iff _ _ _ _).mpr hAx⟩
    have hpAx : A.map intReal *ᵥ (intReal ∘ x) = intReal ∘ b := by
      funext a
      have h := RingHom.map_mulVec intReal A x a
      rw [hAx] at h
      exact h.symm
    have hpx : ∀ i, 0 ≤ (intReal ∘ x) i := by
      intro i
      change 0 ≤ (x i : ℝ)
      exact_mod_cast hx i
    obtain ⟨hH,hbound⟩ := positive_grade_height (A.map intReal) (intReal ∘ w) (intReal ∘ b)
      (intReal ∘ x) (cast_grade A w hw) hpx hpAx
    rw [lift_map,height_map,lift_psd_iff]
    exact fun i => ⟨hpx i,by linarith [hbound i]⟩

theorem integer_fiber_unique (A : Matrix μ ι ℤ) (w b : μ → ℤ)
    (hw : ∀ i, 1 ≤ grade A w i) (G : Matrix (Vertex ι μ) (Vertex ι μ) ℤ)
    (hG : IntegralCompletion A w b G) :
    G=lift A (height w b) (recover (height w b) G) ∧
    A*ᵥ recover (height w b) G=b ∧ ∀ i, 0 ≤ recover (height w b) G i := by
  obtain ⟨x,hx,hAx,he⟩ := (integer_fiber_iff A w b hw G).mp hG
  rw [he,recover_lift]
  exact ⟨rfl,hAx,hx⟩

theorem integer_rank (A : Matrix μ ι ℤ) (w b : μ → ℤ)
    (hw : ∀ i, 1 ≤ grade A w i) (hH : 0 < height w b)
    (G : Matrix (Vertex ι μ) (Vertex ι μ) ℤ) (hg : IntegralCompletion A w b G) :
    (G.map intReal).rank = Fintype.card ι +
      Fintype.card {i // recover (height w b) G i ≠ 0} := by
  classical
  have he := (integer_fiber_unique A w b hw G hg).1
  let x := recover (height w b) G
  have hmask : Mask (A.map intReal) (height (intReal ∘ w) (intReal ∘ b)) (intReal ∘ b) (G.map intReal) := by
    rw [← height_map intReal w b]
    exact (mask_map_iff intReal Int.cast_injective _ _ _ _).mpr hg.2
  have hHr : 0 < height (intReal ∘ w) (intReal ∘ b) := by
    rw [← height_map intReal w b]
    change (0:ℝ) < ((height w b : ℤ) : ℝ)
    exact_mod_cast hH
  have hr := real_fiber_rank (A.map intReal) (intReal ∘ w) (intReal ∘ b)
    (cast_grade A w hw) hHr (G.map intReal) hg.1 hmask
  rw [hr, ← height_map intReal w b,← recover_map]
  have hcard : Fintype.card {i // (intReal ∘ x) i ≠ 0} = Fintype.card {i // x i ≠ 0} := by
    let e : {i // (intReal ∘ x) i ≠ 0} ≃ {i // x i ≠ 0} :=
      { toFun := fun i => ⟨i.val,by
          have hi := i.property
          change (x i.val : ℝ) ≠ 0 at hi
          exact_mod_cast hi⟩
        invFun := fun i => ⟨i.val,by
          change (x i.val : ℝ) ≠ 0
          exact_mod_cast i.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  exact congrArg (Fintype.card ι + ·) hcard


/-- Additivity of actual integer completion fibers over all target margins. -/
theorem integer_completion_add (A : Matrix μ ι ℤ) (w b d : μ → ℤ)
    (hw : ∀ i, 1 ≤ grade A w i)
    (G J : Matrix (Vertex ι μ) (Vertex ι μ) ℤ)
    (hG : IntegralCompletion A w b G) (hJ : IntegralCompletion A w d J) :
    IntegralCompletion A w (b+d) (G+J) := by
  obtain ⟨x,hx,hAx,he⟩ := (integer_fiber_iff A w b hw G).mp hG
  obtain ⟨y,hy,hAy,hf⟩ := (integer_fiber_iff A w d hw J).mp hJ
  refine (integer_fiber_iff A w (b+d) hw (G+J)).mpr
    ⟨x+y,fun i => add_nonneg (hx i) (hy i),?_,?_⟩
  · rw [Matrix.mulVec_add,hAx,hAy]
  · rw [he,hf,lift_target_add]

omit [Fintype ι] [DecidableEq ι] [DecidableEq μ] in
theorem recover_target_add (w b d : μ → ℤ)
    (G J : Matrix (Vertex ι μ) (Vertex ι μ) ℤ) :
    recover (height w (b+d)) (G+J)= recover (height w b) G+recover (height w d) J := by
  funext i
  simp [recover,height_add]
  ring

/-- Literal target dilation is exactly the integer nonnegative fiber at that dilation. -/
theorem integer_dilated_fiber (A : Matrix μ ι ℤ) (w b : μ → ℤ)
    (hw : ∀ i, 1 ≤ grade A w i) (k : ℕ)
    (G : Matrix (Vertex ι μ) (Vertex ι μ) ℤ) :
    IntegralCompletion A w (k • b) G ↔
      ∃ x : ι → ℤ, (∀ i,0 ≤ x i) ∧ A*ᵥ x=k • b ∧ G=lift A (height w (k • b)) x :=
  integer_fiber_iff A w (k • b) hw G

omit [Fintype μ] [DecidableEq μ] in
/-- Signed integer move equality is exactly visible in the matching base slots. -/
theorem matching_move (A : Matrix μ ι ℤ) (H : ℤ) (x y : ι → ℤ) (i : ι) :
    (lift A H x-lift A H y) (u i) (v i)=x i-y i := by
  simp


end IntegerFiber

end Literal


section Categorical
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

abbrev Owners (r l : ℕ) := (Fin (r+1) × Local l) ⊕ ((Fin (r+1) × Local l) ⊕ Fin (r+1))

/-- The three actual owner maps of the protected categorical carrier. -/
def incidence (r l : ℕ) : Matrix (Owners r l) (Cell r l) ℤ :=
  fun a z => match a with
  | Sum.inl a => if first z=a then 1 else 0
  | Sum.inr (Sum.inl a) => if second z=a then 1 else 0
  | Sum.inr (Sum.inr a) => if third z=a then 1 else 0

def categoricalWeight (r l : ℕ) : Owners r l → ℤ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

def marginals (r l : ℕ) (x : Cell r l → ℤ) : Owners r l → ℤ :=
  Sum.elim (marginal first x) (Sum.elim (marginal second x) (thirdMarg x))

/-- One complete owner channel provides a unit positive grading for every actual cell. -/
theorem incidence_grade (r l : ℕ) (z : Cell r l) :
    grade (incidence r l) (categoricalWeight r l) z=1 := by
  simp [grade,incidence,categoricalWeight,Fintype.sum_sum_type]

theorem incidence_mulVec (r l : ℕ) (x : Cell r l → ℤ) :
    incidence r l *ᵥ x = marginals r l x := by
  funext a
  rcases a with a|a
  · simp [incidence,marginals,marginal,Matrix.mulVec,dotProduct,ite_mul]
  · rcases a with a|a
    · simp [incidence,marginals,marginal,Matrix.mulVec,dotProduct,ite_mul]
    · simp [incidence,marginals,thirdMarg,Matrix.mulVec,dotProduct,ite_mul]

def CategoricalCompletion (r l : ℕ) (b : Owners r l → ℤ)
    (G : Matrix (Vertex (Cell r l) (Owners r l)) (Vertex (Cell r l) (Owners r l)) ℤ) : Prop :=
  IntegralCompletion (incidence r l) (categoricalWeight r l) b G

/-- Actual three-channel categorical fibers, not arbitrary substituted owner predicates. -/
theorem actual_marginal_fiber (r l : ℕ) (b : Owners r l → ℤ)
    (G : Matrix (Vertex (Cell r l) (Owners r l)) (Vertex (Cell r l) (Owners r l)) ℤ) :
    CategoricalCompletion r l b G ↔
      ∃ x : Cell r l → ℤ, (∀ z, 0 ≤ x z) ∧ marginals r l x=b ∧
        G=lift (incidence r l) (height (categoricalWeight r l) b) x := by
  rw [CategoricalCompletion,integer_fiber_iff]
  · simp only [incidence_mulVec]
  · intro i; rw [incidence_grade]

def asInteger (r l : ℕ) (x : Cell r l → ℕ) : Cell r l → ℤ :=
  fun z => x z

theorem marginals_sub (r l : ℕ) (x y : Cell r l → ℤ) :
    marginals r l (x-y)=marginals r l x-marginals r l y := by
  simp only [← incidence_mulVec, Matrix.mulVec_sub]

theorem sameLiteral_marginals (r l : ℕ) (x y : Cell r l → ℕ) :
    SameLiteral x y ↔ marginals r l (asInteger r l x)=marginals r l (asInteger r l y) := by
  have hd : diff x y=asInteger r l x-asInteger r l y := rfl
  rw [← sub_eq_zero,← marginals_sub,← hd]
  constructor
  · intro h
    funext a
    rcases a with a|a
    · exact h.1 a
    · rcases a with a|a
      · exact h.2.1 a
      · exact h.2.2 a
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a; exact congrFun h (Sum.inl a)
    · intro a; exact congrFun h (Sum.inr (Sum.inl a))
    · intro a; exact congrFun h (Sum.inr (Sum.inr a))

/-- The protected primitive exactly-two table fiber becomes an exactly-two literal integer PSD fiber. -/
theorem actual_primitive_two_completions (r l : ℕ)
    (G : Matrix (Vertex (Cell r l) (Owners r l)) (Vertex (Cell r l) (Owners r l)) ℤ) :
    let b := marginals r l (asInteger r l (neg r l))
    let H := height (categoricalWeight r l) b
    CategoricalCompletion r l b G ↔
      G=lift (incidence r l) H (asInteger r l (pos r l)) ∨
      G=lift (incidence r l) H (asInteger r l (neg r l)) := by
  dsimp only
  rw [actual_marginal_fiber]
  constructor
  · rintro ⟨x,hx,hb,hG⟩
    let y : Cell r l → ℕ := fun i => (x i).toNat
    have hy : asInteger r l y=x := by
      funext i
      exact Int.toNat_of_nonneg (hx i)
    have hsame : SameLiteral y (neg r l) := (sameLiteral_marginals r l y _).mpr (hy.symm ▸ hb)
    rcases (literal_incidence_exact_two_fibre y).mp hsame with hp|hn
    · left; rw [← hy,hp] at hG; exact hG
    · right; rw [← hy,hn] at hG; exact hG
  · rintro (hp|hn)
    · refine ⟨asInteger r l (pos r l),fun i => Int.natCast_nonneg _,?_,hp⟩
      exact (sameLiteral_marginals r l _ _).mp
        ((literal_incidence_exact_two_fibre (pos r l)).mpr (Or.inl rfl))
    · exact ⟨asInteger r l (neg r l),fun i => Int.natCast_nonneg _,rfl,hn⟩



/-- The two protected primitive tables remain distinct complete Gram matrices. -/
theorem actual_primitive_distinct (r l : ℕ) :
    let b := marginals r l (asInteger r l (neg r l))
    let H := height (categoricalWeight r l) b
    lift (incidence r l) H (asInteger r l (pos r l)) ≠
      lift (incidence r l) H (asInteger r l (neg r l)) := by
  dsimp only
  intro h
  have he := congrArg (recover (height (categoricalWeight r l)
    (marginals r l (asInteger r l (neg r l))))) h
  rw [recover_lift,recover_lift] at he
  have hi := congrFun he ((0 : Fin (r+1)), (0 : Local l), true)
  simp [asInteger,pos,D5.S3.Combinatorics.Probability.FixedAlphabetMarkov.neg] at hi

/-- The literal observed height is twice the total of the actual categorical table. -/
theorem categorical_height (r l : ℕ) (x : Cell r l → ℤ) :
    height (categoricalWeight r l) (marginals r l x)=2*∑ i, x i := by
  rw [← incidence_mulVec]
  unfold height
  rw [← grade_total]
  simp [incidence_grade]

end Categorical
end D5.S3.QuadraticForms.IntegralMarginalGram
