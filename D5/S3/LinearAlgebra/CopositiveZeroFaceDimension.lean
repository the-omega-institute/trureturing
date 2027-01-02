/- GID: D5/S3/LinearAlgebra/CopositiveZeroFaceDimension
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/CopositiveZeroFaceDimension
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rank-one zero-ray membership in the literal finite nonnegative Gram face, and its dimension lower bound from basis rays and one off-diagonal witness. -/
import D5.S3.LinearAlgebra.Copositive
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
open Matrix
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace D5.S3.LinearAlgebra.CopositiveZeroFaceDimension
open D5.S3.LinearAlgebra.Copositive
variable {n : Type*} [Fintype n] [DecidableEq n]

def Outer (v : n → ℝ) : Matrix n n ℝ := vecMulVec v v
def IsCP (X : Matrix n n ℝ) : Prop :=
  ∃ d : ℕ, ∃ B : Matrix n (Fin d) ℝ, (∀ i j, 0≤B i j) ∧ B*Bᵀ=X
def pairing (S X : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, S i j * X i j
def zeroFace (S : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {X | IsCP X ∧ pairing S X=0}
def zeroRay (S : Matrix n n ℝ) (v : n → ℝ) : Prop :=
  (∀ i,0≤v i) ∧ v ⬝ᵥ (S *ᵥ v)=0

theorem outerIsCP (v : n → ℝ) (hv : ∀ i,0≤v i) : IsCP (Outer v) := by
  refine ⟨1,fun i _ => v i,fun i _ => hv i,?_⟩
  ext i j
  change (∑ k : Fin 1, v i * v j)=v i*v j
  simp

theorem pairingOuter (S : Matrix n n ℝ) (v : n → ℝ) :
    pairing S (Outer v)=v ⬝ᵥ (S *ᵥ v) := by
  simp only [pairing,Outer,Matrix.vecMulVec_apply,dotProduct,Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem outerMemZeroFace (S : Matrix n n ℝ) (v : n → ℝ) (hv : zeroRay S v) :
    Outer v ∈ zeroFace S := ⟨outerIsCP v hv.1,(pairingOuter S v).trans hv.2⟩

theorem compatibleZero (S : Matrix n n ℝ) (hS : COP S) (u v : n → ℝ)
    (hu : zeroRay S u) (hv : zeroRay S v) (h : u ⬝ᵥ (S *ᵥ v)=0) :
    zeroRay S (u+v) := by
  have hs : Sᵀ=S := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1.eq
  have hh := Matrix.dotProduct_transpose_mulVec S u v
  rw [hs,h] at hh
  refine ⟨fun i=>add_nonneg (hu.1 i) (hv.1 i),?_⟩
  rw [Matrix.mulVec_add,dotProduct_add,add_dotProduct,add_dotProduct,hu.2,hv.2,h,← hh]
  ring

def congruence (R : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun X := R*X*Rᵀ
  map_add' X Y := by simp [Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul,Matrix.smul_mul]

theorem congruenceOuter (R : Matrix n n ℝ) (v : n → ℝ) :
    congruence R (Outer v)=Outer (R *ᵥ v) := by
  change R*vecMulVec v v*Rᵀ=_
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.vecMul_transpose]
  rfl

def unit (i : n) : n → ℝ := fun j => if j=i then 1 else 0

def rayFamily (v : n → n → ℝ) (w : n → ℝ) : Option n → Matrix n n ℝ
  | none => Outer w
  | some i => Outer (v i)

theorem coordinateFamilyIndependent (v : n → n → ℝ) (w : n → ℝ)
    (R : Matrix n n ℝ) (hR : ∀ i,R *ᵥ v i=unit i)
    (a b : n) (hab : a≠b) (ha : (R *ᵥ w) a≠0) (hb : (R *ᵥ w) b≠0) :
    LinearIndependent ℝ (rayFamily v w) := by
  apply LinearIndependent.of_comp (congruence R)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have he (i j : n) := congrFun (congrFun hg i) j
  have hoff := he a b
  simp only [Fintype.sum_option,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Function.comp_apply,rayFamily,congruenceOuter,Matrix.zero_apply] at hoff
  simp only [hR,Outer,Matrix.vecMulVec_apply] at hoff
  have hzero (i : n) : unit i a * unit i b=0 := by
    by_cases hia : a=i
    · have hbi : b≠i := by intro he; exact hab (hia.trans he.symm)
      simp [unit,hia,hbi]
    · simp [unit,hia]
  have hzsum : (∑ i : n, g (some i)*(unit i a * unit i b))=0 := by simp [hzero]
  rw [hzsum,add_zero] at hoff
  have hg0 : g none=0 := (mul_eq_zero.mp hoff).resolve_right (mul_ne_zero ha hb)
  intro i
  cases i with
  | none => exact hg0
  | some i =>
    have hd := he i i
    simp only [Fintype.sum_option,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Function.comp_apply,rayFamily,congruenceOuter,Matrix.zero_apply,hg0,zero_mul,zero_add] at hd
    simp only [hR,Outer,Matrix.vecMulVec_apply] at hd
    rw [Finset.sum_eq_single i] at hd
    · simpa [unit] using hd
    · intro j _ hji
      simp [unit,Ne.symm hji]
    · simp

theorem dimensionLower (S R : Matrix n n ℝ) (v : n → n → ℝ) (w : n → ℝ)
    (hv : ∀ i,zeroRay S (v i)) (hw : zeroRay S w)
    (hR : ∀ i,R *ᵥ v i=unit i)
    (a b : n) (hab : a≠b) (ha : (R *ᵥ w) a≠0) (hb : (R *ᵥ w) b≠0) :
    Fintype.card n+1≤Module.finrank ℝ (Submodule.span ℝ (zeroFace S)) := by
  have hi := coordinateFamilyIndependent v w R hR a b hab ha hb
  have hsub : Set.range (rayFamily v w) ⊆ zeroFace S := by
    rintro _ ⟨i,rfl⟩
    cases i with
    | none => exact outerMemZeroFace S w hw
    | some i => exact outerMemZeroFace S (v i) (hv i)
  have hsubmod : Submodule.span ℝ (Set.range (rayFamily v w)) ≤ Submodule.span ℝ (zeroFace S) := Submodule.span_mono hsub
  have hdim := Submodule.finrank_mono hsubmod
  rw [finrank_span_eq_card hi,Fintype.card_option] at hdim
  exact hdim

theorem compatibleDimensionLower (S R : Matrix n n ℝ) (hS : COP S)
    (v : n → n → ℝ) (hv : ∀ i,zeroRay S (v i))
    (hR : ∀ i,R *ᵥ v i=unit i) (a b : n) (hab : a≠b)
    (hc : v a ⬝ᵥ (S *ᵥ v b)=0) :
    Fintype.card n+1≤Module.finrank ℝ (Submodule.span ℝ (zeroFace S)) := by
  apply dimensionLower S R v (v a+v b) hv (compatibleZero S hS _ _ (hv a) (hv b) hc) hR a b hab
  · rw [Matrix.mulVec_add,hR a,hR b]
    simp [unit,hab]
  · rw [Matrix.mulVec_add,hR a,hR b]
    simp [unit,Ne.symm hab]

end D5.S3.LinearAlgebra.CopositiveZeroFaceDimension
