/- GID: D5/S3/LinearAlgebra/CP5LaurentDerivative
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/CP5LaurentDerivative
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rational reconstruction from the actual five-cycle triple Laurent derivative and local rank-four kernel. -/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
open Matrix
open scoped Matrix BigOperators
set_option autoImplicit false
noncomputable section
namespace D5.S3.LinearAlgebra.CP5LaurentDerivative

theorem rational_solution_of_real {ι κ : Type*} [Fintype κ] (A : Matrix ι κ ℚ)
    (b : ι → ℚ) (x : κ → ℝ)
    (h : ∀ i, (∑ j, (A i j:ℝ)*x j) = (b i:ℝ)) :
    ∃ y : κ → ℚ, ∀ i, (∑ j, A i j*y j) = b i := by
  obtain ⟨F,_,hF⟩ := LinearMap.exists_extend_of_notMem (K := ℚ)
    (p := (⊥ : Submodule ℚ ℝ)) (v := (1 : ℝ))
    (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℚ) (by simp) (1 : ℚ)
  have hrat (q : ℚ) : F (q : ℝ)=q := by
    have he : (q:ℝ)=q • (1:ℝ) := by simp [Rat.smul_def]
    rw [he, map_smul, hF, smul_eq_mul, mul_one]
  have hmul (q : ℚ) (r : ℝ) : F ((q:ℝ)*r)=q*F r := by
    have he : (q:ℝ)*r=q • r := by rw [Rat.smul_def]
    rw [he, map_smul, smul_eq_mul]
  refine ⟨fun j => F (x j), fun i => ?_⟩
  have hh := congrArg F (h i)
  simp only [map_sum, hmul, hrat] at hh
  exact hh

abbrev F5 := Fin 5
abbrev RMat := Matrix F5 F5 ℝ
abbrev QMat := Matrix F5 F5 ℚ
abbrev RVec := F5 → ℝ
abbrev QVec := F5 → ℚ
def prv (j : F5) : F5 := j-1
def nxt (j : F5) : F5 := j+1
def triple (i j : F5) : Prop := i=prv j ∨ i=j ∨ i=nxt j
instance (i j : F5) : Decidable (triple i j) := by unfold triple; infer_instance
def e (i j : F5) : ℚ :=
  if i=4 ∧ j=0 then 1 else if i=0 ∧ j=4 then -1 else 0
def shortExp (i j : F5) : ℚ :=
  if i.val + 2 < j.val then -1 else if j.val + 2 < i.val then 1 else 0

theorem triple_distinct (j : F5) : prv j≠j ∧ nxt j≠j ∧ prv j≠nxt j := by
  fin_cases j <;> decide +kernel

theorem exponent_consistent (i j c : F5) :
    triple i c → triple j c → e i c-e j c=shortExp i j := by
  fin_cases i <;> fin_cases j <;> fin_cases c <;> decide +kernel

theorem endpoint_owner (j c : F5) : triple (prv j) c → triple (nxt j) c → c=j := by
  fin_cases j <;> fin_cases c <;> decide +kernel

def castMat (A : QMat) : RMat := fun i j => A i j
def castVec (k : QVec) : RVec := fun i => k i
def derivB (B : RMat) : RMat := fun i j => (e i j:ℝ)*B i j
def derivQ (A : QMat) : QMat := fun i j => shortExp i j*A i j

theorem actual_derivative_rational (A : QMat) (B : RMat)
    (hg : castMat A = B*Bᵀ) (hs : ∀ i j, ¬ triple i j → B i j=0) :
    derivB B*Bᵀ - B*(derivB B)ᵀ = castMat (derivQ A) := by
  ext i j
  change (∑ c, (e i c:ℝ)*B i c*B j c)-(∑ c, B i c*((e j c:ℝ)*B j c)) =
    ((shortExp i j*A i j:ℚ):ℝ)
  rw [← Finset.sum_sub_distrib]
  have hh := congrFun (congrFun hg i) j
  change (A i j:ℝ) = (∑ c, B i c*B j c) at hh
  rw [Rat.cast_mul, hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hi : triple i c
  · by_cases hj : triple j c
    · have he : (e i c:ℝ)-(e j c:ℝ)=(shortExp i j:ℝ) := by
        exact_mod_cast exponent_consistent i j c hi hj
      linear_combination (B i c*B j c)*he
    · rw [hs j c hj]; ring
  · rw [hs i c hi]; ring

theorem actual_derivative_system (A : QMat) (B : RMat) (k : QVec) (u : RVec)
    (hg : castMat A=B*Bᵀ) (hs : ∀ i j, ¬ triple i j → B i j=0)
    (hk : Bᵀ*ᵥcastVec k=0)
    (hlocal : Bᵀ*ᵥu+(derivB B)ᵀ*ᵥcastVec k=0) :
    castMat A *ᵥ u = castMat (derivQ A) *ᵥ castVec k := by
  have hd : (derivB B)ᵀ*ᵥcastVec k= -(Bᵀ*ᵥu) := by
    funext i
    have h := congrFun hlocal i
    change (Bᵀ*ᵥu) i+((derivB B)ᵀ*ᵥcastVec k) i=0 at h
    change _=-(Bᵀ*ᵥu) i
    linarith
  rw [← actual_derivative_rational A B hg hs, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    hk, Matrix.mulVec_zero, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_neg, zero_sub, neg_neg,
    Matrix.mulVec_mulVec, ← hg]

theorem rational_derivative_recovery (A : QMat) (B : RMat) (k : QVec) (u : RVec)
    (hg : castMat A=B*Bᵀ) (hs : ∀ i j, ¬ triple i j → B i j=0)
    (hk : Bᵀ*ᵥcastVec k=0)
    (hlocal : Bᵀ*ᵥu+(derivB B)ᵀ*ᵥcastVec k=0)
    (hspan : ∀ v : RVec, castMat A*ᵥv=0 → ∃ t : ℝ, v=t • castVec k) :
    ∃ q : QVec, ∃ t : ℝ, u=castVec q+t • castVec k ∧
      Bᵀ*ᵥcastVec q+(derivB B)ᵀ*ᵥcastVec k=0 := by
  have hsys := actual_derivative_system A B k u hg hs hk hlocal
  have he : ∀ i, (∑ j, (A i j:ℝ)*u j) = ((derivQ A*ᵥk) i:ℝ) := by
    intro i
    have h := congrFun hsys i
    simpa [castMat,castVec,Matrix.mulVec_apply_eq_sum,Rat.cast_sum,Rat.cast_mul] using h
  obtain ⟨q,hq⟩ := rational_solution_of_real A (derivQ A*ᵥk) u he
  have hcast : castMat A*ᵥcastVec q = castMat (derivQ A)*ᵥcastVec k := by
    funext i
    have h := congrArg (fun q : ℚ => (q:ℝ)) (hq i)
    simpa [castMat,castVec,Matrix.mulVec_apply_eq_sum,Rat.cast_sum,Rat.cast_mul] using h
  have hdiff : castMat A*ᵥ(u-castVec q)=0 := by
    rw [Matrix.mulVec_sub, hsys, hcast, sub_self]
  obtain ⟨r,hr⟩ := hspan _ hdiff
  have hshift : u=castVec q+r • castVec k := by
    funext i
    have h := congrFun hr i
    change u i-castVec q i=r*castVec k i at h
    change u i=castVec q i+r*castVec k i
    linarith
  refine ⟨q,r,hshift,?_⟩
  rw [hshift, Matrix.mulVec_add, Matrix.mulVec_smul, hk, smul_zero, add_zero] at hlocal
  exact hlocal

def localCoeff (k q : QVec) (i j : F5) : ℚ := q i+e i j*k i
def minor (k q : QVec) (j : F5) : ℚ :=
  k j*localCoeff k q (nxt j) j-k (nxt j)*localCoeff k q j j
def ray (k q : QVec) (i j : F5) : ℚ :=
  if i=prv j then 1 else if i=j then
    (k (nxt j)*localCoeff k q (prv j) j-k (prv j)*localCoeff k q (nxt j) j)/minor k q j
  else if i=nxt j then
    (k (prv j)*localCoeff k q j j-k j*localCoeff k q (prv j) j)/minor k q j
  else 0

theorem sum_triple (j : F5) (f : F5 → ℝ) (hz : ∀ i, ¬ triple i j → f i=0) :
    (∑ i, f i)=f (prv j)+f j+f (nxt j) := by
  classical
  obtain ⟨hp,hn,hd⟩ := triple_distinct j
  calc
    _ = ∑ i ∈ ({prv j,j,nxt j} : Finset F5), f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact hz i (by simpa [triple] using hi)
    _ = _ := by simp [Finset.sum_insert, hp, hn.symm, hd, add_assoc]

theorem ray_identity (B : RMat) (k q : QVec) (j : F5)
    (hs : ∀ i, ¬ triple i j → B i j=0)
    (h1 : (∑ i, (k i:ℝ)*B i j)=0)
    (h2 : (∑ i, (localCoeff k q i j:ℝ)*B i j)=0)
    (hd : minor k q j ≠ 0) :
    ∀ i, B i j = (ray k q i j:ℝ)*B (prv j) j := by
  obtain ⟨hp,hn,hnp⟩ := triple_distinct j
  rw [sum_triple j _ (fun i hi => by rw [hs i hi, mul_zero])] at h1 h2
  have hdR : (minor k q j:ℝ) ≠ 0 := by exact_mod_cast hd
  have hmid : B j j = (((k (nxt j)*localCoeff k q (prv j) j-k (prv j)*localCoeff k q (nxt j) j):ℚ):ℝ)*B (prv j) j/(minor k q j:ℝ) := by
    apply (eq_div_iff hdR).2
    push_cast
    unfold minor
    push_cast
    linear_combination ((localCoeff k q (nxt j) j:ℚ):ℝ)*h1 - (k (nxt j):ℝ)*h2
  have hend : B (nxt j) j = (((k (prv j)*localCoeff k q j j-k j*localCoeff k q (prv j) j):ℚ):ℝ)*B (prv j) j/(minor k q j:ℝ) := by
    apply (eq_div_iff hdR).2
    push_cast
    unfold minor
    push_cast
    linear_combination (k j:ℝ)*h2 - ((localCoeff k q j j:ℚ):ℝ)*h1
  intro i
  by_cases hi : i=prv j
  · subst i; simp [ray]
  · by_cases hj : i=j
    · subst i
      rw [ray, ite_eq_right hp.symm, ite_eq_left rfl, Rat.cast_div]
      rw [hmid]
      ring
    · by_cases hn' : i=nxt j
      · subst i
        rw [ray, ite_eq_right hnp.symm, ite_eq_right hn, ite_eq_left rfl, Rat.cast_div]
        rw [hend]
        ring
      · rw [hs i (by simp [triple,hi,hj,hn']), ray]
        simp [hi,hj,hn']

def weighted (A : QMat) (g : QMat) (j : F5) : ℚ :=
  A (prv j) (nxt j)/g (nxt j) j

theorem weighted_factor_from_kernel (A : QMat) (B : RMat) (k q : QVec)
    (hg : castMat A=B*Bᵀ) (hn : ∀ i j, 0≤B i j)
    (hs : ∀ i j, ¬ triple i j → B i j=0)
    (hp : ∀ j, 0<B (prv j) j ∧ 0<B (nxt j) j)
    (h1 : Bᵀ*ᵥcastVec k=0)
    (h2 : Bᵀ*ᵥcastVec q+(derivB B)ᵀ*ᵥcastVec k=0)
    (hd : ∀ j, minor k q j ≠ 0) :
    ∃ g : QMat, ∃ w : QVec, (∀ i j, 0≤g i j) ∧ (∀ j, 0<w j) ∧
      ∀ i j, (∑ c, w c*g i c*g j c)=A i j := by
  let g : QMat := ray k q
  have hb1 (j : F5) : (∑ i, (k i:ℝ)*B i j)=0 := by
    have h := congrFun h1 j
    simpa [Matrix.mulVec_apply_eq_sum, castVec, mul_comm] using h
  have hb2 (j : F5) : (∑ i, (localCoeff k q i j:ℝ)*B i j)=0 := by
    have h := congrFun h2 j
    change (∑ i, B i j*(q i:ℝ))+(∑ i, ((e i j:ℝ)*B i j)*(k i:ℝ))=0 at h
    rw [← h, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [localCoeff, Rat.cast_add, Rat.cast_mul]
    ring
  have hray (i j : F5) : B i j=(g i j:ℝ)*B (prv j) j :=
    ray_identity B k q j (fun i => hs i j) (hb1 j) (hb2 j) (hd j) i
  have hg_nn (i j : F5) : 0≤g i j := by
    have he := hn i j
    rw [hray] at he
    have h : 0≤(g i j:ℝ) := nonneg_of_mul_nonneg_left he (hp j).1
    exact_mod_cast h
  have hg_pos (j : F5) : 0<(g (nxt j) j:ℝ) := by
    have he := (hp j).2
    rw [hray] at he
    exact pos_of_mul_pos_left he (hp j).1.le
  have hpair (j : F5) : (A (prv j) (nxt j):ℝ)=B (prv j) j*B (nxt j) j := by
    have h := congrFun (congrFun hg (prv j)) (nxt j)
    change (A (prv j) (nxt j):ℝ)=(∑ c, B (prv j) c*B (nxt j) c) at h
    rw [h, Finset.sum_eq_single j]
    · intro c _ hc
      by_cases hp' : triple (prv j) c
      · have hn' : ¬ triple (nxt j) c := fun ht => hc (endpoint_owner j c hp' ht)
        rw [hs _ _ hn', mul_zero]
      · rw [hs _ _ hp', zero_mul]
    · simp
  let w : QVec := weighted A g
  have hw (j : F5) : (w j:ℝ)=(B (prv j) j)^2 := by
    have he := hpair j
    rw [hray (nxt j) j] at he
    simp only [w,weighted,Rat.cast_div]
    apply (div_eq_iff (hg_pos j).ne').2
    linarith only [he, show (B (prv j) j)^2*(g (nxt j) j:ℝ) =
      B (prv j) j*((g (nxt j) j:ℝ)*B (prv j) j) by ring]
  refine ⟨g,w,hg_nn,?_,?_⟩
  · intro j
    have he : 0<(w j:ℝ) := by
      rw [hw]
      nlinarith [mul_pos (hp j).1 (hp j).1]
    exact_mod_cast he
  · intro i j
    have h : (∑ c, (w c:ℝ)*(g i c:ℝ)*(g j c:ℝ))=(A i j:ℝ) := by
      have hh := congrFun (congrFun hg i) j
      change (A i j:ℝ)=(∑ c, B i c*B j c) at hh
      rw [hh]
      apply Finset.sum_congr rfl
      intro c _
      rw [hw, hray i c, hray j c]
      ring
    exact_mod_cast h

theorem rational_weighted_from_derivative (A : QMat) (B : RMat) (k : QVec) (u : RVec)
    (hg : castMat A=B*Bᵀ) (hn : ∀ i j, 0≤B i j)
    (hs : ∀ i j, ¬ triple i j → B i j=0)
    (hp : ∀ j, 0<B (prv j) j ∧ 0<B (nxt j) j)
    (hk : Bᵀ*ᵥcastVec k=0)
    (hlocal : Bᵀ*ᵥu+(derivB B)ᵀ*ᵥcastVec k=0)
    (hspan : ∀ v : RVec, castMat A*ᵥv=0 → ∃ t : ℝ, v=t • castVec k)
    (hminor : ∀ j, (k j:ℝ)*(u (nxt j)+(e (nxt j) j:ℝ)*(k (nxt j):ℝ)) -
      (k (nxt j):ℝ)*(u j+(e j j:ℝ)*(k j:ℝ))≠0) :
    ∃ g : QMat, ∃ w : QVec, (∀ i j, 0≤g i j) ∧ (∀ j, 0<w j) ∧
      ∀ i j, (∑ c, w c*g i c*g j c)=A i j := by
  obtain ⟨q,t,hshift,hq⟩ := rational_derivative_recovery A B k u hg hs hk hlocal hspan
  apply weighted_factor_from_kernel A B k q hg hn hs hp hk hq
  intro j hzero
  apply hminor j
  have he (i : F5) : u i=(q i:ℝ)+t*(k i:ℝ) := congrFun hshift i
  rw [he j, he (nxt j)]
  have hR : ((minor k q j:ℚ):ℝ)=0 := by exact_mod_cast hzero
  unfold minor localCoeff at hR
  push_cast at hR
  linear_combination hR

end D5.S3.LinearAlgebra.CP5LaurentDerivative
