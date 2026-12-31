/- GID: D5/S3/LinearAlgebra/RationalCPOrderSix
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPOrderSix
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact real CP factor and impossibility of every finite rational nonnegative Gram factorization at order six. -/
import D5.S3.LinearAlgebra.RationalCPOrderSixExposure

noncomputable section
open Matrix Set Filter
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPOrderSix
open D5.S3.LinearAlgebra.RationalCPOrderSixStationarity
open D5.S3.LinearAlgebra.RationalCPOrderSixData
open D5.S3.LinearAlgebra.RationalCPOrderSixExposure

def twistVec (a : Fin 6) (x : Vec) : Vec := fun i => signR a i * x i

theorem zero_arc_kernel (x : Vec) (a : Fin 6) (ha : ∀ i, x i ≠ 0 → arc a i)
    (hq : quad S x = 0) :
    ∀ k : Fin 2, (∑ i, twistVec a x i * eval (Wdata i k)) = 0 := by
  let u : Vec := fun i => twistVec a x i * eval (Wdata i 0)
  let v : Vec := fun i => twistVec a x i * eval (Wdata i 1)
  have he : quad S x = (∑ i, u i)^2 + t*(∑ i, v i)^2 := by
    calc
      quad S x = ∑ i, ∑ j, (u i*u j+t*(v i*v j)) := by
        simp only [quad, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hi : x i = 0
        · simp [hi,u,v,twistVec]
        · by_cases hj : x j = 0
          · simp [hj,u,v,twistVec]
          · have h := congrArg eval (arc_gram a i j (ha i hi) (ha j hj))
            simp only [eval_mul, eval_add] at h
            have ht : eval (0,1) = t := by simp [eval]
            rw [ht] at h
            change x i * (S i j * x j) = _
            change S i j = _ at h
            rw [h]
            dsimp [u,v,twistVec,signR]
            ring
      _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp_rw [← Finset.sum_mul]
        ring
  rw [hq] at he
  have hu : ∑ i, u i = 0 := by
    have ht : 0 ≤ t*(∑ i, v i)^2 := mul_nonneg t_pos.le (sq_nonneg _)
    nlinarith [sq_nonneg (∑ i, u i)]
  have hv : ∑ i, v i = 0 := by
    have hm : t*(∑ i, v i)^2 = 0 := by rw [hu] at he; linarith
    have hsq : (∑ i, v i)^2 = 0 := (mul_eq_zero.mp hm).resolve_left t_pos.ne'
    exact sq_eq_zero_iff.mp hsq
  intro k
  fin_cases k
  · exact hu
  · exact hv

def IsGramQ {κ : Type*} [Fintype κ] (b : Fin 6 → κ → ℚ) : Prop :=
  ∀ i j, (∑ k, b i k*b j k) = witness i j

def IsGramR {κ : Type*} [Fintype κ] (b : Fin 6 → κ → ℝ) : Prop :=
  ∀ i j, (∑ k, b i k*b j k) = (witness i j : ℝ)

theorem realGram_exists : ∃ b : Fin 6 → Fin 12 → ℝ, IsGramR b ∧ ∀ i k, 0 ≤ b i k := by
  let b : Fin 6 → Fin 12 → ℝ := fun i k => Real.sqrt (eval (weights k))*eval (atoms k i)
  refine ⟨b,?_,fun i k => mul_nonneg (Real.sqrt_nonneg _) (eval_nn (atoms_nn k i))⟩
  intro i j
  have h := congrArg eval (gram_pair_eq i j)
  rw [eval_sum] at h
  simp_rw [eval_mul] at h
  have hw : eval (witness i j,0) = (witness i j:ℝ) := by simp [eval]
  rw [hw] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [b]
  calc
    _ = (Real.sqrt (eval (weights k)))^2*(eval (atoms k i)*eval (atoms k j)) := by ring
    _ = _ := by rw [Real.sq_sqrt (eval_nn (weights_nn k))]

theorem exposure : (∑ i : Fin 6, ∑ j : Fin 6, S i j * (witness i j:ℝ))=0 := by
  have h := congrArg eval exposure_eq
  simp_rw [eval_sum, eval_mul] at h
  simpa [S,eval] using h

theorem gram_exposure_atoms {κ : Type*} [Fintype κ] (b : Fin 6 → κ → ℝ)
    (hg : IsGramR b) (hn : ∀ i k, 0 ≤ b i k) :
    ∀ k, quad S (fun i => b i k) = 0 := by
  change ∀ i j, (∑ k, b i k*b j k) = (witness i j:ℝ) at hg
  have hsum : (∑ k, quad S (fun i => b i k)) = 0 := by
    calc
      _ = ∑ k, ∑ i : Fin 6, ∑ j : Fin 6, S i j * (b i k*b j k) := by
        simp only [quad,dotProduct,Matrix.mulVec_apply_eq_sum,Finset.mul_sum]
        congr 1
        funext k
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ k, S i j*(b i k*b j k) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ i : Fin 6, ∑ j : Fin 6, S i j * (∑ k, b i k*b j k) := by
        simp_rw [Finset.mul_sum]
      _ = _ := by simp_rw [hg]; exact exposure
  exact fun k => (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => copositive _ (fun i => hn i l))).mp hsum k (Finset.mem_univ k)

def qsign (a i : Fin 6) : ℚ := if i.val < a.val then -1 else 1
def qshort (i j : Fin 6) : ℚ := if i.val + 3 < j.val ∨ j.val + 3 < i.val then -1 else 1
theorem sign_cast (a i : Fin 6) : (qsign a i : ℝ) = signR a i := by
  unfold qsign signR signP
  split_ifs <;> norm_num [eval]
theorem short_cast (i j : Fin 6) : (qshort i j : ℝ) = eval (shortSign i j) := by
  unfold qshort shortSign
  split_ifs <;> norm_num [eval]

theorem no_rational_gram {κ : Type*} [Fintype κ] (b : Fin 6 → κ → ℚ)
    (hg : IsGramQ b) (hn : ∀ i k, 0 ≤ b i k) : False := by
  classical
  let br : Fin 6 → κ → ℝ := fun i k => b i k
  have hgr : IsGramR br := by
    intro i j
    dsimp [br]
    exact_mod_cast hg i j
  have hnr : ∀ i k, 0 ≤ br i k := by
    intro i k
    dsimp [br]
    exact_mod_cast hn i k
  have hzero := gram_exposure_atoms br hgr hnr
  choose a ha using fun k : κ => arc_of_zero (fun i => br i k) (fun i => hnr i k) (hzero k)
  let c : Fin 6 → κ → ℚ := fun i k => qsign (a k) i * b i k
  let M : Fin 6 → Fin 6 → ℚ := fun i j => ∑ k, c i k*c j k
  have hcast (i : Fin 6) (k : κ) : ((c i k : ℚ) : ℝ) = twistVec (a k) (fun i => br i k) i := by
    simp [c,br,twistVec,Rat.cast_mul,sign_cast]
  have hkern (k : κ) (p : Fin 2) :
      (∑ i : Fin 6, ((c i k : ℚ):ℝ)*eval (Wdata i p))=0 := by
    simp_rw [hcast]
    exact zero_arc_kernel _ (a k) (ha k) (hzero k) p
  have hMkern (i : Fin 6) (p : Fin 2) :
      (∑ j : Fin 6, ((M i j : ℚ):ℝ)*eval (Wdata j p))=0 := by
    simp only [M,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hkern, mul_zero, Finset.sum_const_zero]
  have hshort (i j : Fin 6) (h : ¬ opposite i j) : M i j = qshort i j * witness i j := by
    rw [← hg i j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hi : b i k = 0
    · simp [c,hi]
    · by_cases hj : b j k = 0
      · simp [c,hj]
      · have hir : br i k ≠ 0 := by dsimp [br]; exact_mod_cast hi
        have hjr : br j k ≠ 0 := by dsimp [br]; exact_mod_cast hj
        have hs := congrArg eval (short_sign_consistent (a k) i j (ha k i hir) (ha k j hjr) h)
        rw [eval_mul] at hs
        change signR (a k) i * signR (a k) j = eval (shortSign i j) at hs
        rw [← sign_cast, ← sign_cast, ← short_cast] at hs
        have hq : qsign (a k) i * qsign (a k) j = qshort i j := by exact_mod_cast hs
        simp only [c]
        calc
          _ = (qsign (a k) i*qsign (a k) j)*(b i k*b j k) := by ring
          _ = _ := by rw [hq]
  have hactual (i j : Fin 6) (h : ¬ opposite i j) :
      ((M i j : ℚ):ℝ) = eval (twistData i j) := by
    rw [hshort i j h, twist_short_eq i j h, eval_mul, Rat.cast_mul, short_cast]
    simp [eval]
  have htkern (i : Fin 6) (p : Fin 2) :
      (∑ j : Fin 6, eval (twistData i j)*eval (Wdata j p))=0 := by
    have h := congrArg eval (twist_kernel i p)
    rw [eval_sum] at h
    simp_rw [eval_mul] at h
    simpa [eval] using h
  have hdif : (∑ j : Fin 6, (((M 0 j : ℚ):ℝ)-eval (twistData 0 j))*eval (Wdata j 1))=0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hMkern, htkern, sub_zero]
  have single : (((M 0 3 : ℚ):ℝ)-eval (twistData 0 3))*eval (Wdata 3 1)=0 := by
    rw [Finset.sum_eq_single (3 : Fin 6)] at hdif
    · exact hdif
    · intro j _ hj
      have h : ¬ opposite 0 j := by
        unfold opposite
        have hjv : j.val ≠ 3 := fun he => hj (Fin.ext he)
        omega
      rw [hactual 0 j h, sub_self, zero_mul]
    · simp
  have hw : eval (Wdata 3 1) ≠ 0 := by
    intro h
    have hpair := eval_eq_zero h
    have hneq : Wdata 3 1 ≠ 0 := by decide +kernel
    exact hneq hpair
  have he := (mul_eq_zero.mp single).resolve_right hw
  have hz : eval (twistData 0 3 - (M 0 3,0)) = 0 := by
    have h : eval (twistData 0 3 - (M 0 3,0)) =
        eval (twistData 0 3) - ((M 0 3 : ℚ):ℝ) := by
      rw [sub_eq_add_neg, eval_add, eval_neg]
      simp [eval]
      ring
    linarith
  have hpair := eval_eq_zero hz
  have hc := congrArg Prod.snd hpair
  rw [twist03] at hc
  norm_num at hc

theorem rational_nonfactorization : ¬ ∃ (m : ℕ) (b : Fin 6 → Fin m → ℚ),
    IsGramQ b ∧ ∀ i k, 0 ≤ b i k := by
  rintro ⟨m,b,hg,hn⟩
  exact no_rational_gram b hg hn

end D5.S3.LinearAlgebra.RationalCPOrderSix
