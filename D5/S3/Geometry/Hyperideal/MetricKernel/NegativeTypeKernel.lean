/- GID: D5/S3/Geometry/Hyperideal/MetricKernel/NegativeTypeKernel
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/MetricKernel/NegativeTypeKernel
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.PosDef]
   utility: none
   digest: Conditional negative type implies strict mean-zero positivity of the five-plane Gram and a strict face sign. -/

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

noncomputable section
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace D5.S3.Geometry.Hyperideal.MetricKernel.NegativeTypeKernel

def kernelQuad {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * K i j * x j

def CND {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, (∑ i, x i) = 0 → kernelQuad K x ≤ 0

def StrictZeroSum {ι : Type*} [Fintype ι] (K : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, (∑ i, x i) = 0 → x ≠ 0 → 0 < kernelQuad K x

def liftedGram {ι κ : Type*} [DecidableEq ι] (K : Matrix κ κ ℝ) (t : ι → κ) :
    Matrix ι ι ℝ :=
  fun i j => if i = j then 1 else - K (t i) (t j)

def pushType {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (t : ι → κ) (x : ι → ℝ) (a : κ) : ℝ :=
  ∑ i, if t i = a then x i else 0

theorem pushType_weighted {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → κ) (x : ι → ℝ) (f : κ → ℝ) :
    (∑ a, pushType t x a * f a) = ∑ i, x i * f (t i) := by
  simp only [pushType, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [ite_mul, eq_comm]

theorem pushType_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (t : ι → κ) (x : ι → ℝ) :
    (∑ a, pushType t x a) = ∑ i, x i := by
  simpa using pushType_weighted t x (fun _ => 1)

theorem pushed_quad {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix κ κ ℝ) (t : ι → κ) (x : ι → ℝ) :
    kernelQuad K (pushType t x) = ∑ i, ∑ j, x i * K (t i) (t j) * x j := by
  unfold kernelQuad
  calc
    _ = ∑ a, pushType t x a * (∑ b, pushType t x b * K a b) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ∑ i, x i * (∑ b, pushType t x b * K (t i) b) :=
      pushType_weighted _ _ _
    _ = ∑ i, ∑ j, x i * K (t i) (t j) * x j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pushType_weighted, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem lifted_gram_quad {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (K : Matrix κ κ ℝ) (t : ι → κ) (x : ι → ℝ) :
    kernelQuad (liftedGram K t) x =
      (∑ i, (1 + K (t i) (t i)) * (x i)^2) - kernelQuad K (pushType t x) := by
  rw [pushed_quad]
  unfold kernelQuad liftedGram
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hh : ∑ j ∈ Finset.univ.erase i, x i * (if i = j then 1 else -K (t i) (t j)) * x j =
      -(∑ j ∈ Finset.univ.erase i, x i * K (t i) (t j) * x j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    ring
  rw [hh, ite_eq_left rfl]
  ring

theorem cnd_lift_strict {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (K : Matrix κ κ ℝ)
    (hK : CND K) (hd : ∀ a, -1 < K a a) (t : ι → κ) :
    StrictZeroSum (liftedGram K t) := by
  intro x hx hn
  rw [lifted_gram_quad]
  have hpush : (∑ a, pushType t x a) = 0 := by rw [pushType_sum, hx]
  have hk := hK _ hpush
  have hnon (i : ι) : 0 ≤ (1 + K (t i) (t i)) * (x i)^2 :=
    mul_nonneg (by linarith [hd (t i)]) (sq_nonneg _)
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < (1 + K (t i) (t i)) * (x i)^2 :=
    mul_pos (by linarith [hd (t i)]) (sq_pos_of_ne_zero hi)
  have hs := Finset.sum_pos' (fun j _ => hnon j) ⟨i, Finset.mem_univ i, hpos⟩
  linarith


/-- Elementary finite proof of the nonnegative min kernel, subtracting the
smallest retained radius and deleting its now-zero row and column. -/
theorem min_quad_nonneg_on {ι : Type*} [DecidableEq ι] (s : Finset ι) :
    ∀ (r x : ι → ℝ), (∀ i ∈ s, 0 ≤ r i) →
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, x i * min (r i) (r j) * x j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro r x hr
    by_cases hs : s = ∅
    · simp [hs]
    have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
    obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image s r hne
    let r' : ι → ℝ := fun i => r i-r k
    have hnon (i : ι) (hi : i ∈ s) : 0 ≤ r' i := sub_nonneg.mpr (hmin i hi)
    have hzero : r' k = 0 := by simp [r']
    have hminshift (i j : ι) : min (r i) (r j) = r k + min (r' i) (r' j) := by
      rcases le_total (r i) (r j) with hij|hji
      · rw [min_eq_left hij, min_eq_left (sub_le_sub_right hij (r k))]
        simp
      · rw [min_eq_right hji, min_eq_right (sub_le_sub_right hji (r k))]
        simp
    have hsplit :
        (∑ i ∈ s, ∑ j ∈ s, x i * min (r i) (r j) * x j) =
          r k * (∑ i ∈ s, x i)^2 +
           ∑ i ∈ s, ∑ j ∈ s, x i * min (r' i) (r' j) * x j := by
      simp_rw [hminshift, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hrem :
        (∑ i ∈ s, ∑ j ∈ s, x i * min (r' i) (r' j) * x j) =
          ∑ i ∈ s.erase k, ∑ j ∈ s.erase k, x i * min (r' i) (r' j) * x j := by
      rw [← Finset.sum_erase_add _ _ hk]
      have hkrow : (∑ j ∈ s, x k * min (r' k) (r' j) * x j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp [hzero, min_eq_left (hnon j hj)]
      rw [hkrow, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_erase_add _ _ hk]
      have hh := hnon i (Finset.mem_of_mem_erase hi)
      simp [hzero, min_eq_right hh]
    rw [hsplit,hrem]
    apply add_nonneg (mul_nonneg (hr k hk) (sq_nonneg _))
    exact ih _ (Finset.erase_ssubset hk) r' x
      (fun i hi => hnon i (Finset.mem_of_mem_erase hi))

theorem min_kernel_psd {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (Matrix.of fun i j => min (r i) (r j)).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, min_comm]
  · intro x
    have h := min_quad_nonneg_on (Finset.univ : Finset ι) r x (fun i _ => hr i)
    simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h

theorem max_kernel_cnd {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    CND (Matrix.of fun i j => max (r i) (r j)) := by
  classical
  intro x hx
  have h := min_quad_nonneg_on (Finset.univ : Finset ι) r x (fun i _ => hr i)
  have hid (i j : ι) : max (r i) (r j) = r i + r j - min (r i) (r j) := by
    rcases le_total (r i) (r j) with h|h
    · rw [max_eq_right h,min_eq_left h]; ring
    · rw [max_eq_left h,min_eq_right h]; ring
  unfold kernelQuad
  simp_rw [Matrix.of_apply, hid, mul_sub, mul_add, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h₁ : (∑ i, ∑ j, x i * r i * x j) = 0 := by
    simp [← Finset.mul_sum,hx]
  have h₂ : (∑ i, ∑ j, x i * r j * x j) = 0 := by
    rw [Finset.sum_comm]
    have he (j : ι) : (∑ i, x i * r j * x j) = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hx]
      ring
    simp [he]
  rw [h₁,h₂]
  linarith

def sharedGram (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1,-a,-b; -a,1,-c; -b,-c,1]

def projectionDot (a b c : ℝ) (p q : Fin 3 → ℝ) : ℝ :=
  p ⬝ᵥ (sharedGram a b c) *ᵥ q

/-- Literal 5×5 Gram with the cross columns H p and H q. -/
def projectedFaceGram (a b c : ℝ) (p q : Fin 3 → ℝ) (d : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  let B := (sharedGram a b c) *ᵥ p
  let C := (sharedGram a b c) *ᵥ q
  !![1,-a,-b,B 0,C 0; -a,1,-c,B 1,C 1; -b,-c,1,B 2,C 2;
     B 0,B 1,B 2,1,d; C 0,C 1,C 2,d,1]

def faceSchur (a b c : ℝ) (p q : Fin 3 → ℝ) (d u v : ℝ) : ℝ :=
  (1-projectionDot a b c p p)*u^2 +
    2*(d-projectionDot a b c p q)*u*v +(1-projectionDot a b c q q)*v^2

def exposedVec (p q : Fin 3 → ℝ) (u v w : ℝ) : Fin 5 → ℝ :=
  ![-u*p 0-v*q 0+w, -u*p 1-v*q 1+w, -u*p 2-v*q 2, u,v]

theorem exact_schur_completion (a b c : ℝ) (p q : Fin 3 → ℝ) (d u v w : ℝ) :
    kernelQuad (projectedFaceGram a b c p q d) (exposedVec p q u v w) =
      faceSchur a b c p q d u v + (2-2*a)*w^2 := by
  simp [kernelQuad,projectedFaceGram,exposedVec,faceSchur,projectionDot,
    sharedGram,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  ring

/-- The common mean-zero hyperplane is strictly positive; the negative
direction (1,1,0,0,0) allows arbitrary Schur test vectors to be exposed
on it. No spectral or numerical eigensolver is used. -/
theorem face_schur_strict (a b c : ℝ) (p q : Fin 3 → ℝ) (d : ℝ)
    (ha : 1<a) (hg : StrictZeroSum (projectedFaceGram a b c p q d)) :
    ∀ u v : ℝ, u≠0 ∨ v≠0 → 0 < faceSchur a b c p q d u v := by
  intro u v hn
  let w := (u*(p 0+p 1+p 2-1)+v*(q 0+q 1+q 2-1))/2
  have hz : (∑ i, exposedVec p q u v w i)=0 := by
    simp [exposedVec,Fin.sum_univ_succ,w]
    ring
  have hvec : exposedVec p q u v w ≠ 0 := by
    intro he
    have hu := congrFun he (3 : Fin 5)
    have hv := congrFun he (4 : Fin 5)
    simp [exposedVec] at hu hv
    exact hn.elim (fun h => h hu) (fun h => h hv)
  have h := hg _ hz hvec
  rw [exact_schur_completion] at h
  have hw : (2-2*a)*w^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

theorem strict_schur_entries (a b c : ℝ) (p q : Fin 3 → ℝ) (d : ℝ)
    (ha : 1<a) (hg : StrictZeroSum (projectedFaceGram a b c p q d)) :
    0 < 1-projectionDot a b c p p ∧ 0 < 1-projectionDot a b c q q ∧
      (d-projectionDot a b c p q)^2 <
        (1-projectionDot a b c p p)*(1-projectionDot a b c q q) := by
  have hs := face_schur_strict a b c p q d ha hg
  let A := 1-projectionDot a b c p p
  let B := 1-projectionDot a b c q q
  let D := d-projectionDot a b c p q
  have hA : 0<A := by simpa [faceSchur,A] using hs 1 0 (Or.inl (by norm_num))
  have hB : 0<B := by simpa [faceSchur,B] using hs 0 1 (Or.inr (by norm_num))
  have hD := hs (-D/A) 1 (Or.inr (by norm_num))
  change 0<A*(-D/A)^2+2*D*(-D/A)*1+B*1^2 at hD
  have he : A*(-D/A)^2+2*D*(-D/A)*1+B*1^2=(A*B-D^2)/A := by
    field_simp [hA.ne']
    ring
  rw [he] at hD
  have hp := (lt_div_iff₀ hA).mp hD
  exact ⟨hA,hB,by dsimp [A,B,D] at *; linarith⟩

/-- With actual Lorentz fourth-normal coordinates, lowering the virtual
cross inner product from the hypothetical lower-distance Gram forces
opposite sides. The coordinate identities are explicit metric inputs. -/
theorem strict_opposite_side (a b c : ℝ) (p q : Fin 3 → ℝ)
    (d dActual t₁ t₂ : ℝ) (ha : 1<a)
    (hg : StrictZeroSum (projectedFaceGram a b c p q d))
    (h₁ : t₁^2=1-projectionDot a b c p p)
    (h₂ : t₂^2=1-projectionDot a b c q q)
    (hcross : dActual=projectionDot a b c p q+t₁*t₂)
    (hlower : dActual≤d) : t₁*t₂<0 := by
  obtain ⟨hA,hB,hD⟩ := strict_schur_entries a b c p q d ha hg
  rw [← h₁,← h₂] at hD
  have he : (t₁*t₂)^2=t₁^2*t₂^2 := by ring
  rw [← he] at hD
  have hmul : t₁*t₂≤d-projectionDot a b c p q := by linarith
  by_contra! hnon
  have hh := sq_le_sq.mpr (by
    rw [abs_of_nonneg hnon,abs_of_nonneg (hnon.trans hmul)]
    exact hmul : |t₁*t₂| ≤ |d-projectionDot a b c p q|)
  linarith


/-- Shared three-plane Gram is genuinely nonsingular at positive
orthogeodesic lengths (cosh values strictly greater than one). -/
theorem shared_gram_det_negative (a b c : ℝ) (ha : 1<a) (hb : 1<b) (hc : 1<c) :
    (sharedGram a b c).det < 0 := by
  rw [Matrix.det_fin_three]
  simp [sharedGram]
  have hA : 1<a^2 := by nlinarith
  have hB : 0<b^2 := sq_pos_of_pos (by linarith)
  have hC : 0<c^2 := sq_pos_of_pos (by linarith)
  have hABC : 0<a*b*c := by positivity
  nlinarith

/-- Complete negative-type lower-kernel face sign, with repeated types
permitted and the exact projected Gram matching used by the written
actual orthogeodesic theorem. -/
theorem typed_kernel_opposite {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Matrix κ κ ℝ) (hK : CND K) (hd : ∀ j, -1 < K j j)
    (label : Fin 5 → κ) (a b c : ℝ) (p q : Fin 3 → ℝ)
    (d dActual t₁ t₂ : ℝ) (ha : 1<a)
    (hmatch : projectedFaceGram a b c p q d = liftedGram K label)
    (h₁ : t₁^2=1-projectionDot a b c p p)
    (h₂ : t₂^2=1-projectionDot a b c q q)
    (hcross : dActual=projectionDot a b c p q+t₁*t₂)
    (hlower : dActual≤d) : t₁*t₂<0 := by
  apply strict_opposite_side a b c p q d dActual t₁ t₂ ha _ h₁ h₂ hcross hlower
  rw [hmatch]
  exact cnd_lift_strict K hK hd label

/-- Endpoint-specific nearest lower bounds, without a uniform pinching
hypothesis. The marked edge equalities are the exact Gram match. -/
theorem nearest_max_kernel_opposite {κ : Type*} [Fintype κ] [DecidableEq κ]
    (r : κ → ℝ) (hr : ∀ j, 1<r j)
    (label : Fin 5 → κ) (a b c : ℝ) (p q : Fin 3 → ℝ)
    (d dActual t₁ t₂ : ℝ) (ha : 1<a)
    (hmatch : projectedFaceGram a b c p q d =
      liftedGram (Matrix.of fun i j => max (r i) (r j)) label)
    (h₁ : t₁^2=1-projectionDot a b c p p)
    (h₂ : t₂^2=1-projectionDot a b c q q)
    (hcross : dActual=projectionDot a b c p q+t₁*t₂)
    (hlower : dActual≤d) : t₁*t₂<0 := by
  apply typed_kernel_opposite (Matrix.of fun i j => max (r i) (r j))
    (max_kernel_cnd r (fun j => by linarith [hr j])) _ label a b c p q d dActual
    t₁ t₂ ha hmatch h₁ h₂ hcross hlower
  intro j
  simp
  linarith [hr j]

end D5.S3.Geometry.Hyperideal.MetricKernel.NegativeTypeKernel
