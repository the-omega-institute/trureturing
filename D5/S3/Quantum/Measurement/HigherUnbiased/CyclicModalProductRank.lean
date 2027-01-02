/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/CyclicModalProductRank
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/CyclicModalProductRank
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual grouped pointwise multiplication tensor Gram isometric injection and cyclic dimension closure. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.ModalPairAggregate

set_option autoImplicit false
open scoped BigOperators
open Matrix
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.CyclicModalProductRank
open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore
open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalCore

variable {n m : ℕ}

/-- Inner product of actual expanded centered mixed products. -/
theorem tensor_pair_inner (T : ContrastBasis n m) {i j p q : Fin m} (hpq : p≠q) :
    ∑ k,tensor T i j k*tensor T p q k =
      ∑ a,(T.val a i*T.val a j)*(T.val a p*T.val a q) := by
  calc
    _ = ∑ k,tensor T p q k*(∑ a,T.val a i*T.val a j*T.val a k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [←tensor,mul_comm]
    _ = ∑ a,(T.val a i*T.val a j)*(∑ k,tensor T p q k*T.val a k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have h := tensor_reconstruct T p q a
      simp [hpq] at h
      rw [←h]

/-- Product inner Gram for two disjoint closed contrast groups. -/
theorem closed_cross_product_inner (T : ContrastBasis n m) (C D : Finset (Fin m))
    (hdisj : Disjoint C D) (hC : ProductClosed T C) (hD : ProductClosed T D)
    {i p j q : Fin m} (hi : i∈C) (hp : p∈C) (hj : j∈D) (hq : q∈D) :
    ∑ a,(T.val a i*T.val a p)*(T.val a j*T.val a q) =
      ((if i=p then 1 else 0:ℝ)*(if j=q then 1 else 0))/(n:ℝ) := by
  classical
  calc
    _ = ∑ a,((if i=p then 1 else 0)/(n:ℝ)+∑ k∈C,tensor T i p k*T.val a k)*
        (T.val a j*T.val a q) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [closed_reconstruct T C hC hi hp a]
    _ = ((if i=p then 1 else 0)/(n:ℝ))*(∑ a,T.val a j*T.val a q)+
        ∑ k∈C,tensor T i p k*(∑ a,T.val a k*(T.val a j*T.val a q)) := by
      simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,←Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by
      rw [T.columnGram]
      have hz : ∑ k∈C,tensor T i p k*(∑ a,T.val a k*(T.val a j*T.val a q))=0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hkD : k∉D := fun hmem=>(Finset.disjoint_left.mp hdisj) hk hmem
        have hh : (∑ a,T.val a k*(T.val a j*T.val a q))=tensor T j q k := by
          unfold tensor
          apply Finset.sum_congr rfl
          intro a ha
          ring
        rw [hh,hD j q k hj hq hkD,mul_zero]
      rw [hz,add_zero]
      ring

/-- The literal tensor coefficient matrix of cross-products supported in a third group. -/
def closedProductMatrix (T : ContrastBasis n m) (C D E : Finset (Fin m)) :
    Matrix ({i : Fin m // i∈C}×{j : Fin m // j∈D}) {k : Fin m // k∈E} ℝ :=
  fun ij k=>tensor T ij.1.val ij.2.val k.val

set_option maxHeartbeats 800000 in
/-- Cross-product coefficient matrix is a scaled isometric injection, not just pointwise nonzero. -/
theorem closedProductMatrix_gram (T : ContrastBasis n m) (C D E : Finset (Fin m))
    (hdisj : Disjoint C D) (hC : ProductClosed T C) (hD : ProductClosed T D)
    (hsupp : ∀ i j k,i∈C → j∈D → k∉E → tensor T i j k=0) :
    closedProductMatrix T C D E*(closedProductMatrix T C D E)ᵀ=
      (1/(n:ℝ)) • (1 : Matrix ({i : Fin m // i∈C}×{j : Fin m // j∈D})
        ({i : Fin m // i∈C}×{j : Fin m // j∈D}) ℝ) := by
  classical
  ext x y
  rcases x with ⟨i,j⟩; rcases y with ⟨p,q⟩
  have hij : i.val≠j.val := fun e=>(Finset.disjoint_left.mp hdisj) i.property (by simp [e])
  have hpq : p.val≠q.val := by
    intro e
    exact (Finset.disjoint_left.mp hdisj) p.property (by simp [e])
  have hinner := tensor_pair_inner T (i:=i.val) (j:=j.val) hpq
  have hclosed := closed_cross_product_inner T C D hdisj hC hD i.property p.property j.property q.property
  have hh : (∑ a,(T.val a i.val*T.val a j.val)*(T.val a p.val*T.val a q.val)) =
       ∑ a,(T.val a i.val*T.val a p.val)*(T.val a j.val*T.val a q.val) := by
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [hh,hclosed] at hinner
  have hrestrict : (∑ k∈E,tensor T i.val j.val k*tensor T p.val q.val k)=
    ∑ k,tensor T i.val j.val k*tensor T p.val q.val k := by
    apply Finset.sum_subset (Finset.subset_univ E)
    intro k hk hnE
    rw [hsupp i.val j.val k i.property j.property hnE,zero_mul]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,closedProductMatrix,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  have hsum : (∑ k : {k : Fin m // k∈E},tensor T i.val j.val k.val*tensor T p.val q.val k.val)=
      ∑ k∈E,tensor T i.val j.val k*tensor T p.val q.val k := by
    rw [← Finset.sum_attach E]
    rfl
  rw [hsum,hrestrict,hinner]
  by_cases hip : i.val=p.val <;> by_cases hjq : j.val=q.val <;>
    simp [hip,hjq,Prod.mk.injEq,Subtype.ext_iff]

theorem closed_product_dim_bound (T : ContrastBasis n m) (hn : n≠0) (C D E : Finset (Fin m))
    (hdisj : Disjoint C D) (hC : ProductClosed T C) (hD : ProductClosed T D)
    (hsupp : ∀ i j k,i∈C → j∈D → k∉E → tensor T i j k=0) :
    C.card*D.card≤E.card := by
  classical
  let M := closedProductMatrix T C D E
  have hgram := closedProductMatrix_gram T C D E hdisj hC hD hsupp
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn
  have hscale : (1/(n:ℝ))≠0 := div_ne_zero one_ne_zero hnR
  have hRank : (M*Mᵀ).rank=Fintype.card ({i : Fin m // i∈C}×{j : Fin m // j∈D}) := by
    rw [hgram,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hscale),Matrix.rank_one]
  have h := (Matrix.rank_mul_le_left M Mᵀ).trans (Matrix.rank_le_card_width M)
  rw [hRank] at h
  simpa [Fintype.card_prod] using h

/-- Three positive group dimensions linked by all three product injections must be binary. -/
theorem cyclic_dimensions_one (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hab : a*b≤c) (hac : a*c≤b) (hbc : b*c≤a) : a=1 ∧ b=1 ∧ c=1 := by
  have haa : a*a*b≤b := by
    calc
      _ = a*(a*b) := by ring
      _ ≤ a*c := Nat.mul_le_mul_left _ hab
      _ ≤ b := hac
  have hbb : b*b*a≤a := by
    calc
      _ = b*(a*b) := by ring
      _ ≤ b*c := Nat.mul_le_mul_left _ hab
      _ ≤ a := hbc
  have hcc : c*c*a≤a := by
    calc
      _ = c*(a*c) := by ring
      _ ≤ c*b := Nat.mul_le_mul_left _ hac
      _ ≤ a := by simpa [mul_comm] using hbc
  have ha1 : a*a≤1 := Nat.le_of_mul_le_mul_right (by simpa using haa) hb
  have hb1 : b*b≤1 := Nat.le_of_mul_le_mul_right (by simpa using hbb) ha
  have hc1 : c*c≤1 := Nat.le_of_mul_le_mul_right (by simpa using hcc) ha
  have ha2 : a≤1 := calc
    a=a*1 := by simp
    _≤a*a := Nat.mul_le_mul_left _ ha
    _≤1 := ha1
  have hb2 : b≤1 := calc
    b=b*1 := by simp
    _≤b*b := Nat.mul_le_mul_left _ hb
    _≤1 := hb1
  have hc2 : c≤1 := calc
    c=c*1 := by simp
    _≤c*c := Nat.mul_le_mul_left _ hc
    _≤1 := hc1
  omega

end D5.S3.Quantum.Measurement.HigherUnbiased.CyclicModalProductRank
