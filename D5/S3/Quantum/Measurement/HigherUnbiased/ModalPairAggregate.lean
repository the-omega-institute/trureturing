/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/ModalPairAggregate
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/ModalPairAggregate
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual contrast-product Parseval, weighted strict summation, and zero-coordinate midpoint aggregate equality. -/
import D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalCore

set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace D5.S3.Quantum.Measurement.HigherUnbiased.ModalPairAggregate
open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalTensorCore
open D5.S3.Quantum.Measurement.HigherUnbiased.RankTwoModalCore

variable {n m : ℕ}

/-- Actual mixed product coefficients satisfy Parseval using the protected contrast reconstruction. -/
theorem tensor_pair_parseval (T : ContrastBasis n m) {i j : Fin m} (hij : i≠j) :
    ∑ k, tensor T i j k ^ 2 = ∑ a, (T.val a i)^2*(T.val a j)^2 := by
  classical
  calc
    _ = ∑ k, tensor T i j k*(∑ a,T.val a i*T.val a j*T.val a k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← tensor,pow_two]
    _ = ∑ a, (T.val a i*T.val a j)*(∑ k,tensor T i j k*T.val a k) := by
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
      have h := tensor_reconstruct T i j a
      simp [hij] at h
      rw [←h]
      ring

/-- Disjoint repeated supports give the exact full coefficient norm 1/n. -/
theorem pair_tensor_norm (T : ContrastBasis n m) {i j : Fin m} (hij : i≠j)
    (C D : Finset (Fin m)) (hdisj : Disjoint C D)
    (hi : ∀ k,k∉C → tensor T i i k=0)
    (hj : ∀ k,k∉D → tensor T j j k=0) :
    ∑ k,tensor T i j k^2=1/(n:ℝ) := by
  rw [tensor_pair_parseval T hij]
  exact disjoint_square_product T i j C D hdisj hi hj

theorem grouped_pair_tensor_norm {g : ℕ} (T : ContrastBasis n m) (group : Fin m → Fin g)
    {i j : Fin m} (hij : group i≠group j)
    (hsep : ∀ p k, group p≠group k → tensor T p p k=0) :
    ∑ k,tensor T i j k^2=1/(n:ℝ) := by
  apply pair_tensor_norm T (fun e=>hij (congrArg group e)) (modeGroup group (group i)) (modeGroup group (group j))
  · exact modeGroup_disjoint group hij
  · intro k hk
    apply hsep
    intro e
    apply hk
    simp [modeGroup,e]
  · intro k hk
    apply hsep
    intro e
    apply hk
    simp [modeGroup,e]

/-- The isolated product algebra makes mixed coefficients vanish within either group. -/
theorem mixed_tensor_outside_groups (T : ContrastBasis n m) {i j k : Fin m}
    (C : Finset (Fin m)) (hclosed : ProductClosed T C)
    (hi : i∈C) (hj : j∉C) (hk : k∈C) :
    tensor T i j k=0 := by
  rw [tensor_swap23]
  exact hclosed i k j hi hk hj

/-- Three equal positive full product norms contradict a pointwise strict weighted pair inequality. -/
theorem strict_weighted_sum_no_go {ι : Type*} [Fintype ι]
    (u v z : ι → ℝ) (B1 B2 B3 C : ℝ) (hC : 0<C)
    (hu : ∑ i,u i^2=C) (hv : ∑ i,v i^2=C) (hz : ∑ i,z i^2=C)
    (h : ∀ i, (u i≠0 ∨ v i≠0 ∨ z i≠0) →
      3*(B1*z i^2+B2*v i^2+B3*u i^2)<(B1+B2+B3)*(u i^2+v i^2+z i^2)) :
    False := by
  classical
  have hex : ∃ i,u i≠0 := by
    by_contra! hz0
    simp [hz0] at hu
    linarith
  obtain ⟨i0,hi0⟩ := hex
  have hle (i : ι) : 3*(B1*z i^2+B2*v i^2+B3*u i^2)≤(B1+B2+B3)*(u i^2+v i^2+z i^2) := by
    by_cases hh : u i≠0 ∨ v i≠0 ∨ z i≠0
    · exact (h i hh).le
    · push Not at hh
      simp [hh.1,hh.2.1,hh.2.2]
  have hs : ∑ i,3*(B1*z i^2+B2*v i^2+B3*u i^2) <
      ∑ i,(B1+B2+B3)*(u i^2+v i^2+z i^2) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact hle i
    · exact ⟨i0,Finset.mem_univ _,h _ (Or.inl hi0)⟩
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hu,hv,hz] at hs
  nlinarith

/-- Literal Lagrange identity and three-pair scalar Cauchy bound squared. -/
theorem product_dot_sq_bound (u v z l1 l2 l3 : ℝ) (hl : l1^2+l2^2+l3^2=1) :
    3*(l1*u*v+l2*u*z+l3*v*z)^2 ≤ (u^2+v^2+z^2)^2 := by
  have hL : (l1*u*v+l2*u*z+l3*v*z)^2+
      (l1*u*z-l2*u*v)^2+(l1*v*z-l3*u*v)^2+(l2*v*z-l3*u*z)^2 =
      u^2*v^2+u^2*z^2+v^2*z^2 := by
    linear_combination (u^2*v^2+u^2*z^2+v^2*z^2)*hl
  nlinarith [sq_nonneg (u^2-v^2),sq_nonneg (u^2-z^2),sq_nonneg (v^2-z^2),
    sq_nonneg (l1*u*z-l2*u*v),sq_nonneg (l1*v*z-l3*u*v),sq_nonneg (l2*v*z-l3*u*z)]

/-- Saturation of the scalar Cauchy bound forces equal coefficient moduli. -/
theorem product_dot_sq_equal (u v z l1 l2 l3 : ℝ) (hl : l1^2+l2^2+l3^2=1)
    (he : 3*(l1*u*v+l2*u*z+l3*v*z)^2=(u^2+v^2+z^2)^2) :
    u^2=v^2 ∧ v^2=z^2 := by
  have hL : (l1*u*v+l2*u*z+l3*v*z)^2+
      (l1*u*z-l2*u*v)^2+(l1*v*z-l3*u*v)^2+(l2*v*z-l3*u*z)^2 =
      u^2*v^2+u^2*z^2+v^2*z^2 := by
    linear_combination (u^2*v^2+u^2*z^2+v^2*z^2)*hl
  have h1 : (u^2-v^2)^2=0 := by
    apply le_antisymm _ (sq_nonneg _)
    nlinarith [sq_nonneg (u^2-z^2),sq_nonneg (v^2-z^2),sq_nonneg (l1*u*z-l2*u*v),
      sq_nonneg (l1*v*z-l3*u*v),sq_nonneg (l2*v*z-l3*u*z)]
  have h2 : (v^2-z^2)^2=0 := by
    apply le_antisymm _ (sq_nonneg _)
    nlinarith [sq_nonneg (u^2-v^2),sq_nonneg (u^2-z^2),sq_nonneg (l1*u*z-l2*u*v),
      sq_nonneg (l1*v*z-l3*u*v),sq_nonneg (l2*v*z-l3*u*z)]
  exact ⟨sub_eq_zero.mp ((mul_self_eq_zero.mp (by simpa [pow_two] using h1))),
    sub_eq_zero.mp ((mul_self_eq_zero.mp (by simpa [pow_two] using h2)))⟩

theorem product_dot_abs_bound (u v z l1 l2 l3 : ℝ) (hl : l1^2+l2^2+l3^2=1) :
    Real.sqrt 3*|l1*u*v+l2*u*z+l3*v*z|≤u^2+v^2+z^2 := by
  have hs := product_dot_sq_bound u v z l1 l2 l3 hl
  have hn : Real.sqrt 3 ^2=3 := Real.sq_sqrt (by norm_num)
  have habs : |l1*u*v+l2*u*z+l3*v*z|^2=(l1*u*v+l2*u*z+l3*v*z)^2 := sq_abs _
  have hb : (Real.sqrt 3*|l1*u*v+l2*u*z+l3*v*z|)^2≤(u^2+v^2+z^2)^2 := by
    rw [mul_pow,hn,habs]
    exact hs
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hb

/-- Fixed scalar-zero pair midpoint equations force saturation of every coefficient triple. -/
theorem zero_pair_aggregate_saturation {ι : Type*} [Fintype ι]
    (a b c C : ℝ) (hn : a^2+b^2+c^2=1) (ha : a≠0) (hb : b≠0) (hc : c≠0) (hC : 0<C)
    (u v z l1 l2 l3 : ι → ℝ)
    (hu : ∑ i,u i^2=C) (hv : ∑ i,v i^2=C) (hz : ∑ i,z i^2=C)
    (hl : ∀ i,l1 i^2+l2 i^2+l3 i^2=1)
    (h1 : ∀ i,u i*l2 i+v i*l3 i+2*b*c/a*z i=0)
    (h2 : ∀ i,u i*l1 i+z i*l3 i+2*a*c/b*v i=0)
    (h3 : ∀ i,v i*l1 i+z i*l2 i+2*a*b/c*u i=0) :
    ∀ i,u i^2=v i^2 ∧ v i^2=z i^2 := by
  let f : ι → ℝ := fun i=>l1 i*u i*v i+l2 i*u i*z i+l3 i*v i*z i
  have hsum0 (i : ι) : 2*b*c/a*(z i)^2+2*a*c/b*(v i)^2+2*a*b/c*(u i)^2+2*f i=0 := by
    dsimp [f]
    linear_combination z i*h1 i+v i*h2 i+u i*h3 i
  have hs := Finset.sum_eq_zero (s:=Finset.univ) (fun i _ => hsum0 i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hu,hv,hz] at hs
  have hs1 : (2*b*c/a+2*a*c/b+2*a*b/c)*C = -2*∑ i,f i := by linarith
  have hs2 : (b*c/a+a*c/b+a*b/c)*C = -(∑ i,f i) := by linear_combination hs1/2
  have hfrac : b*c/a+a*c/b+a*b/c = (a^2*b^2+a^2*c^2+b^2*c^2)/(a*b*c) := by
    field_simp [ha,hb,hc]
    ring
  rw [hfrac] at hs2
  have hsq : 3*(a*b*c)^2≤(a^2*b^2+a^2*c^2+b^2*c^2)^2 := by
    nlinarith [sq_nonneg (a^2*b^2-a^2*c^2),sq_nonneg (a^2*b^2-b^2*c^2),sq_nonneg (a^2*c^2-b^2*c^2),
      show (a*b*c)^2*(a^2+b^2+c^2)=(a*b*c)^2 by rw [hn,mul_one]]
  have hratio : Real.sqrt 3 ≤ |(a^2*b^2+a^2*c^2+b^2*c^2)/(a*b*c)| := by
    apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num),sq_abs,div_pow]
    exact (le_div_iff₀ (by positivity)).mpr hsq
  have habs : |(a^2*b^2+a^2*c^2+b^2*c^2)/(a*b*c)| * C=|∑ i,f i| := by
    have hh := congrArg abs hs2
    simpa [abs_mul,abs_of_pos hC] using hh
  have hlow : Real.sqrt 3*C≤|∑ i,f i| := by
    rw [←habs]
    exact mul_le_mul_of_nonneg_right hratio hC.le
  have hbound (i : ι) : Real.sqrt 3*|f i|≤u i^2+v i^2+z i^2 := by
    exact product_dot_abs_bound (u i) (v i) (z i) (l1 i) (l2 i) (l3 i) (hl i)
  have htop := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hbound i)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,hu,hv,hz] at htop
  have htriangle : |∑ i,f i|≤∑ i,|f i| := Finset.abs_sum_le_sum_abs _ _
  have hlow2 : 3*C≤Real.sqrt 3*∑ i,|f i| := by
    have h := mul_le_mul_of_nonneg_left (hlow.trans htriangle) (Real.sqrt_nonneg 3)
    have hh : Real.sqrt 3*Real.sqrt 3=3 := Real.mul_self_sqrt (by norm_num)
    rw [←mul_assoc,hh] at h
    exact h
  have hEq : ∑ i, (Real.sqrt 3*|f i|) = ∑ i,(u i^2+v i^2+z i^2) := by
    simp only [←Finset.mul_sum,Finset.sum_add_distrib,hu,hv,hz]
    linarith
  have hp (i : ι) : Real.sqrt 3*|f i|=u i^2+v i^2+z i^2 := by
    by_contra hh
    have hh' := lt_of_le_of_ne (hbound i) hh
    have ht : ∑ i,Real.sqrt 3*|f i|<∑ i,(u i^2+v i^2+z i^2) := by
      apply Finset.sum_lt_sum
      · intro j hj; exact hbound j
      · exact ⟨i,Finset.mem_univ _,hh'⟩
    exact (ne_of_lt ht) hEq
  intro i
  have hsquare := congrArg (fun x:ℝ=>x^2) (hp i)
  rw [mul_pow,Real.sq_sqrt (by norm_num),sq_abs] at hsquare
  exact product_dot_sq_equal (u i) (v i) (z i) (l1 i) (l2 i) (l3 i) (hl i) hsquare

/-- Exact aggregate obstruction for a fixed pair of actual isolated modal groups. -/
theorem literal_strict_group_pair_no_go {g : ℕ} (U V W : ContrastBasis n m)
    (group : Fin m → Fin g) (hn : n≠0) {p q : Fin m} (hpq : group p≠group q)
    (hU : ∀ p k, group p≠group k → tensor U p p k=0)
    (hV : ∀ p k, group p≠group k → tensor V p p k=0)
    (hW : ∀ p k, group p≠group k → tensor W p p k=0)
    (B1 B2 B3 : ℝ)
    (h : ∀ r, (tensor U p q r≠0 ∨ tensor V p q r≠0 ∨ tensor W p q r≠0) →
      3*(B1*tensor W p q r^2+B2*tensor V p q r^2+B3*tensor U p q r^2) <
      (B1+B2+B3)*(tensor U p q r^2+tensor V p q r^2+tensor W p q r^2)) : False := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact strict_weighted_sum_no_go (fun r=>tensor U p q r) (fun r=>tensor V p q r)
    (fun r=>tensor W p q r) B1 B2 B3 (1/(n:ℝ)) (by positivity)
    (grouped_pair_tensor_norm U group hpq hU) (grouped_pair_tensor_norm V group hpq hV)
    (grouped_pair_tensor_norm W group hpq hW) h

/-- Scalar-zero literal pair forces a nonzero equal-modulus tensor at some third group. -/
theorem literal_zero_pair_equal_modulus {g : ℕ} (U V W : ContrastBasis n m)
    (group : Fin m → Fin g) (hn : n≠0) {p q : Fin m} (hpq : group p≠group q)
    (hU : ∀ p k, group p≠group k → tensor U p p k=0)
    (hV : ∀ p k, group p≠group k → tensor V p p k=0)
    (hW : ∀ p k, group p≠group k → tensor W p p k=0)
    (hprod : ∀ r, group r=group p ∨ group r=group q →
      tensor U p q r=0 ∧ tensor V p q r=0 ∧ tensor W p q r=0)
    (a b c : ℝ) (hunit : a^2+b^2+c^2=1) (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (l1 l2 l3 : Fin m → ℝ) (hl : ∀ r,l1 r^2+l2 r^2+l3 r^2=1)
    (h1 : ∀ r,tensor U p q r*l2 r+tensor V p q r*l3 r-2*b*c/a*tensor W p q r=0)
    (h2 : ∀ r,tensor U p q r*l1 r-tensor W p q r*l3 r+2*a*c/b*tensor V p q r=0)
    (h3 : ∀ r,tensor V p q r*l1 r-tensor W p q r*l2 r+2*a*b/c*tensor U p q r=0) :
    ∃ r, group r≠group p ∧ group r≠group q ∧ tensor U p q r≠0 ∧
      tensor U p q r^2=tensor V p q r^2 ∧ tensor V p q r^2=tensor W p q r^2 := by
  classical
  have hnR : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hu := grouped_pair_tensor_norm U group hpq hU
  have hv := grouped_pair_tensor_norm V group hpq hV
  have hw : ∑ r,(-tensor W p q r)^2=1/(n:ℝ) := by simpa using grouped_pair_tensor_norm W group hpq hW
  have heq := zero_pair_aggregate_saturation a b c (1/(n:ℝ)) hunit ha hb hc (by positivity)
    (fun r=>tensor U p q r) (fun r=>tensor V p q r) (fun r=>-tensor W p q r)
    l1 l2 l3 hu hv hw hl
    (by intro r; linarith [h1 r])
    (by intro r; linarith [h2 r]) (by intro r; linarith [h3 r])
  have hex : ∃ r,tensor U p q r≠0 := by
    by_contra! h0
    simp [h0] at hu
    exact (ne_of_gt hnR) hu.symm
  obtain ⟨r,hr⟩ := hex
  refine ⟨r,?_,?_,hr,(heq r).1,?_⟩
  · intro h
    exact hr (hprod r (Or.inl h)).1
  · intro h
    exact hr (hprod r (Or.inr h)).1
  · simpa using (heq r).2

end D5.S3.Quantum.Measurement.HigherUnbiased.ModalPairAggregate
