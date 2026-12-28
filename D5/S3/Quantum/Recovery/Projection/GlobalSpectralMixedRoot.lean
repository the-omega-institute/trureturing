/- GID: D5/S3/Quantum/Recovery/Projection/GlobalSpectralMixedRoot
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/GlobalSpectralMixedRoot
   mirror-E: none(waiver:exact-global-incidence-root)
   anchors: []
   utility: none
   digest: Global rank-weighted physical incidence spectral bound and discounted PPT trace separation. -/
import D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
import Mathlib.Tactic
open scoped BigOperators
open IncidenceRecoveryCone
open D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
namespace D5.S3.Quantum.Recovery.Projection.GlobalSpectralMixedRoot
noncomputable section
set_option autoImplicit false
variable {I : Type*} [Fintype I]
def localMass (C B : I → I → ℝ) (j : I) : ℝ := ∑ i,C i j*B i j
theorem row_weighted_bound (t : ℝ) (B : I → I → ℝ) (q z : I → ℝ)
    (hq : prob q)
    (H : ∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q) :
    (∑ j,Real.sqrt (q j)*z j)^2≤∑ j,(t+∑ i,q i*B i j)*(z j)^2 := by
  have hh := (quartic_all_iff_probability _ _).2 H z (fun i=>Real.sqrt (q i))
  unfold rowQuartic at hh
  simp only [Real.sq_sqrt (hq.1 _),hq.2,mul_one] at hh
  have hqsum : (∑ i,(Real.sqrt (q i))^2)=1 := by simp_rw [Real.sq_sqrt (hq.1 _),hq.2]
  have hflip : (∑ i,∑ j,B i j*(z j)^2*q i)=
      ∑ j,(∑ i,q i*B i j)*(z j)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdot : (∑ i,z i*Real.sqrt (q i))=∑ i,Real.sqrt (q i)*z i := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hflip,hdot] at hh
  have heq : (∑ j,(t+∑ i,q i*B i j)*(z j)^2)=
      t*(∑ j,(z j)^2)+∑ j,(∑ i,q i*B i j)*(z j)^2 := by
    simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum]
  linarith
theorem row_capped_quadratic (t : ℝ) (B C : I → I → ℝ) (q α z : I → ℝ)
    (hq : prob q) (hB : ∀ i j,0≤B i j)
    (hdom : ∀ i j,q i≤α j*C i j)
    (H : ∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q) :
    (∑ j,Real.sqrt (q j)*z j)^2≤∑ j,(t+α j*localMass C B j)*(z j)^2 := by
  apply (row_weighted_bound t B q z hq H).trans
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  unfold localMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := mul_le_mul_of_nonneg_right (hdom i j) (hB i j)
  simpa [mul_assoc] using hh
theorem row_spectral_bound (t : ℝ) (B C : I → I → ℝ) (q α x : I → ℝ)
    (hq : prob q) (hB : ∀ i j,0≤B i j) (ha : ∀ j,0<α j)
    (hdom : ∀ i j,q i≤α j*C i j)
    (H : ∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q) :
    (∑ j,Real.sqrt (q j/α j)*x j)^2≤
      ∑ j,(t/α j+localMass C B j)*(x j)^2 := by
  have hh := row_capped_quadratic t B C q α (fun j=>x j/Real.sqrt (α j)) hq hB hdom H
  have h1 (j : I) : Real.sqrt (q j)*(x j/Real.sqrt (α j))=
      Real.sqrt (q j/α j)*x j := by rw [Real.sqrt_div (hq.1 j)]; ring
  have h2 (j : I) : (t+α j*localMass C B j)*(x j/Real.sqrt (α j))^2=
      (t/α j+localMass C B j)*(x j)^2 := by
    rw [div_pow,Real.sq_sqrt (ha j).le]
    field_simp [(ha j).ne']
  simp_rw [h1,h2] at hh
  exact hh
section Global
variable {R S : Type*} [Fintype R] [Fintype S] [DecidableEq S]
variable {J : R → Type*} [∀ a,Fintype (J a)]
def mappedMass (src : (a : R) → J a → S) (m : (a : R) → J a → ℝ) (j : S) : ℝ :=
  ∑ a,∑ i,if src a i=j then m a i else 0
theorem mapped_mass_identity (src : (a : R) → J a → S) (m : (a : R) → J a → ℝ)
    (x : S → ℝ) :
    (∑ a,∑ i,m a i*(x (src a i))^2)=∑ j,mappedMass src m j*(x j)^2 := by
  unfold mappedMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]
theorem global_spectral_lower (t : ℝ) (src : (a : R) → J a → S)
    (B C : (a : R) → J a → J a → ℝ) (q α : (a : R) → J a → ℝ)
    (γ x : S → ℝ)
    (hq : ∀ a,prob (q a)) (hB : ∀ a i j,0≤B a i j) (ha : ∀ a j,0<α a j)
    (hdom : ∀ a i j,q a i≤α a j*C a i j)
    (hcap : ∀ j,mappedMass src (fun a=>localMass (C a) (B a)) j≤γ j)
    (H : ∀ a p q' ,prob p → prob q' → rowProbability t (B a) p q') :
    (∑ a,(∑ j,Real.sqrt (q a j/α a j)*x (src a j))^2)≤
      t*(∑ a,∑ j,(x (src a j))^2/α a j)+∑ j,γ j*(x j)^2 := by
  have hh (a : R) := row_spectral_bound t (B a) (C a) (q a) (α a) (fun j=>x (src a j))
    (hq a) (hB a) (ha a) (hdom a) (H a)
  have hsum := Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>hh a)
  have he (a : R) (j : J a) : (t/α a j+localMass (C a) (B a) j)*(x (src a j))^2=
      t*((x (src a j))^2/α a j)+localMass (C a) (B a) j*(x (src a j))^2 := by ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  rw [mapped_mass_identity src (fun a=>localMass (C a) (B a)) x] at hsum
  have hc : (∑ j,mappedMass src (fun a=>localMass (C a) (B a)) j*(x j)^2)≤
      ∑ j,γ j*(x j)^2 := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_right (hcap j) (sq_nonneg _)
  linarith
theorem global_root_lower (t t0 : ℝ) (src : (a : R) → J a → S)
    (B C : (a : R) → J a → J a → ℝ) (q α : (a : R) → J a → ℝ)
    (γ x : S → ℝ)
    (hq : ∀ a,prob (q a)) (hB : ∀ a i j,0≤B a i j) (ha : ∀ a j,0<α a j)
    (hdom : ∀ a i j,q a i≤α a j*C a i j)
    (hcap : ∀ j,mappedMass src (fun a=>localMass (C a) (B a)) j≤γ j)
    (H : ∀ a p q' ,prob p → prob q' → rowProbability t (B a) p q')
    (htrace : 0<∑ a,∑ j,(x (src a j))^2/α a j)
    (hroot : (∑ a,(∑ j,Real.sqrt (q a j/α a j)*x (src a j))^2)=
      t0*(∑ a,∑ j,(x (src a j))^2/α a j)+∑ j,γ j*(x j)^2) :
    t0≤t := by
  have hh := global_spectral_lower t src B C q α γ x hq hB ha hdom hcap H
  rw [hroot] at hh
  by_contra! hn
  have he := mul_lt_mul_of_pos_right hn htrace
  linarith
end Global
section Tilt
variable [DecidableEq I]
def tilt (N : I → I → ℝ) (i j : I) (lam : ℝ) (a b : I) : ℝ :=
  if a=i ∧ b=j then lam*N a b else if a=j ∧ b=i then N a b/lam else N a b
omit [Fintype I] in theorem tilt_pair_product (N : I → I → ℝ) (i j : I) (lam : ℝ) (hij : i≠j) (hl : 0<lam)
    (a b : I) : tilt N i j lam a b*tilt N i j lam b a=N a b*N b a := by
  by_cases h1 : a=i ∧ b=j
  · obtain ⟨rfl,rfl⟩ := h1
    simp [tilt,hij,Ne.symm hij]
    field_simp [hl.ne']
  · by_cases h2 : a=j ∧ b=i
    · obtain ⟨rfl,rfl⟩ := h2
      simp [tilt,hij,Ne.symm hij]
      field_simp [hl.ne']
    · have h3 : ¬(b=i ∧ a=j) := fun h=>h2 ⟨h.2,h.1⟩
      have h4 : ¬(b=j ∧ a=i) := fun h=>h1 ⟨h.2,h.1⟩
      simp [tilt,h1,h2,h3,h4]
theorem tilt_ppt (L N : I → I → ℝ) (i j : I) (lam : ℝ) (hij : i≠j) (hl : 0<lam)
    (H : pptMoment L N) : pptMoment L (tilt N i j lam) := by
  refine ⟨H.1,?_,?_,?_⟩
  · intro a b
    unfold tilt
    split <;> positivity [H.2.1 a b]
  · intro a
    have h1 : ¬(a=i ∧ a=j) := fun h=>hij (h.1.symm.trans h.2)
    have h2 : ¬(a=j ∧ a=i) := fun h=>h1 ⟨h.2,h.1⟩
    simp [tilt,h1,h2,H.2.2.1]
  · intro a b
    rw [tilt_pair_product N i j lam hij hl]
    exact H.2.2.2 a b
omit [Fintype I] in theorem tilt_price_dom (N C : I → I → ℝ) (price : I → ℝ) (i j : I) (lam : ℝ)
    (hl : 1≤lam) (hn : ∀ a b,0≤N a b)
    (hdom : ∀ a b,N a b≤price b*C a b)
    (hslack : lam*N i j≤price j*C i j) :
    ∀ a b,tilt N i j lam a b≤price b*C a b := by
  intro a b
  unfold tilt
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    exact hslack
  · split
    · exact (div_le_self (hn a b) hl).trans (hdom a b)
    · exact hdom a b
theorem tilt_trace (N : I → I → ℝ) (i j : I) (lam : ℝ) (hij : i≠j) (hl : 0<lam) :
    (∑ a,∑ b,tilt N i j lam a b)=
      (∑ a,∑ b,N a b)-(lam-1)*(N j i/lam-N i j) := by
  have he (a b : I) : tilt N i j lam a b=N a b+
      (if a=i ∧ b=j then (lam-1)*N i j else 0)+
      (if a=j ∧ b=i then (1/lam-1)*N j i else 0) := by
    unfold tilt
    by_cases h1 : a=i ∧ b=j
    · obtain ⟨rfl,rfl⟩ := h1
      simp [hij,Ne.symm hij]
      ring
    · by_cases h2 : a=j ∧ b=i
      · obtain ⟨rfl,rfl⟩ := h2
        simp [hij,Ne.symm hij]
        ring
      · simp [h1,h2]
  simp_rw [he,Finset.sum_add_distrib]
  have hsingle (a b : I) (x : ℝ) : (∑ i,∑ j,if i=a ∧ j=b then x else 0)=x := by
    simp_rw [ite_and]
    simp
  rw [hsingle i j,hsingle j i]
  field_simp [hl.ne']
  ring
omit [DecidableEq I] in theorem row_ppt_price_bound (t : ℝ) (B C L N : I → I → ℝ) (γ price : I → ℝ)
    (hB : ∀ i j,0≤B i j) (hprice : ∀ j,0≤price j)
    (hcap : ∀ j,localMass C B j≤γ j) (hdom : ∀ i j,N i j≤price j*C i j)
    (hp : pptMoment L N) (H : pptRowGate t B) :
    (∑ i,∑ j,L i j)≤t*(∑ i,∑ j,N i j)+∑ j,price j*γ j := by
  have hh := H L N hp
  unfold momentEnergy at hh
  simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum] at hh
  have hcost : (∑ i,∑ j,B i j*N i j)≤∑ j,price j*γ j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    have hbound : (∑ i,B i j*N i j)≤price j*localMass C B j := by
      unfold localMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have he := mul_le_mul_of_nonneg_left (hdom i j) (hB i j)
      linarith only [he,show B i j*(price j*C i j)=price j*(C i j*B i j) by ring]
    exact hbound.trans (mul_le_mul_of_nonneg_left (hcap j) (hprice j))
  linarith
end Tilt
section Literal
open D5.S3.Quantum.Recovery.Projection.DirectedThreeRoot
open D5.S3.Quantum.Recovery.Projection.LiteralDirectedRoot (Bnd badd bsub bmul bdiv)
def lo : ℝ := 95686593881368/100000000000000
def hi : ℝ := 95686593881369/100000000000000
def den (t : ℝ) : Fin 3 → ℝ := ![23*t,22*t+1,24*t-1]
def c : Fin 3 → ℝ := ![1,4,6]
def branch : Fin 3 → ℝ := ![1,2,3]
def cost (i j : Fin 3) : ℝ := if i=j then c i else 2*branch i
def cap (t : ℝ) : Fin 3 → ℝ := ![t/2,1/2,(2*t-1)/2]
def h (t : ℝ) (i : Fin 3) : ℝ := den t i/22
def r (t : ℝ) (i : Fin 3) : ℝ := (![2,8,12] : Fin 3 → ℝ) i/den t i
def q (i : Fin 3) : ℝ := c i/11
def s : ℝ := 3/20000
def ell (t : ℝ) (i j : Fin 3) : ℝ := t*r t i*r t j*den t i/den t j
def A (t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![r t 0-ell t 0 1-ell t 0 2,ell t 0 1,ell t 0 2],
    ![ell t 0 1+s,r t 1-ell t 1 2-(ell t 0 1+s),ell t 1 2],
    ![ell t 0 2-s,ell t 1 2+s,r t 2-(ell t 0 2-s)-(ell t 1 2+s)]]
def K (t : ℝ) (i j : Fin 3) : ℝ := A t i j/r t i
def B (t : ℝ) : Fin 3 → Fin 3 → ℝ := DirectedThreeRoot.physicalB t (h t) (r t) (K t)
def N0 (t : ℝ) (i j : Fin 3) : ℝ := r t i*r t j*h t i/h t j
def price (t : ℝ) (j : Fin 3) : ℝ := r t j/(11*h t j)
def Z (t : ℝ) : ℝ := ∑ j,r t j/h t j
def Delta (t : ℝ) : ℝ := (1/1000)*(N0 t 1 0/(1001/1000)-N0 t 0 1)
def totalTrace (t : ℝ) : ℝ := 2*Z t+price t 0+2*price t 2
theorem root_exists : ∃ t : ℝ,lo≤t ∧ t≤hi ∧ (∑ i,r t i)=1 := by
  let f : ℝ → ℝ := fun t=>2/(23*t)+8/(22*t+1)+12/(24*t-1)
  have hc : ContinuousOn f (Set.Icc lo hi) := by
    unfold f
    apply ContinuousOn.add
    · apply ContinuousOn.add
      · apply continuousOn_const.div (by fun_prop)
        intro x hx
        have hl := hx.1
        norm_num [lo] at hl
        linarith
      · apply continuousOn_const.div (by fun_prop)
        intro x hx
        have hl := hx.1
        norm_num [lo] at hl
        linarith
    · apply continuousOn_const.div (by fun_prop)
      intro x hx
      have hl := hx.1
      norm_num [lo] at hl
      linarith
  have hb : (1:ℝ)∈Set.Icc (f hi) (f lo) := by norm_num [Set.mem_Icc,f,lo,hi]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num [lo,hi]) hc hb
  refine ⟨t,ht.1,ht.2,?_⟩
  simpa [f,r,den,Fin.sum_univ_three] using he

set_option maxHeartbeats 800000 in
theorem literal_numerics (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    (∀ i,0<den t i) ∧ (∀ i,0<r t i) ∧ (∀ i j,0<A t i j) ∧
    ell t 1 0≤A t 1 0 ∧ ell t 2 0≤A t 2 0 ∧ ell t 2 1≤A t 2 1 ∧
    (0≤hess (r t) (K t) 0 0 ∧ 0≤hess (r t) (K t) 1 1 ∧
      0≤hess (r t) (K t) 0 0*hess (r t) (K t) 1 1-(hess (r t) (K t) 0 1)^2) ∧
    finitePairs (r t) (K t) ∧ 9/100000000<Delta t ∧ totalTrace t<3 := by
  have b_t : Bnd t (9568659388136800/10000000000000000:ℝ) (9568659388136900/10000000000000000:ℝ) := ⟨by unfold lo at htl; linarith,by unfold hi at htu; linarith⟩
  let c0 : ℝ := (23:ℝ)
  have b_c0 : Bnd c0 (230000000000000000/10000000000000000:ℝ) (230000000000000000/10000000000000000:ℝ) := by norm_num [c0,Bnd]
  let v1 : ℝ := c0*t
  have b_v1 : Bnd v1 (220079165927146400/10000000000000000:ℝ) (220079165927148700/10000000000000000:ℝ) := bmul b_c0 b_t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c2 : ℝ := (22:ℝ)
  have b_c2 : Bnd c2 (220000000000000000/10000000000000000:ℝ) (220000000000000000/10000000000000000:ℝ) := by norm_num [c2,Bnd]
  let v3 : ℝ := c2*t
  have b_v3 : Bnd v3 (210510506539009600/10000000000000000:ℝ) (210510506539011800/10000000000000000:ℝ) := bmul b_c2 b_t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c4 : ℝ := (1:ℝ)
  have b_c4 : Bnd c4 (10000000000000000/10000000000000000:ℝ) (10000000000000000/10000000000000000:ℝ) := by norm_num [c4,Bnd]
  let v5 : ℝ := v3+c4
  have b_v5 : Bnd v5 (220510506539009600/10000000000000000:ℝ) (220510506539011800/10000000000000000:ℝ) := badd b_v3 b_c4 (by norm_num) (by norm_num)
  let c6 : ℝ := (24:ℝ)
  have b_c6 : Bnd c6 (240000000000000000/10000000000000000:ℝ) (240000000000000000/10000000000000000:ℝ) := by norm_num [c6,Bnd]
  let v7 : ℝ := c6*t
  have b_v7 : Bnd v7 (229647825315283200/10000000000000000:ℝ) (229647825315285600/10000000000000000:ℝ) := bmul b_c6 b_t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v8 : ℝ := v7-c4
  have b_v8 : Bnd v8 (219647825315283200/10000000000000000:ℝ) (219647825315285600/10000000000000000:ℝ) := bsub b_v7 b_c4 (by norm_num) (by norm_num)
  let v9 : ℝ := v1/c2
  have b_v9 : Bnd v9 (10003598451233927/10000000000000000:ℝ) (10003598451234032/10000000000000000:ℝ) := bdiv b_v1 b_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v10 : ℝ := v5/c2
  have b_v10 : Bnd v10 (10023204842682254/10000000000000000:ℝ) (10023204842682355/10000000000000000:ℝ) := bdiv b_v5 b_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v11 : ℝ := v8/c2
  have b_v11 : Bnd v11 (9983992059785600/10000000000000000:ℝ) (9983992059785710/10000000000000000:ℝ) := bdiv b_v8 b_c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c12 : ℝ := (2:ℝ)
  have b_c12 : Bnd c12 (20000000000000000/10000000000000000:ℝ) (20000000000000000/10000000000000000:ℝ) := by norm_num [c12,Bnd]
  let v13 : ℝ := c12/v1
  have b_v13 : Bnd v13 (908763894835027/10000000000000000:ℝ) (908763894835038/10000000000000000:ℝ) := bdiv b_c12 b_v1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c14 : ℝ := (8:ℝ)
  have b_c14 : Bnd c14 (80000000000000000/10000000000000000:ℝ) (80000000000000000/10000000000000000:ℝ) := by norm_num [c14,Bnd]
  let v15 : ℝ := c14/v5
  have b_v15 : Bnd v15 (3627945046956151/10000000000000000:ℝ) (3627945046956189/10000000000000000:ℝ) := bdiv b_c14 b_v5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c16 : ℝ := (12:ℝ)
  have b_c16 : Bnd c16 (120000000000000000/10000000000000000:ℝ) (120000000000000000/10000000000000000:ℝ) := by norm_num [c16,Bnd]
  let v17 : ℝ := c16/v8
  have b_v17 : Bnd v17 (5463291058208762/10000000000000000:ℝ) (5463291058208822/10000000000000000:ℝ) := bdiv b_c16 b_v8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v18 : ℝ := t*v13
  have b_v18 : Bnd v18 (869565217391294/10000000000000000:ℝ) (869565217391315/10000000000000000:ℝ) := bmul b_t b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v19 : ℝ := v18*v15
  have b_v19 : Bnd v19 (315473482344009/10000000000000000:ℝ) (315473482344021/10000000000000000:ℝ) := bmul b_v18 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v20 : ℝ := v19*v1
  have b_v20 : Bnd v20 (6942914086640184/10000000000000000:ℝ) (6942914086640522/10000000000000000:ℝ) := bmul b_v19 b_v1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v21 : ℝ := v20/v5
  have b_v21 : Bnd v21 (314856384650854/10000000000000000:ℝ) (314856384650873/10000000000000000:ℝ) := bdiv b_v20 b_v5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v22 : ℝ := t*v13
  have b_v22 : Bnd v22 (869565217391294/10000000000000000:ℝ) (869565217391315/10000000000000000:ℝ) := bmul b_t b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v23 : ℝ := v22*v17
  have b_v23 : Bnd v23 (475068787670321/10000000000000000:ℝ) (475068787670339/10000000000000000:ℝ) := bmul b_v22 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v24 : ℝ := v23*v1
  have b_v24 : Bnd v24 (10455274254850485/10000000000000000:ℝ) (10455274254850992/10000000000000000:ℝ) := bmul b_v23 b_v1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v25 : ℝ := v24/v8
  have b_v25 : Bnd v25 (476001719563707/10000000000000000:ℝ) (476001719563737/10000000000000000:ℝ) := bdiv b_v24 b_v8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v26 : ℝ := t*v15
  have b_v26 : Bnd v26 (3471457043320137/10000000000000000:ℝ) (3471457043320211/10000000000000000:ℝ) := bmul b_t b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v27 : ℝ := v26*v13
  have b_v27 : Bnd v27 (315473482344009/10000000000000000:ℝ) (315473482344021/10000000000000000:ℝ) := bmul b_v26 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v28 : ℝ := v27*v5
  have b_v28 : Bnd v28 (6956521739130272/10000000000000000:ℝ) (6956521739130607/10000000000000000:ℝ) := bmul b_v27 b_v5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v29 : ℝ := v28/v1
  have b_v29 : Bnd v29 (316091789507828/10000000000000000:ℝ) (316091789507847/10000000000000000:ℝ) := bdiv b_v28 b_v1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v30 : ℝ := t*v15
  have b_v30 : Bnd v30 (3471457043320137/10000000000000000:ℝ) (3471457043320211/10000000000000000:ℝ) := bmul b_t b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v31 : ℝ := v30*v17
  have b_v31 : Bnd v31 (1896558022372673/10000000000000000:ℝ) (1896558022372735/10000000000000000:ℝ) := bmul b_v30 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v32 : ℝ := v31*v5
  have b_v32 : Bnd v32 (41821097019402042/10000000000000000:ℝ) (41821097019403827/10000000000000000:ℝ) := bmul b_v31 b_v5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v33 : ℝ := v32/v8
  have b_v33 : Bnd v33 (1904006878254835/10000000000000000:ℝ) (1904006878254938/10000000000000000:ℝ) := bdiv b_v32 b_v8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v34 : ℝ := t*v17
  have b_v34 : Bnd v34 (5227637127425310/10000000000000000:ℝ) (5227637127425423/10000000000000000:ℝ) := bmul b_t b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v35 : ℝ := v34*v13
  have b_v35 : Bnd v35 (475068787670321/10000000000000000:ℝ) (475068787670338/10000000000000000:ℝ) := bmul b_v34 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v36 : ℝ := v35*v8
  have b_v36 : Bnd v36 (10434782608695403/10000000000000000:ℝ) (10434782608695891/10000000000000000:ℝ) := bmul b_v35 b_v8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v37 : ℝ := v36/v1
  have b_v37 : Bnd v37 (474137684261742/10000000000000000:ℝ) (474137684261770/10000000000000000:ℝ) := bdiv b_v36 b_v1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v38 : ℝ := t*v17
  have b_v38 : Bnd v38 (5227637127425310/10000000000000000:ℝ) (5227637127425423/10000000000000000:ℝ) := bmul b_t b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v39 : ℝ := v38*v15
  have b_v39 : Bnd v39 (1896558022372673/10000000000000000:ℝ) (1896558022372735/10000000000000000:ℝ) := bmul b_v38 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v40 : ℝ := v39*v8
  have b_v40 : Bnd v40 (41657484519841184/10000000000000000:ℝ) (41657484519843002/10000000000000000:ℝ) := bmul b_v39 b_v8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v41 : ℝ := v40/v5
  have b_v41 : Bnd v41 (1889138307905129/10000000000000000:ℝ) (1889138307905232/10000000000000000:ℝ) := bdiv b_v40 b_v5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c42 : ℝ := (3/20000:ℝ)
  have b_c42 : Bnd c42 (1500000000000/10000000000000000:ℝ) (1500000000000/10000000000000000:ℝ) := by norm_num [c42,Bnd]
  let v43 : ℝ := v21+c42
  have b_v43 : Bnd v43 (316356384650854/10000000000000000:ℝ) (316356384650873/10000000000000000:ℝ) := badd b_v21 b_c42 (by norm_num) (by norm_num)
  let v44 : ℝ := v25-c42
  have b_v44 : Bnd v44 (474501719563707/10000000000000000:ℝ) (474501719563737/10000000000000000:ℝ) := bsub b_v25 b_c42 (by norm_num) (by norm_num)
  let v45 : ℝ := v33+c42
  have b_v45 : Bnd v45 (1905506878254835/10000000000000000:ℝ) (1905506878254938/10000000000000000:ℝ) := badd b_v33 b_c42 (by norm_num) (by norm_num)
  let v46 : ℝ := v13-v21
  have b_v46 : Bnd v46 (593907510184154/10000000000000000:ℝ) (593907510184184/10000000000000000:ℝ) := bsub b_v13 b_v21 (by norm_num) (by norm_num)
  let v47 : ℝ := v46-v25
  have b_v47 : Bnd v47 (117905790620417/10000000000000000:ℝ) (117905790620477/10000000000000000:ℝ) := bsub b_v46 b_v25 (by norm_num) (by norm_num)
  let v48 : ℝ := v15-v33
  have b_v48 : Bnd v48 (1723938168701213/10000000000000000:ℝ) (1723938168701354/10000000000000000:ℝ) := bsub b_v15 b_v33 (by norm_num) (by norm_num)
  let v49 : ℝ := v48-v43
  have b_v49 : Bnd v49 (1407581784050340/10000000000000000:ℝ) (1407581784050500/10000000000000000:ℝ) := bsub b_v48 b_v43 (by norm_num) (by norm_num)
  let v50 : ℝ := v17-v44
  have b_v50 : Bnd v50 (4988789338645025/10000000000000000:ℝ) (4988789338645115/10000000000000000:ℝ) := bsub b_v17 b_v44 (by norm_num) (by norm_num)
  let v51 : ℝ := v50-v45
  have b_v51 : Bnd v51 (3083282460390087/10000000000000000:ℝ) (3083282460390280/10000000000000000:ℝ) := bsub b_v50 b_v45 (by norm_num) (by norm_num)
  let v52 : ℝ := v47/v13
  have b_v52 : Bnd v52 (1297430402886105/10000000000000000:ℝ) (1297430402886782/10000000000000000:ℝ) := bdiv b_v47 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v53 : ℝ := v21/v13
  have b_v53 : Bnd v53 (3464666526039833/10000000000000000:ℝ) (3464666526040085/10000000000000000:ℝ) := bdiv b_v21 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v54 : ℝ := v25/v13
  have b_v54 : Bnd v54 (5237903071073400/10000000000000000:ℝ) (5237903071073794/10000000000000000:ℝ) := bdiv b_v25 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v55 : ℝ := v43/v15
  have b_v55 : Bnd v55 (871998832827619/10000000000000000:ℝ) (871998832827681/10000000000000000:ℝ) := bdiv b_v43 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v56 : ℝ := v49/v15
  have b_v56 : Bnd v56 (3879832152450290/10000000000000000:ℝ) (3879832152450772/10000000000000000:ℝ) := bdiv b_v49 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v57 : ℝ := v33/v15
  have b_v57 : Bnd v57 (5248169014721649/10000000000000000:ℝ) (5248169014721989/10000000000000000:ℝ) := bdiv b_v33 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v58 : ℝ := v44/v17
  have b_v58 : Bnd v58 (868527256754421/10000000000000000:ℝ) (868527256754487/10000000000000000:ℝ) := bdiv b_v44 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v59 : ℝ := v45/v17
  have b_v59 : Bnd v59 (3487837016099904/10000000000000000:ℝ) (3487837016100132/10000000000000000:ℝ) := bdiv b_v45 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v60 : ℝ := v51/v17
  have b_v60 : Bnd v60 (5643635727145320/10000000000000000:ℝ) (5643635727145736/10000000000000000:ℝ) := bdiv b_v51 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v61 : ℝ := v52-v13
  have b_v61 : Bnd v61 (388666508051067/10000000000000000:ℝ) (388666508051755/10000000000000000:ℝ) := bsub b_v52 b_v13 (by norm_num) (by norm_num)
  let v62 : ℝ := v56-v15
  have b_v62 : Bnd v62 (251887105494101/10000000000000000:ℝ) (251887105494621/10000000000000000:ℝ) := bsub b_v56 b_v15 (by norm_num) (by norm_num)
  let v63 : ℝ := v60-v17
  have b_v63 : Bnd v63 (180344668936498/10000000000000000:ℝ) (180344668936974/10000000000000000:ℝ) := bsub b_v60 b_v17 (by norm_num) (by norm_num)
  let v64 : ℝ := v13*v52
  have b_v64 : Bnd v64 (117905790620415/10000000000000000:ℝ) (117905790620479/10000000000000000:ℝ) := bmul b_v13 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v65 : ℝ := v13*v52
  have b_v65 : Bnd v65 (117905790620415/10000000000000000:ℝ) (117905790620479/10000000000000000:ℝ) := bmul b_v13 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v66 : ℝ := v64+v65
  have b_v66 : Bnd v66 (235811581240830/10000000000000000:ℝ) (235811581240958/10000000000000000:ℝ) := badd b_v64 b_v65 (by norm_num) (by norm_num)
  let v67 : ℝ := v66/c12
  have b_v67 : Bnd v67 (117905790620415/10000000000000000:ℝ) (117905790620479/10000000000000000:ℝ) := bdiv b_v66 b_c12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v68 : ℝ := v13*v52
  have b_v68 : Bnd v68 (117905790620415/10000000000000000:ℝ) (117905790620479/10000000000000000:ℝ) := bmul b_v13 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v69 : ℝ := v68*v52
  have b_v69 : Bnd v69 (15297455742724/10000000000000000:ℝ) (15297455742742/10000000000000000:ℝ) := bmul b_v68 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v70 : ℝ := v15*v55
  have b_v70 : Bnd v70 (316356384650850/10000000000000000:ℝ) (316356384650877/10000000000000000:ℝ) := bmul b_v15 b_v55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v71 : ℝ := v70*v55
  have b_v71 : Bnd v71 (27586239817310/10000000000000000:ℝ) (27586239817315/10000000000000000:ℝ) := bmul b_v70 b_v55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v72 : ℝ := v17*v58
  have b_v72 : Bnd v72 (474501719563701/10000000000000000:ℝ) (474501719563743/10000000000000000:ℝ) := bmul b_v17 b_v58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v73 : ℝ := v72*v58
  have b_v73 : Bnd v73 (41211767681791/10000000000000000:ℝ) (41211767681799/10000000000000000:ℝ) := bmul b_v72 b_v58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v74 : ℝ := v69+v71
  have b_v74 : Bnd v74 (42883695560034/10000000000000000:ℝ) (42883695560057/10000000000000000:ℝ) := badd b_v69 b_v71 (by norm_num) (by norm_num)
  let v75 : ℝ := v74+v73
  have b_v75 : Bnd v75 (84095463241825/10000000000000000:ℝ) (84095463241856/10000000000000000:ℝ) := badd b_v74 b_v73 (by norm_num) (by norm_num)
  let v76 : ℝ := v67-v75
  have b_v76 : Bnd v76 (33810327378559/10000000000000000:ℝ) (33810327378654/10000000000000000:ℝ) := bsub b_v67 b_v75 (by norm_num) (by norm_num)
  let v77 : ℝ := v15*v56
  have b_v77 : Bnd v77 (1407581784050325/10000000000000000:ℝ) (1407581784050515/10000000000000000:ℝ) := bmul b_v15 b_v56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v78 : ℝ := v15*v56
  have b_v78 : Bnd v78 (1407581784050325/10000000000000000:ℝ) (1407581784050515/10000000000000000:ℝ) := bmul b_v15 b_v56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v79 : ℝ := v77+v78
  have b_v79 : Bnd v79 (2815163568100650/10000000000000000:ℝ) (2815163568101030/10000000000000000:ℝ) := badd b_v77 b_v78 (by norm_num) (by norm_num)
  let v80 : ℝ := v79/c12
  have b_v80 : Bnd v80 (1407581784050325/10000000000000000:ℝ) (1407581784050515/10000000000000000:ℝ) := bdiv b_v79 b_c12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v81 : ℝ := v13*v53
  have b_v81 : Bnd v81 (314856384650850/10000000000000000:ℝ) (314856384650877/10000000000000000:ℝ) := bmul b_v13 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v82 : ℝ := v81*v53
  have b_v82 : Bnd v82 (109087237640972/10000000000000000:ℝ) (109087237640990/10000000000000000:ℝ) := bmul b_v81 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v83 : ℝ := v15*v56
  have b_v83 : Bnd v83 (1407581784050325/10000000000000000:ℝ) (1407581784050515/10000000000000000:ℝ) := bmul b_v15 b_v56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v84 : ℝ := v83*v56
  have b_v84 : Bnd v84 (546118106296179/10000000000000000:ℝ) (546118106296321/10000000000000000:ℝ) := bmul b_v83 b_v56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v85 : ℝ := v17*v59
  have b_v85 : Bnd v85 (1905506878254813/10000000000000000:ℝ) (1905506878254960/10000000000000000:ℝ) := bmul b_v17 b_v59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v86 : ℝ := v85*v59
  have b_v86 : Bnd v86 (664609742441011/10000000000000000:ℝ) (664609742441106/10000000000000000:ℝ) := bmul b_v85 b_v59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v87 : ℝ := v82+v84
  have b_v87 : Bnd v87 (655205343937151/10000000000000000:ℝ) (655205343937311/10000000000000000:ℝ) := badd b_v82 b_v84 (by norm_num) (by norm_num)
  let v88 : ℝ := v87+v86
  have b_v88 : Bnd v88 (1319815086378162/10000000000000000:ℝ) (1319815086378417/10000000000000000:ℝ) := badd b_v87 b_v86 (by norm_num) (by norm_num)
  let v89 : ℝ := v80-v88
  have b_v89 : Bnd v89 (87766697671908/10000000000000000:ℝ) (87766697672353/10000000000000000:ℝ) := bsub b_v80 b_v88 (by norm_num) (by norm_num)
  let v90 : ℝ := v13*v53
  have b_v90 : Bnd v90 (314856384650850/10000000000000000:ℝ) (314856384650877/10000000000000000:ℝ) := bmul b_v13 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v91 : ℝ := v15*v55
  have b_v91 : Bnd v91 (316356384650850/10000000000000000:ℝ) (316356384650877/10000000000000000:ℝ) := bmul b_v15 b_v55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v92 : ℝ := v90+v91
  have b_v92 : Bnd v92 (631212769301700/10000000000000000:ℝ) (631212769301754/10000000000000000:ℝ) := badd b_v90 b_v91 (by norm_num) (by norm_num)
  let v93 : ℝ := v92/c12
  have b_v93 : Bnd v93 (315606384650850/10000000000000000:ℝ) (315606384650877/10000000000000000:ℝ) := bdiv b_v92 b_c12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v94 : ℝ := v13*v52
  have b_v94 : Bnd v94 (117905790620415/10000000000000000:ℝ) (117905790620479/10000000000000000:ℝ) := bmul b_v13 b_v52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v95 : ℝ := v94*v53
  have b_v95 : Bnd v95 (40850424598881/10000000000000000:ℝ) (40850424598907/10000000000000000:ℝ) := bmul b_v94 b_v53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v96 : ℝ := v15*v55
  have b_v96 : Bnd v96 (316356384650850/10000000000000000:ℝ) (316356384650877/10000000000000000:ℝ) := bmul b_v15 b_v55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v97 : ℝ := v96*v56
  have b_v97 : Bnd v97 (122740967280129/10000000000000000:ℝ) (122740967280156/10000000000000000:ℝ) := bmul b_v96 b_v56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v98 : ℝ := v17*v58
  have b_v98 : Bnd v98 (474501719563701/10000000000000000:ℝ) (474501719563743/10000000000000000:ℝ) := bmul b_v17 b_v58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v99 : ℝ := v98*v59
  have b_v99 : Bnd v99 (165498466169733/10000000000000000:ℝ) (165498466169759/10000000000000000:ℝ) := bmul b_v98 b_v59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v100 : ℝ := v95+v97
  have b_v100 : Bnd v100 (163591391879010/10000000000000000:ℝ) (163591391879063/10000000000000000:ℝ) := badd b_v95 b_v97 (by norm_num) (by norm_num)
  let v101 : ℝ := v100+v99
  have b_v101 : Bnd v101 (329089858048743/10000000000000000:ℝ) (329089858048822/10000000000000000:ℝ) := badd b_v100 b_v99 (by norm_num) (by norm_num)
  let v102 : ℝ := v93-v101
  have b_v102 : Bnd v102 (-13483473397972/10000000000000000:ℝ) (-13483473397866/10000000000000000:ℝ) := bsub b_v93 b_v101 (by norm_num) (by norm_num)
  let v103 : ℝ := v61*v62
  have b_v103 : Bnd v103 (9790008171548/10000000000000000:ℝ) (9790008171586/10000000000000000:ℝ) := bmul b_v61 b_v62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v104 : ℝ := v53*v55
  have b_v104 : Bnd v104 (302118516684365/10000000000000000:ℝ) (302118516684410/10000000000000000:ℝ) := bmul b_v53 b_v55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v105 : ℝ := v13*v15
  have b_v105 : Bnd v105 (329694547111931/10000000000000000:ℝ) (329694547111940/10000000000000000:ℝ) := bmul b_v13 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v106 : ℝ := v62*v63
  have b_v106 : Bnd v106 (4542649664970/10000000000000000:ℝ) (4542649664993/10000000000000000:ℝ) := bmul b_v62 b_v63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v107 : ℝ := v57*v59
  have b_v107 : Bnd v107 (1830475815629472/10000000000000000:ℝ) (1830475815629712/10000000000000000:ℝ) := bmul b_v57 b_v59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v108 : ℝ := v15*v17
  have b_v108 : Bnd v108 (1982051973470830/10000000000000000:ℝ) (1982051973470874/10000000000000000:ℝ) := bmul b_v15 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v109 : ℝ := v61*v63
  have b_v109 : Bnd v109 (7009393272117/10000000000000000:ℝ) (7009393272149/10000000000000000:ℝ) := bmul b_v61 b_v63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v110 : ℝ := v54*v58
  have b_v110 : Bnd v110 (454926158546493/10000000000000000:ℝ) (454926158546563/10000000000000000:ℝ) := bmul b_v54 b_v58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v111 : ℝ := v13*v17
  have b_v111 : Bnd v111 (496484166067517/10000000000000000:ℝ) (496484166067529/10000000000000000:ℝ) := bmul b_v13 b_v17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v112 : ℝ := v13*v15
  have b_v112 : Bnd v112 (329694547111931/10000000000000000:ℝ) (329694547111940/10000000000000000:ℝ) := bmul b_v13 b_v15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v113 : ℝ := v112*v9
  have b_v113 : Bnd v113 (329813186086918/10000000000000000:ℝ) (329813186086931/10000000000000000:ℝ) := bmul b_v112 b_v9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v114 : ℝ := v113/v10
  have b_v114 : Bnd v114 (329049631593336/10000000000000000:ℝ) (329049631593354/10000000000000000:ℝ) := bdiv b_v113 b_v10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v115 : ℝ := v15*v13
  have b_v115 : Bnd v115 (329694547111931/10000000000000000:ℝ) (329694547111940/10000000000000000:ℝ) := bmul b_v15 b_v13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v116 : ℝ := v115*v10
  have b_v116 : Bnd v116 (330459598121823/10000000000000000:ℝ) (330459598121837/10000000000000000:ℝ) := bmul b_v115 b_v10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v117 : ℝ := v116/v9
  have b_v117 : Bnd v117 (330340726622286/10000000000000000:ℝ) (330340726622304/10000000000000000:ℝ) := bdiv b_v116 b_v9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let c118 : ℝ := (1/1000:ℝ)
  have b_c118 : Bnd c118 (10000000000000/10000000000000000:ℝ) (10000000000000/10000000000000000:ℝ) := by norm_num [c118,Bnd]
  let c119 : ℝ := (1001/1000:ℝ)
  have b_c119 : Bnd c119 (10010000000000000/10000000000000000:ℝ) (10010000000000000/10000000000000000:ℝ) := by norm_num [c119,Bnd]
  let v120 : ℝ := v117/c119
  have b_v120 : Bnd v120 (330010715906379/10000000000000000:ℝ) (330010715906398/10000000000000000:ℝ) := bdiv b_v117 b_c119 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v121 : ℝ := v120-v114
  have b_v121 : Bnd v121 (961084313025/10000000000000000:ℝ) (961084313062/10000000000000000:ℝ) := bsub b_v120 b_v114 (by norm_num) (by norm_num)
  let v122 : ℝ := c118*v121
  have b_v122 : Bnd v122 (961084313/10000000000000000:ℝ) (961084314/10000000000000000:ℝ) := bmul b_c118 b_v121 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v123 : ℝ := v13/v9
  have b_v123 : Bnd v123 (908436998211301/10000000000000000:ℝ) (908436998211323/10000000000000000:ℝ) := bdiv b_v13 b_v9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v124 : ℝ := v15/v10
  have b_v124 : Bnd v124 (3619545947526759/10000000000000000:ℝ) (3619545947526834/10000000000000000:ℝ) := bdiv b_v15 b_v10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v125 : ℝ := v123+v124
  have b_v125 : Bnd v125 (4527982945738060/10000000000000000:ℝ) (4527982945738157/10000000000000000:ℝ) := badd b_v123 b_v124 (by norm_num) (by norm_num)
  let v126 : ℝ := v17/v11
  have b_v126 : Bnd v126 (5472050684229032/10000000000000000:ℝ) (5472050684229153/10000000000000000:ℝ) := bdiv b_v17 b_v11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v127 : ℝ := v125+v126
  have b_v127 : Bnd v127 (10000033629967092/10000000000000000:ℝ) (10000033629967310/10000000000000000:ℝ) := badd b_v125 b_v126 (by norm_num) (by norm_num)
  let c128 : ℝ := (11:ℝ)
  have b_c128 : Bnd c128 (110000000000000000/10000000000000000:ℝ) (110000000000000000/10000000000000000:ℝ) := by norm_num [c128,Bnd]
  let v129 : ℝ := c128*v9
  have b_v129 : Bnd v129 (110039582963573197/10000000000000000:ℝ) (110039582963574352/10000000000000000:ℝ) := bmul b_c128 b_v9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v130 : ℝ := v13/v129
  have b_v130 : Bnd v130 (82585181655572/10000000000000000:ℝ) (82585181655575/10000000000000000:ℝ) := bdiv b_v13 b_v129 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v131 : ℝ := c128*v11
  have b_v131 : Bnd v131 (109823912657641600/10000000000000000:ℝ) (109823912657642810/10000000000000000:ℝ) := bmul b_c128 b_v11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v132 : ℝ := v17/v131
  have b_v132 : Bnd v132 (497459153111730/10000000000000000:ℝ) (497459153111742/10000000000000000:ℝ) := bdiv b_v17 b_v131 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v133 : ℝ := c12*v127
  have b_v133 : Bnd v133 (20000067259934184/10000000000000000:ℝ) (20000067259934620/10000000000000000:ℝ) := bmul b_c12 b_v127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v134 : ℝ := v133+v130
  have b_v134 : Bnd v134 (20082652441589756/10000000000000000:ℝ) (20082652441590195/10000000000000000:ℝ) := badd b_v133 b_v130 (by norm_num) (by norm_num)
  let v135 : ℝ := c12*v132
  have b_v135 : Bnd v135 (994918306223460/10000000000000000:ℝ) (994918306223484/10000000000000000:ℝ) := bmul b_c12 b_v132 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let v136 : ℝ := v134+v135
  have b_v136 : Bnd v136 (21077570747813216/10000000000000000:ℝ) (21077570747813679/10000000000000000:ℝ) := badd b_v134 b_v135 (by norm_num) (by norm_num)
  have denpos0 : 0<den t 0 := by change 0<v1; linarith only [b_v1.1]
  have denpos1 : 0<den t 1 := by change 0<v5; linarith only [b_v5.1]
  have denpos2 : 0<den t 2 := by change 0<v8; linarith only [b_v8.1]
  have rpos0 : 0<r t 0 := by change 0<v13; linarith only [b_v13.1]
  have rpos1 : 0<r t 1 := by change 0<v15; linarith only [b_v15.1]
  have rpos2 : 0<r t 2 := by change 0<v17; linarith only [b_v17.1]
  have apos00 : 0<A t 0 0 := by change 0<v47; linarith only [b_v47.1]
  have apos01 : 0<A t 0 1 := by change 0<v21; linarith only [b_v21.1]
  have apos02 : 0<A t 0 2 := by change 0<v25; linarith only [b_v25.1]
  have apos10 : 0<A t 1 0 := by change 0<v43; linarith only [b_v43.1]
  have apos11 : 0<A t 1 1 := by change 0<v49; linarith only [b_v49.1]
  have apos12 : 0<A t 1 2 := by change 0<v33; linarith only [b_v33.1]
  have apos20 : 0<A t 2 0 := by change 0<v44; linarith only [b_v44.1]
  have apos21 : 0<A t 2 1 := by change 0<v45; linarith only [b_v45.1]
  have apos22 : 0<A t 2 2 := by change 0<v51; linarith only [b_v51.1]
  have dg0 : r t 0≤K t 0 0 := by
    have hh : 0≤K t 0 0-r t 0 := by change 0≤v61; linarith only [b_v61.1]
    linarith
  have dg1 : r t 1≤K t 1 1 := by
    have hh : 0≤K t 1 1-r t 1 := by change 0≤v62; linarith only [b_v62.1]
    linarith
  have dg2 : r t 2≤K t 2 2 := by
    have hh : 0≤K t 2 2-r t 2 := by change 0≤v63; linarith only [b_v63.1]
    linarith
  have floor10 : ell t 1 0≤A t 1 0 := by
    change v29≤v43; linarith only [b_v29.2,b_v43.1]
  have floor20 : ell t 2 0≤A t 2 0 := by
    change v37≤v44; linarith only [b_v37.2,b_v44.1]
  have floor21 : ell t 2 1≤A t 2 1 := by
    change v41≤v45; linarith only [b_v41.2,b_v45.1]
  have hh00 : hess (r t) (K t) 0 0=v76 := by unfold hess; rw [Fin.sum_univ_three]; rfl
  have hh11 : hess (r t) (K t) 1 1=v89 := by unfold hess; rw [Fin.sum_univ_three]; rfl
  have hh01 : hess (r t) (K t) 0 1=v102 := by unfold hess; rw [Fin.sum_univ_three]; rfl
  have h00 : (3380:ℝ)/1000000≤hess (r t) (K t) 0 0 := by rw [hh00]; linarith only [b_v76.1]
  have h11 : (8770:ℝ)/1000000≤hess (r t) (K t) 1 1 := by rw [hh11]; linarith only [b_v89.1]
  have ho : -(1350:ℝ)/1000000≤hess (r t) (K t) 0 1 := by rw [hh01]; linarith only [b_v102.1]
  have hn : hess (r t) (K t) 0 1≤0 := by rw [hh01]; linarith only [b_v102.2]
  have hmul : (3380:ℝ)/1000000*(8770/1000000)≤hess (r t) (K t) 0 0*hess (r t) (K t) 1 1 :=
    mul_le_mul h00 h11 (by norm_num) (by linarith)
  have hsq : (hess (r t) (K t) 0 1)^2≤((1350:ℝ)/1000000)^2 := by
    have hh := mul_le_mul (show -hess (r t) (K t) 0 1≤(1350:ℝ)/1000000 by linarith)
      (show -hess (r t) (K t) 0 1≤(1350:ℝ)/1000000 by linarith)
      (show 0≤-hess (r t) (K t) 0 1 by linarith) (by norm_num)
    nlinarith only [hh]
  have hdet : 0≤hess (r t) (K t) 0 0*hess (r t) (K t) 1 1-(hess (r t) (K t) 0 1)^2 := by
    nlinarith only [hmul,hsq]
  have pair01 : Real.sqrt (r t 0*r t 1)≤Real.sqrt ((K t 0 0-r t 0)*(K t 1 1-r t 1))+Real.sqrt (K t 0 1*K t 1 0) := by
    change Real.sqrt v105≤Real.sqrt v103+Real.sqrt v104
    have hd : (310:ℝ)/10000≤Real.sqrt v103 := (Real.le_sqrt (by norm_num) (by linarith only [b_v103.1])).2 (by nlinarith only [b_v103.1])
    have ha : (1730:ℝ)/10000≤Real.sqrt v104 := (Real.le_sqrt (by norm_num) (by linarith only [b_v104.1])).2 (by nlinarith only [b_v104.1])
    have hr : Real.sqrt v105≤(1820:ℝ)/10000 := Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith only [b_v105.2]⟩
    linarith only [hd,ha,hr]
  have pair12 : Real.sqrt (r t 1*r t 2)≤Real.sqrt ((K t 1 1-r t 1)*(K t 2 2-r t 2))+Real.sqrt (K t 1 2*K t 2 1) := by
    change Real.sqrt v108≤Real.sqrt v106+Real.sqrt v107
    have hd : (210:ℝ)/10000≤Real.sqrt v106 := (Real.le_sqrt (by norm_num) (by linarith only [b_v106.1])).2 (by nlinarith only [b_v106.1])
    have ha : (4270:ℝ)/10000≤Real.sqrt v107 := (Real.le_sqrt (by norm_num) (by linarith only [b_v107.1])).2 (by nlinarith only [b_v107.1])
    have hr : Real.sqrt v108≤(4460:ℝ)/10000 := Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith only [b_v108.2]⟩
    linarith only [hd,ha,hr]
  have pair02 : Real.sqrt (r t 0*r t 2)≤Real.sqrt ((K t 0 0-r t 0)*(K t 2 2-r t 2))+Real.sqrt (K t 0 2*K t 2 0) := by
    change Real.sqrt v111≤Real.sqrt v109+Real.sqrt v110
    have hd : (260:ℝ)/10000≤Real.sqrt v109 := (Real.le_sqrt (by norm_num) (by linarith only [b_v109.1])).2 (by nlinarith only [b_v109.1])
    have ha : (2130:ℝ)/10000≤Real.sqrt v110 := (Real.le_sqrt (by norm_num) (by linarith only [b_v110.1])).2 (by nlinarith only [b_v110.1])
    have hr : Real.sqrt v111≤(2230:ℝ)/10000 := Real.sqrt_le_iff.2 ⟨by norm_num,by nlinarith only [b_v111.2]⟩
    linarith only [hd,ha,hr]
  have pair10 : Real.sqrt (r t 1*r t 0)≤Real.sqrt ((K t 1 1-r t 1)*(K t 0 0-r t 0))+Real.sqrt (K t 1 0*K t 0 1) := by
    rw [mul_comm (r t 1) (r t 0),mul_comm (K t 1 1-r t 1) (K t 0 0-r t 0),mul_comm (K t 1 0) (K t 0 1)]
    exact pair01
  have pair20 : Real.sqrt (r t 2*r t 0)≤Real.sqrt ((K t 2 2-r t 2)*(K t 0 0-r t 0))+Real.sqrt (K t 2 0*K t 0 2) := by
    rw [mul_comm (r t 2) (r t 0),mul_comm (K t 2 2-r t 2) (K t 0 0-r t 0),mul_comm (K t 2 0) (K t 0 2)]
    exact pair02
  have pair21 : Real.sqrt (r t 2*r t 1)≤Real.sqrt ((K t 2 2-r t 2)*(K t 1 1-r t 1))+Real.sqrt (K t 2 1*K t 1 2) := by
    rw [mul_comm (r t 2) (r t 1),mul_comm (K t 2 2-r t 2) (K t 1 1-r t 1),mul_comm (K t 2 1) (K t 1 2)]
    exact pair12
  have hpairs : finitePairs (r t) (K t) := by
    constructor
    · intro i; fin_cases i <;> first | exact dg0 | exact dg1 | exact dg2
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals first | exact pair01 | exact pair02 | exact pair12 | exact pair10 | exact pair20 | exact pair21
  have hDelta : 9/100000000<Delta t := by change 9/100000000<v122; linarith only [b_v122.1]
  have htrace : totalTrace t<3 := by unfold totalTrace Z; rw [Fin.sum_univ_three]; change v136<3; linarith only [b_v136.2]
  refine ⟨?_,?_,?_,floor10,floor20,floor21,⟨by linarith,by linarith,hdet⟩,hpairs,hDelta,htrace⟩
  · intro i; fin_cases i <;> first | exact denpos0 | exact denpos1 | exact denpos2
  · intro i; fin_cases i <;> first | exact rpos0 | exact rpos1 | exact rpos2
  · intro i j; fin_cases i <;> fin_cases j
    all_goals first | exact apos00 | exact apos01 | exact apos02 | exact apos10 | exact apos11 | exact apos12 | exact apos20 | exact apos21 | exact apos22

theorem A_rows (t : ℝ) : ∀ i,∑ j,A t i j=r t i := by
  intro i; fin_cases i <;> norm_num [A,Fin.sum_univ_three] <;> ring

theorem A_cols (t : ℝ) : ∀ j,∑ i,A t i j=r t j := by
  intro j; fin_cases j <;> norm_num [A,Fin.sum_univ_three] <;> ring

theorem K_stationary (t : ℝ) (hr : ∀ i,0<r t i) :
    (∀ i,∑ j,K t i j=1) ∧ (∀ j,∑ i,r t i*K t i j=r t j) := by
  constructor
  · intro i
    unfold K
    rw [←Finset.sum_div,A_rows,div_self (hr i).ne']
  · intro j
    have he (i : Fin 3) : r t i*K t i j=A t i j := by unfold K; field_simp [(hr i).ne']
    simp_rw [he,A_cols]

theorem actual_floors (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ i j,ell t i j≤A t i j := by
  obtain ⟨hd,hr,_,f10,f20,f21,_,hp,_,_⟩ := literal_numerics t htl htu
  have ht1 : t≤1 := by norm_num [hi] at htu; linarith
  have diag (i : Fin 3) : ell t i i≤A t i i := by
    have hh := mul_le_mul_of_nonneg_right (hp.1 i) (hr i).le
    have he : K t i i*r t i=A t i i := by unfold K; field_simp [(hr i).ne']
    rw [he] at hh
    have hel : ell t i i=t*r t i*r t i := by unfold ell; field_simp [(hd i).ne']
    rw [hel]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht1 (hr i).le) (hr i).le).trans (by simpa using hh)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first | exact diag _ | exact f10 | exact f20 | exact f21 | exact le_rfl

theorem actual_B_nonnegative (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ i j,0≤B t i j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  intro i j
  have hf := actual_floors t htl htu i j
  have he : B t i j=(den t j/(den t i*r t i*r t j))*(A t i j-ell t i j) := by
    unfold B DirectedThreeRoot.physicalB h K ell
    field_simp [(hd i).ne',(hd j).ne',(hr i).ne',(hr j).ne']
  rw [he]
  exact mul_nonneg (by positivity [hd i,hd j,hr i,hr j]) (sub_nonneg.mpr hf)

theorem actual_B_discount_zero (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    B t 0 1=0 ∧ B t 0 2=0 := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  constructor <;> unfold B DirectedThreeRoot.physicalB h K A ell <;>
    norm_num <;> field_simp [(hd 0).ne',(hd 1).ne',(hd 2).ne',(hr 0).ne',(hr 1).ne',(hr 2).ne'] <;> ring

theorem actual_B_caps (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ j,localMass cost (B t) j=cap t j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hdisc := actual_B_discount_zero t htl htu
  have he (i j : Fin 3) : c i*(t+B t i j)=den t j/(2*r t j)*A t i j := by
    have hrden (j : Fin 3) : r t j*den t j=2*c j := by
      fin_cases j <;> norm_num [r,c] <;>
        field_simp [(hd (0:Fin 3)).ne',(hd (1:Fin 3)).ne',(hd (2:Fin 3)).ne']
    have hc (i : Fin 3) : c i=r t i*den t i/2 := by linarith [hrden i]
    rw [hc i]
    unfold B DirectedThreeRoot.physicalB h K
    field_simp [(hd i).ne',(hd j).ne',(hr i).ne',(hr j).ne']
    ring
  have hprice (i j : Fin 3) : c i*B t i j=cost i j*B t i j := by
    fin_cases i <;> fin_cases j <;> norm_num [c,cost,branch,hdisc.1,hdisc.2]
  intro j
  have hs := Finset.sum_congr rfl (fun i (_ : i∈Finset.univ)=>he i j)
  simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,A_cols,hprice] at hs
  have hc : (∑ i,c i)=11 := by norm_num [Fin.sum_univ_three,c]
  rw [hc] at hs
  have hprod : den t j/(2*r t j)*r t j=den t j/2 := by field_simp [(hr j).ne']
  rw [hprod] at hs
  have hcap : den t j/2-11*t=cap t j := by fin_cases j <;> norm_num [den,cap] <;> ring
  unfold localMass
  linarith

theorem actual_B_gate (t : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1) :
    ∀ p q' : Fin 3 → ℝ,prob p → prob q' → rowProbability t (B t) p q' := by
  obtain ⟨hd,hr,hA,_,_,_,hH,hpairs,_,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; exact div_pos (hd i) (by norm_num)
  have hK (i j : Fin 3) : 0<K t i j := div_pos (hA i j) (hr i)
  exact (physical_closed_test t (h t) (r t) (K t) hh hr hrt
    (K_stationary t hr).1 (K_stationary t hr).2 hK).2 ⟨hH,hpairs⟩

theorem local_lower (t T : ℝ) (_htl : lo≤t) (_htu : t≤hi) (hrt : ∑ i,r t i=1)
    (hT : (1:ℝ)/2≤T) (b : Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j,0≤b i j) (hc : ∀ j,localMass cost b j≤cap T j)
    (H : ∀ p q' : Fin 3 → ℝ,prob p → prob q' → rowProbability T b p q') :
    t≤T := by
  have hd (i : Fin 3) : 0<den T i := by fin_cases i <;> norm_num [den] <;> linarith
  have hq0 (i : Fin 3) : 0<q i := by fin_cases i <;> norm_num [q,c]
  have hq1 : (∑ i,q i)=1 := by norm_num [Fin.sum_univ_three,q,c]
  have hh (i : Fin 3) : 0<h T i := by unfold h; exact div_pos (hd i) (by norm_num)
  have hcol (j : Fin 3) : (∑ i,q i*(T+b i j))≤h T j := by
    have hdom (i : Fin 3) : q i≤cost i j/11 := by fin_cases i <;> fin_cases j <;> norm_num [q,c,cost,branch]
    have hs : (∑ i,q i*b i j)≤localMass cost b j/11 := by
      unfold localMass
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro i _
      have he := mul_le_mul_of_nonneg_right (hdom i) (hb i j)
      linarith only [he,show cost i j/11*b i j=cost i j*b i j/11 by ring]
    have hcap : h T j=T+cap T j/11 := by fin_cases j <;> norm_num [h,den,cap] <;> ring
    simp_rw [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hq1,one_mul]
    rw [hcap]
    linarith only [hs,hc j]
  have hlow := ReversibleMarkovIncidenceRoot.finite_root_lower T b q (h T) (fun i=>(hq0 i).le) hh hcol H
  have he (i : Fin 3) : q i/h T i=r T i := by fin_cases i <;> norm_num [q,h,r,c] <;> ring
  simp_rw [he] at hlow
  by_contra! hbad
  have hden (i : Fin 3) : den T i<den t i := by fin_cases i <;> norm_num [den] <;> linarith
  have hrlt (i : Fin 3) : r t i<r T i := by
    unfold r
    apply div_lt_div_of_pos_left (by fin_cases i <;> norm_num) (hd i) (hden i)
  have hsum : (∑ i,r t i)<∑ i,r T i := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three]
    linarith only [hrlt 0,hrlt 1,hrlt 2]
  linarith only [hrt,hlow,hsum]

def L0 (t : ℝ) (i j : Fin 3) : ℝ := r t i*r t j
def Nt (t : ℝ) : Fin 3 → Fin 3 → ℝ := tilt (N0 t) 0 1 (1001/1000)

theorem root_scaling (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ i,h t i*r t i=q i := by
  have hd := (literal_numerics t htl htu).1
  intro i
  fin_cases i <;> norm_num [h,r,q,c] <;>
    field_simp [(hd (0:Fin 3)).ne',(hd (1:Fin 3)).ne',(hd (2:Fin 3)).ne'] <;> norm_num

theorem N0_trace (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    (∑ i,∑ j,N0 t i j)=Z t := by
  have hh := root_scaling t htl htu
  have he (i j : Fin 3) : N0 t i j=q i*(r t j/h t j) := by
    unfold N0
    rw [←hh i]
    ring
  simp_rw [he,←Finset.mul_sum,←Finset.sum_mul]
  have hq : (∑ i,q i)=1 := by norm_num [q,c,Fin.sum_univ_three]
  rw [hq,one_mul]
  rfl

theorem L0_sum (t : ℝ) (hrt : ∑ i,r t i=1) :
    (∑ i,∑ j,L0 t i j)=1 := by
  unfold L0
  rw [sum_outer,hrt,mul_one]

theorem N0_ppt (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    pptMoment (L0 t) (N0 t) := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; exact div_pos (hd i) (by norm_num)
  have hbase : pptMoment (L0 t) (L0 t) := by
    refine ⟨prod_psd (r t),?_,fun _=>rfl,?_⟩
    · intro i j; unfold L0; positivity [hr i,hr j]
    · intro i j; unfold L0; ring_nf; exact le_rfl
  have H := filter_ppt (h t) (L0 t) (L0 t) hh hbase
  have he : filteredN (h t) (L0 t)=N0 t := by
    funext i j; unfold filteredN L0 N0; ring
  rwa [he] at H

theorem N0_price_dom (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ i j,N0 t i j≤price t j*cost i j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; exact div_pos (hd i) (by norm_num)
  intro i j
  have he : N0 t i j=q i*(r t j/h t j) := by
    unfold N0
    rw [←root_scaling t htl htu i]
    ring
  rw [he]
  have hq : q i≤cost i j/11 := by fin_cases i <;> fin_cases j <;> norm_num [q,c,cost,branch]
  have hb := mul_le_mul_of_nonneg_right hq (div_nonneg (hr j).le (hh j).le)
  unfold price
  linarith only [hb,show cost i j/11*(r t j/h t j)=r t j/(11*h t j)*cost i j by ring]

theorem Nt_ppt (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    pptMoment (L0 t) (Nt t) :=
  tilt_ppt (L0 t) (N0 t) 0 1 (1001/1000) (by decide) (by norm_num) (N0_ppt t htl htu)

theorem Nt_price_dom (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    ∀ i j,Nt t i j≤price t j*cost i j := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; exact div_pos (hd i) (by norm_num)
  apply tilt_price_dom (N0 t) cost (price t) 0 1 (1001/1000) (by norm_num)
    (fun i j=>(N0_ppt t htl htu).2.1 i j) (N0_price_dom t htl htu)
  have he : N0 t 0 1=price t 1 := by
    unfold N0 price
    have hs := root_scaling t htl htu 0
    norm_num [q,c] at hs
    calc
      _ = (h t 0*r t 0)*(r t 1/h t 1) := by ring
      _ = _ := by rw [hs]; ring
  rw [he]
  have hp : 0≤price t 1 := by unfold price; positivity [hr 1,hh 1]
  norm_num [cost,branch]
  linarith

theorem Nt_trace (t : ℝ) (htl : lo≤t) (htu : t≤hi) :
    (∑ i,∑ j,Nt t i j)=Z t-Delta t := by
  unfold Nt
  rw [tilt_trace (N0 t) 0 1 _ (by decide) (by norm_num),N0_trace t htl htu]
  unfold Delta
  ring

theorem root_price_identity (t : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1) :
    t*Z t+(∑ j,price t j*cap t j)=1 := by
  have hd := (literal_numerics t htl htu).1
  have he (j : Fin 3) : t*(r t j/h t j)+price t j*cap t j=r t j := by
    have hcap : h t j=t+cap t j/11 := by fin_cases j <;> norm_num [h,den,cap] <;> ring
    have hh : 0<h t j := by unfold h; exact div_pos (hd j) (by norm_num)
    unfold price
    field_simp [hh.ne']
    linear_combination -11*r t j*hcap
  unfold Z
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  simp_rw [he,hrt]

theorem product_energy_actual (t T : ℝ) (htl : lo≤t) (htu : t≤hi) (b : Fin 3 → Fin 3 → ℝ)
    (H : ∀ p q' : Fin 3 → ℝ,prob p → prob q' → rowProbability T b p q') :
    0≤momentEnergy (fun i j=>T+b i j) (L0 t) (N0 t) := by
  have hd := (literal_numerics t htl htu).1
  have hh (j : Fin 3) : 0<h t j := by unfold h; exact div_pos (hd j) (by norm_num)
  have hq (i : Fin 3) : 0≤q i := by fin_cases i <;> norm_num [q,c]
  let x : Fin 3 → ℝ := fun i=>Real.sqrt (q i)/h t i
  let y : Fin 3 → ℝ := fun i=>Real.sqrt (q i)
  have xy (i : Fin 3) : x i*y i=r t i := by
    dsimp [x,y]
    rw [div_mul_eq_mul_div,←pow_two,Real.sq_sqrt (hq i)]
    have hs := root_scaling t htl htu i
    field_simp [(hh i).ne']
    linarith
  have hL : prodL x y=L0 t := by funext i j; unfold prodL L0; rw [xy,xy]
  have hN : prodN x y=N0 t := by
    funext i j
    unfold prodN N0 x y
    rw [div_pow,Real.sq_sqrt (hq i),Real.sq_sqrt (hq j)]
    rw [←root_scaling t htl htu i,←root_scaling t htl htu j]
    field_simp [(hh j).ne']
  rw [←hL,←hN,shifted_product_energy]
  exact (quartic_all_iff_probability _ _).2 H x y

section Family
variable {R : Type*} [Fintype R] [Nonempty R]

theorem family_price_bound (T : ℝ) (b : R → Fin 3 → Fin 3 → ℝ)
    (L N : Fin 3 → Fin 3 → ℝ) (γ π : Fin 3 → ℝ)
    (hb : ∀ a i j,0≤b a i j) (hπ : ∀ j,0≤π j)
    (hcap : ∀ j,(∑ a,localMass cost (b a) j)≤(Fintype.card R:ℝ)*γ j)
    (hdom : ∀ i j,N i j≤π j*cost i j)
    (H : ∀ a,0≤momentEnergy (fun i j=>T+b a i j) L N) :
    (∑ i,∑ j,L i j)≤T*(∑ i,∑ j,N i j)+∑ j,π j*γ j := by
  have hh (a : R) : (∑ i,∑ j,L i j)≤T*(∑ i,∑ j,N i j)+∑ j,π j*localMass cost (b a) j := by
    have hg := H a
    unfold momentEnergy at hg
    simp_rw [add_mul,Finset.sum_add_distrib,←Finset.mul_sum] at hg
    have hc : (∑ i,∑ j,b a i j*N i j)≤∑ j,π j*localMass cost (b a) j := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      unfold localMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hh := mul_le_mul_of_nonneg_left (hdom i j) (hb a i j)
      linarith only [hh,show b a i j*(π j*cost i j)=π j*(cost i j*b a i j) by ring]
    linarith
  have hsum := Finset.sum_le_sum (fun a (_ : a∈Finset.univ)=>hh a)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hc : (∑ a,∑ j,π j*localMass cost (b a) j)≤(Fintype.card R:ℝ)*(∑ j,π j*γ j) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left (hcap j) (hπ j)
    linarith only [hh,show π j*((Fintype.card R:ℝ)*γ j)=(Fintype.card R:ℝ)*(π j*γ j) by ring]
  have hR : 0<(Fintype.card R:ℝ) := by exact_mod_cast Fintype.card_pos
  by_contra! hn
  have hx := mul_lt_mul_of_pos_left hn hR
  nlinarith only [hsum,hc,hx]

theorem cap_price_affine (t T : ℝ) :
    (∑ j,price t j*cap T j)=(∑ j,price t j*cap t j)+(T-t)*(price t 0/2+price t 2) := by
  norm_num [Fin.sum_univ_three,cap]
  ring

theorem family_actual_lower (t T : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1)
    (b : R → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ a i j,0≤b a i j)
    (hcap : ∀ j,(∑ a,localMass cost (b a) j)≤(Fintype.card R:ℝ)*cap T j)
    (H : ∀ a p q' ,prob p → prob q' → rowProbability T (b a) p q') :
    t≤T := by
  obtain ⟨hd,hr,_,_,_,_,_,_,_,_⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; exact div_pos (hd i) (by norm_num)
  have hπ (j : Fin 3) : 0≤price t j := by unfold price; positivity [hr j,hh j]
  have hbound := family_price_bound T b (L0 t) (N0 t) (cap T) (price t) hb hπ hcap
    (N0_price_dom t htl htu) (fun a=>product_energy_actual t T htl htu (b a) (H a))
  rw [L0_sum t hrt,N0_trace t htl htu,cap_price_affine t T] at hbound
  have hroot := root_price_identity t htl htu hrt
  have hz : 0<Z t := by unfold Z; exact Finset.sum_pos (fun j _=>div_pos (hr j) (hh j)) Finset.univ_nonempty
  by_contra! hbad
  have he := mul_neg_of_neg_of_pos (sub_neg.mpr hbad) hz
  have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad.le)
    (show 0≤price t 0/2+price t 2 by positivity [hπ 0,hπ 2])
  nlinarith only [hbound,hroot,he,hp]

theorem family_ppt_gap (t T : ℝ) (htl : lo≤t) (htu : t≤hi) (hrt : ∑ i,r t i=1)
    (b : R → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ a i j,0≤b a i j)
    (hcap : ∀ j,(∑ a,localMass cost (b a) j)≤(Fintype.card R:ℝ)*cap T j)
    (H : ∀ a,pptRowGate T (b a)) :
    (1/20000000:ℝ)<T-t := by
  obtain ⟨hd,hr,_,_,_,_,_,_,hDelta,htrace⟩ := literal_numerics t htl htu
  have hh (i : Fin 3) : 0<h t i := by unfold h; exact div_pos (hd i) (by norm_num)
  have hπ (j : Fin 3) : 0≤price t j := by unfold price; positivity [hr j,hh j]
  have htT := family_actual_lower t T htl htu hrt b hb hcap (fun a=>ppt_implies_actual_gate T (b a) (H a))
  have hbound := family_price_bound T b (L0 t) (Nt t) (cap T) (price t) hb hπ hcap
    (Nt_price_dom t htl htu) (fun a=>H a _ _ (Nt_ppt t htl htu))
  rw [L0_sum t hrt,Nt_trace t htl htu,cap_price_affine t T] at hbound
  have hroot := root_price_identity t htl htu hrt
  have hcoef : Z t-Delta t+price t 0/2+price t 2≤3/2 := by
    unfold totalTrace at htrace
    linarith
  have hh' := mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr htT)
  have hineq : t*Delta t≤(T-t)*(Z t-Delta t+price t 0/2+price t 2) := by
    nlinarith only [hbound,hroot]
  have ht : (19:ℝ)/20≤t := by norm_num [lo] at htl; linarith
  have hlow : (19/20:ℝ)*(9/100000000)<t*Delta t := by
    have h := mul_lt_mul_of_pos_left hDelta (show 0<t by linarith)
    have h' := mul_le_mul_of_nonneg_right ht (show 0≤(9:ℝ)/100000000 by norm_num)
    linarith
  nlinarith only [hh',hineq,hlow]

theorem scalable_mixed_root_with_gap :
    ∃ t : ℝ,lo≤t ∧ t≤hi ∧ (∑ i,r t i)=1 ∧
      (∀ i j,0≤B t i j) ∧ (∀ j,localMass cost (B t) j=cap t j) ∧
      (∀ p q' : Fin 3 → ℝ,prob p → prob q' → rowProbability t (B t) p q') ∧
      (∀ T (bs : R → Fin 3 → Fin 3 → ℝ), (∀ a i j,0≤bs a i j) →
        (∀ j,(∑ a,localMass cost (bs a) j)≤(Fintype.card R:ℝ)*cap T j) →
        (∀ a p q',prob p → prob q' → rowProbability T (bs a) p q') → t≤T) ∧
      (∀ T (bs : R → Fin 3 → Fin 3 → ℝ), (∀ a i j,0≤bs a i j) →
        (∀ j,(∑ a,localMass cost (bs a) j)≤(Fintype.card R:ℝ)*cap T j) →
        (∀ a,pptRowGate T (bs a)) → (1/20000000:ℝ)<T-t) := by
  obtain ⟨t,htl,htu,hrt⟩ := root_exists
  exact ⟨t,htl,htu,hrt,actual_B_nonnegative t htl htu,actual_B_caps t htl htu,
    actual_B_gate t htl htu hrt,fun T bs hb hc H=>family_actual_lower t T htl htu hrt bs hb hc H,
    fun T bs hb hc H=>family_ppt_gap t T htl htu hrt bs hb hc H⟩

end Family
end Literal
end
end D5.S3.Quantum.Recovery.Projection.GlobalSpectralMixedRoot
