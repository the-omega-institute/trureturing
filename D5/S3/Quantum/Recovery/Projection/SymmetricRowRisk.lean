/- GID: D5/S3/Quantum/Recovery/Projection/SymmetricRowRisk
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/SymmetricRowRisk
   mirror-E: none(waiver:symmetric-row-risk)
   anchors: []
   utility: none
   digest: Exact symmetric-row recovery test through finite quadratic forms. -/
import D5.S3.Quantum.Recovery.Projection.IncidenceRecoveryCone
import D5.S3.Quantum.Semigroups.WuQuarticGraph
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace SymmetricRowRisk
noncomputable section
open IncidenceRecoveryCone
variable {I : Type*} [Fintype I]

def bilinear (B : I → I → ℝ) (p q : I → ℝ) : ℝ :=
  ∑ l,∑ i,B l i*p i*q l

def l1 (d : I → ℝ) : ℝ := ∑ i, |d i|

theorem bilinear_symm (B : I → I → ℝ) (hB : ∀ i j,B i j=B j i) (p q : I → ℝ) :
    bilinear B p q=bilinear B q p := by
  unfold bilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  rw [hB i l]
  ring

theorem bilinear_difference (B : I → I → ℝ) (hB : ∀ i j,B i j=B j i) (p q : I → ℝ) :
    bilinear B (fun i => p i-q i) (fun i => p i-q i) =
      bilinear B p p+bilinear B q q-2*bilinear B p q := by
  have h := bilinear_symm B hB p q
  have he (l i : I) : B l i*(p i-q i)*(p l-q l)=
      B l i*p i*p l+B l i*q i*q l-B l i*p i*q l-B l i*q i*p l := by ring
  unfold bilinear at *
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  linarith

/-- Centering the coefficient matrix at one half eliminates the constant
part on any zero-total difference. -/
theorem centered_zero_sum (B : I → I → ℝ) (d : I → ℝ) (hd : ∑ i,d i=0) :
    bilinear B d d=bilinear (fun l i => B l i-1/2) d d := by
  have he (l i : I) : B l i*d i*d l=(B l i-1/2)*d i*d l+(1/2)*d i*d l := by ring
  unfold bilinear
  simp_rw [he,Finset.sum_add_distrib]
  have hz (l : I) : (∑ i, (1/2:ℝ)*d i*d l)=0 := by
    rw [←Finset.sum_mul,←Finset.mul_sum,hd,mul_zero,zero_mul]
  simp_rw [hz]
  simp

theorem zero_sum_quadratic_upper (B : I → I → ℝ)
    (h0 : ∀ l i,0≤B l i) (h1 : ∀ l i,B l i≤1) (d : I → ℝ) (hd : ∑ i,d i=0) :
    bilinear B d d≤(l1 d)^2/2 := by
  rw [centered_zero_sum B d hd]
  have h (l i : I) : (B l i-1/2)*d i*d l≤(1/2)* |d i| * |d l| := by
    have hc : |B l i-1/2|≤1/2 := abs_le.mpr ⟨by linarith [h0 l i],by linarith [h1 l i]⟩
    calc
      _ ≤ |(B l i-1/2)*d i*d l| := le_abs_self _
      _ = |B l i-1/2| * |d i| * |d l| := by simp only [abs_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) (abs_nonneg _)
  unfold bilinear
  calc
    _ ≤ ∑ l,∑ i,(1/2:ℝ)* |d i| * |d l| := Finset.sum_le_sum (fun l _ => Finset.sum_le_sum (fun i _ => h l i))
    _ = (l1 d)^2/2 := by
      unfold l1
      have he (l : I) : (∑ i,(1/2:ℝ)* |d i| * |d l|)=(1/2)*(∑ i,|d i|)* |d l| := by
        rw [←Finset.sum_mul,←Finset.mul_sum]
      simp_rw [he]
      rw [←Finset.mul_sum]
      ring

/-- Squared classical fidelity and the squared total variation satisfy
their exact complementary inequality. -/
theorem fidelity_total_variation (p q : I → ℝ) (hp : prob p) (hq : prob q) :
    (∑ i,Real.sqrt (p i*q i))^2 +(l1 (fun i => p i-q i))^2/4≤1 := by
  let a : I → ℝ := fun i => |Real.sqrt (p i)-Real.sqrt (q i)|
  let b : I → ℝ := fun i => Real.sqrt (p i)+Real.sqrt (q i)
  let F : ℝ := ∑ i,Real.sqrt (p i*q i)
  have hsq (i : I) : Real.sqrt (p i)*Real.sqrt (q i)=Real.sqrt (p i*q i) := (Real.sqrt_mul (hp.1 i) _).symm
  have hab (i : I) : a i*b i=|p i-q i| := by
    have hb : 0≤b i := by unfold b; positivity
    rw [show a i=|Real.sqrt (p i)-Real.sqrt (q i)| by rfl,←abs_of_nonneg hb,←abs_mul]
    congr 1
    dsimp [b]
    nlinarith only [Real.sq_sqrt (hp.1 i),Real.sq_sqrt (hq.1 i)]
  have ha (i : I) : (a i)^2=p i+q i-2*Real.sqrt (p i*q i) := by
    dsimp [a]
    rw [sq_abs,←hsq]
    nlinarith only [Real.sq_sqrt (hp.1 i),Real.sq_sqrt (hq.1 i)]
  have hb (i : I) : (b i)^2=p i+q i+2*Real.sqrt (p i*q i) := by
    dsimp [b]
    rw [←hsq]
    nlinarith only [Real.sq_sqrt (hp.1 i),Real.sq_sqrt (hq.1 i)]
  have hA : ∑ i,(a i)^2=2-2*F := by
    simp_rw [ha,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,hq.2]
    unfold F
    ring
  have hB : ∑ i,(b i)^2=2+2*F := by
    simp_rw [hb,Finset.sum_add_distrib,←Finset.mul_sum,hp.2,hq.2]
    unfold F
    ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simp_rw [hab,hA,hB] at hc
  change (∑ i,|p i-q i|)^2≤(2-2*F)*(2+2*F) at hc
  unfold l1
  change F^2+(∑ i,|p i-q i|)^2/4≤1
  nlinarith only [hc]

/-- For a symmetric matrix with entries in the unit interval, every
two-probability test is equivalent to its diagonal quadratic tests. -/
theorem symmetric_row_iff_quadratic (t : ℝ) (B : I → I → ℝ)
    (hs : ∀ i j,B i j=B j i) (h0 : ∀ i j,0≤B i j) (h1 : ∀ i j,B i j≤1) :
    (∀ p q : I → ℝ,prob p → prob q → rowProbability t B p q) ↔
    (∀ p : I → ℝ,prob p → 1≤t+bilinear B p p) := by
  constructor
  · intro H p hp
    have h := H p p hp hp
    unfold rowProbability at h
    have he (i : I) : Real.sqrt (p i*p i)=p i := by rw [←sq,Real.sqrt_sq (hp.1 i)]
    simp_rw [he,hp.2] at h
    simpa [bilinear] using h
  · intro H p q hp hq
    have hh := fidelity_total_variation p q hp hq
    have hz : (∑ i,(p i-q i))=0 := by rw [Finset.sum_sub_distrib,hp.2,hq.2,sub_self]
    have hd := zero_sum_quadratic_upper B h0 h1 (fun i => p i-q i) hz
    rw [bilinear_difference B hs p q] at hd
    have hP := H p hp
    have hQ := H q hq
    unfold rowProbability
    change (∑ i,Real.sqrt (p i*q i))^2≤t+bilinear B p q
    linarith


namespace FiniteClique
open Finset
open D5.S3.Quantum.Semigroups

/-- H is the graph of distinct forbidden cross pairs, i.e. the
complement of the original clique graph. -/
def kernel (H : SimpleGraph I) (κ : ℝ) (l i : I) : ℝ := by
  classical
  exact if l=i ∨ H.Adj l i then κ else 0

/-- The physical row quadratic is exactly the existing Wu graph
objective with zero linear penalties. No support optimization is
reproved here. -/
theorem kernel_eq_wu_objective (H : SimpleGraph I) (κ : ℝ) (p : I → ℝ) :
    bilinear (kernel H κ) p p = WuQuarticGraph.objective H 0 κ p := by
  classical
  unfold bilinear WuQuarticGraph.objective
  simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  have hdiag : (∑ i : I,if i=l then p i^2 else 0)=p l^2 := by simp
  rw [←hdiag,←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : l=i
  · subst i
    simp [kernel,H.irrefl,pow_two] <;> ring
  · by_cases ha : H.Adj l i <;> simp [kernel,h,Ne.symm h,ha] <;> ring

/-- Exact shared-row threshold, composing the arbitrary two-probability
row theorem with the frozen Wu minimum on the forbidden-pair graph. -/
theorem clique_row_threshold [Nonempty I] (H : SimpleGraph I) (κ t : ℝ)
    (hκ : 0<κ) (hκ1 : κ≤1) :
    (∀ p q : I → ℝ,prob p → prob q → rowProbability t (kernel H κ) p q) ↔
      1-κ/(H.indepNum:ℝ)≤t := by
  classical
  have hsym (i j : I) : kernel H κ i j=kernel H κ j i := by
    by_cases h : i=j
    · subst j; rfl
    · by_cases ha : H.Adj i j
      · simp [kernel,h,Ne.symm h,ha,ha.symm]
      · have hn : ¬H.Adj j i := fun h' => ha h'.symm
        simp [kernel,h,Ne.symm h,ha,hn]
  have h0 (i j : I) : 0≤kernel H κ i j := by
    unfold kernel
    split <;> simp [hκ.le]
  have h1 (i j : I) : kernel H κ i j≤1 := by
    unfold kernel
    split <;> simp [hκ1]
  rw [symmetric_row_iff_quadratic t (kernel H κ) hsym h0 h1]
  obtain ⟨s,_,hw,he,hmin⟩ := WuQuarticGraph.unpenalized_minimum H hκ
  constructor
  · intro hyp
    have h := hyp (WuQuarticGraph.uniform s) (show prob (WuQuarticGraph.uniform s) from hw)
    rw [kernel_eq_wu_objective,he] at h
    linarith
  · intro hyp p hp
    have h : κ/(H.indepNum:ℝ) ≤ WuQuarticGraph.objective H 0 κ p :=
      hmin.2 ⟨p,(show p ∈ WuQuarticGraph.simplex I from hp),rfl⟩
    rw [kernel_eq_wu_objective]
    linarith

def nonneighbors (H : SimpleGraph I) (i : I) : Finset I := by
  classical
  exact univ.filter fun l => H.Adj l i

def routeWeight (H : SimpleGraph I) (k : ℝ) (l i : I) : ℝ := by
  classical
  exact if l=i then 1 else if H.Adj l i then k else 0

/-- Actual source route weight is one plus the reference dimension
times the number of forbidden cross pairs at that source. -/
theorem route_count (H : SimpleGraph I) (k : ℝ) (i : I) :
    (∑ l,routeWeight H k l i)=1+k*((nonneighbors H i).card:ℝ) := by
  classical
  have he (l : I) : routeWeight H k l i=(if l=i then 1 else 0)+(if H.Adj l i then k else 0) := by
    by_cases h : l=i
    · subst l; simp [routeWeight,H.irrefl]
    · by_cases ha : H.Adj l i <;> simp [routeWeight,h,ha]
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ i),←Finset.sum_filter]
  change 1+(∑ _l∈nonneighbors H i,k)=_
  simp [mul_comm]

def sharedRoute (H : SimpleGraph I) (k D : ℝ) (l i : I) : ℝ :=
  routeWeight H k l i/(2*D)

def privateRoute (H : SimpleGraph I) (k D : ℝ) (i : I) : ℝ :=
  1-∑ l,sharedRoute H k D l i

def effective (H : SimpleGraph I) (k D : ℝ) (l i : I) : ℝ := by
  classical
  exact if l=i then sharedRoute H k D l i else sharedRoute H k D l i/k

omit [Fintype I] in
/-- Actual identity/depolarization scalar route factors realize the
Wu row coefficient kernel for every positive reference dimension. -/
theorem effective_kernel (H : SimpleGraph I) (k D : ℝ) (hk : 0<k) :
    effective H k D=kernel H (1/(2*D)) := by
  classical
  funext l i
  by_cases he : l=i
  · subst i
    simp [effective,sharedRoute,routeWeight,kernel]
  · by_cases ha : H.Adj l i
    · simp [effective,sharedRoute,routeWeight,kernel,he,ha]
      field_simp [hk.ne']
    · simp [effective,sharedRoute,routeWeight,kernel,he,ha]

theorem private_route_half (H : SimpleGraph I) (k D : ℝ) (hk : 0≤k) (hD : 0<D)
    (hbudget : ∀ i,1+k*((nonneighbors H i).card:ℝ)≤D) :
    (∀ i l,0≤sharedRoute H k D l i) ∧
    (∀ i,1/2≤privateRoute H k D i) ∧
    (∀ i,(∑ l,sharedRoute H k D l i)+privateRoute H k D i=1) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i l
    unfold sharedRoute
    apply div_nonneg _ (by positivity)
    by_cases h : l=i
    · simp [routeWeight,h]
    · by_cases ha : H.Adj l i <;> simp [routeWeight,h,ha,hk]
  · intro i
    unfold privateRoute sharedRoute
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,←div_eq_mul_inv,route_count]
    have hh : (1+k*((nonneighbors H i).card:ℝ))/(2*D)≤(1/2:ℝ) :=
      (div_le_iff₀ (show 0<2*D by positivity)).2 (by linarith [hbudget i])
    simp only [div_eq_mul_inv] at hh
    linarith
  · intro i
    unfold privateRoute
    ring

/-- Exact worst-error threshold for the shared and all private
singleton rows. Nonempty H has a positive independence number. -/
theorem physical_clique_threshold [Nonempty I] (H : SimpleGraph I)
    (k D t : ℝ) (hk : 1≤k) (hD : 1≤D)
    (hbudget : ∀ i,1+k*((nonneighbors H i).card:ℝ)≤D) :
    ((∀ p q : I → ℝ,prob p → prob q → rowProbability t (effective H k D) p q) ∧
      (∀ i,1≤t+privateRoute H k D i)) ↔ 1-1/(2*D*(H.indepNum:ℝ))≤t := by
  have hk' : 0<k := by linarith
  have hD' : 0<D := by linarith
  rw [effective_kernel H k D hk']
  have hκ : 0<1/(2*D) := by positivity
  have hκ1 : 1/(2*D)≤1 := (div_le_one (by positivity)).2 (by linarith)
  rw [clique_row_threshold H (1/(2*D)) t hκ hκ1,div_div]
  constructor
  · exact And.left
  · intro ht
    refine ⟨ht,?_⟩
    have hn : H.indepNum≠0 := by simpa using SimpleGraph.cliqueNum_ne_zero_of_finite Hᶜ
    have hω : 0<H.indepNum := Nat.pos_of_ne_zero hn
    have hωR : (1:ℝ)≤H.indepNum := by exact_mod_cast hω
    have hωpos : 0<(H.indepNum:ℝ) := by positivity
    have hhalf : (1:ℝ)/(2*D*(H.indepNum:ℝ))≤1/2 := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith only [hD,hωR,mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hωR)]
    have hh := (private_route_half H k D (by linarith) hD' hbudget).2.1
    intro i
    linarith [hh i]

/-- The prescribed maximum shared route weight is attained by an
actual source. -/
theorem exists_max_route_weight [Nonempty I] (H : SimpleGraph I) (k : ℕ) :
    ∃ D : ℕ, 0<D ∧ (∀ i,1+k*(nonneighbors H i).card≤D) ∧
      ∃ i, D=1+k*(nonneighbors H i).card := by
  classical
  let weights := (univ : Finset I).image fun i => 1+k*(nonneighbors H i).card
  obtain ⟨i⟩ := ‹Nonempty I›
  have hw : 1+k*(nonneighbors H i).card∈weights := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  let D := weights.max' ⟨_,hw⟩
  have hM : D∈weights := Finset.max'_mem weights _
  have hge : 1+k*(nonneighbors H i).card≤D := Finset.le_max' weights _ hw
  have hD : 0<D := lt_of_lt_of_le (by positivity) hge
  refine ⟨D,hD,?_,?_⟩
  · intro j
    exact Finset.le_max' weights _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hM
    exact ⟨j,hj.symm⟩

/-- For every finite nonempty forbidden-pair graph and positive
integer reference dimension, actual attained budgets and the frozen
Wu optimum give the full exact scalar row threshold. The original
clique graph is Hᶜ, so its clique number is exactly H.indepNum. -/
theorem graph_decoder_exact [Nonempty I] (H : SimpleGraph I) (k : ℕ) (hk : 0<k) :
    ∃ D : ℕ, 0<D ∧
      (∀ i,1+k*(nonneighbors H i).card≤D) ∧
      (∃ i,D=1+k*(nonneighbors H i).card) ∧
      (∀ i l,0≤sharedRoute H (k:ℝ) (D:ℝ) l i) ∧
      (∀ i,1/2≤privateRoute H (k:ℝ) (D:ℝ) i) ∧
      (∀ i,(∑ l,sharedRoute H (k:ℝ) (D:ℝ) l i)+privateRoute H (k:ℝ) (D:ℝ) i=1) ∧
      ∀ t : ℝ, ((∀ p q : I → ℝ,prob p → prob q → rowProbability t (effective H (k:ℝ) (D:ℝ)) p q) ∧
        (∀ i,1≤t+privateRoute H (k:ℝ) (D:ℝ) i)) ↔ 1-1/(2*(D:ℝ)*((Hᶜ).cliqueNum:ℝ))≤t := by
  obtain ⟨D,hD,hbudget,hDatt⟩ := exists_max_route_weight H k
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hDR : (1:ℝ)≤D := by exact_mod_cast hD
  have hbudgetR (i : I) : 1+(k:ℝ)*((nonneighbors H i).card:ℝ)≤(D:ℝ) := by exact_mod_cast hbudget i
  obtain ⟨ha,hprivate,hbudgetEq⟩ := private_route_half H (k:ℝ) (D:ℝ) (by positivity) (by positivity) hbudgetR
  refine ⟨D,hD,hbudget,hDatt,ha,hprivate,hbudgetEq,?_⟩
  intro t
  simpa only [SimpleGraph.cliqueNum_compl] using
    physical_clique_threshold H (k:ℝ) (D:ℝ) t hkR hDR hbudgetR

end FiniteClique
end
end SymmetricRowRisk
#print axioms SymmetricRowRisk.bilinear_symm
#print axioms SymmetricRowRisk.bilinear_difference
#print axioms SymmetricRowRisk.centered_zero_sum
#print axioms SymmetricRowRisk.zero_sum_quadratic_upper
#print axioms SymmetricRowRisk.fidelity_total_variation
#print axioms SymmetricRowRisk.symmetric_row_iff_quadratic
#print axioms SymmetricRowRisk.FiniteClique.kernel_eq_wu_objective
#print axioms SymmetricRowRisk.FiniteClique.clique_row_threshold
#print axioms SymmetricRowRisk.FiniteClique.route_count
#print axioms SymmetricRowRisk.FiniteClique.effective_kernel
#print axioms SymmetricRowRisk.FiniteClique.private_route_half
#print axioms SymmetricRowRisk.FiniteClique.physical_clique_threshold
#print axioms SymmetricRowRisk.FiniteClique.exists_max_route_weight
#print axioms SymmetricRowRisk.FiniteClique.graph_decoder_exact
