/- GID: D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual
   mirror-E: none(waiver:actual-heterogeneous-shared-row-adversary-dual)
   anchors: [mathlib/module/Mathlib.Topology.Sion, mathlib/module/Mathlib.Analysis.Convex.Caratheodory]
   utility: none
   digest: Complete finite-adversary dual of the actual shared-private residual row cone. -/
import D5.S3.Quantum.Recovery.Projection.ReferenceRiskGrowth
import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

open Set
open scoped BigOperators
namespace D5.S3.Quantum.Recovery.Projection.SharedPrivateAdversaryDual
open IncidenceRecoveryCone
noncomputable section
set_option autoImplicit false

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- Physical shared residual budget after every private unit row
and the shared own singleton receive the necessary mass s. -/
def residual (d : I  →  ℕ) (s : ℝ) (i : I) : ℝ :=
  1-((d i:ℝ)+1)*s

def residualSet (d : I  →  ℕ) (s : ℝ) : Set (I  →  I  →  ℝ) :=
  {X | (∀ l i,0≤X l i) ∧ ∀ i,(∑ l,X l i)≤residual d s i}

def reserveKernel (s : ℝ) (X : I  →  I  →  ℝ) (l i : I) : ℝ :=
  (if l=i then s else 0)+X l i

abbrev Moment (I : Type*) := (I  →  I  →  ℝ) × ℝ

def fidelity (p q : I  →  ℝ) : ℝ :=
  (∑ i,Real.sqrt (p i*q i))^2

def pureMoment (p q : I  →  ℝ) : Moment I :=
  (fun l i=>q l*p i,fidelity p q)

def pureMoments (I : Type*) [Fintype I] : Set (Moment I) :=
  {v | ∃ p q : I  →  ℝ,prob p ∧ prob q ∧ v=pureMoment p q}

def moments (I : Type*) [Fintype I] : Set (Moment I) :=
  convexHull ℝ (pureMoments I)

def diagonalMoment (v : Moment I) : ℝ := ∑ i,v.1 i i

def columnMax (v : Moment I) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun l=>v.1 l i)

def loss (s : ℝ) (X : I  →  I  →  ℝ) (v : Moment I) : ℝ :=
  v.2-(1-s)-s*diagonalMoment v-∑ l,∑ i,X l i*v.1 l i

/-- The explicit decoder-free moment inequality for success s. -/
def dualTest (d : I  →  ℕ) (s : ℝ) (v : Moment I) : Prop :=
  s*(1-diagonalMoment v+∑ i,((d i:ℝ)+1)*columnMax v i)≤
    1-v.2+∑ i,columnMax v i

private theorem residual_nonempty (d : I  →  ℕ) (s : ℝ)
    (h : ∀ i,0≤residual d s i) : (residualSet d s).Nonempty := by
  refine ⟨0,?_⟩
  exact ⟨fun _ _=>le_rfl,fun i=>by simpa using h i⟩

private theorem residual_compact (d : I  →  ℕ) (s : ℝ) :
    IsCompact (residualSet d s) := by
  have hclosed : IsClosed {X : I  →  I  →  ℝ | ∀ i,(∑ l,X l i)≤residual d s i} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun i=>isClosed_le (by fun_prop) continuous_const
  have hi := (isCompact_Icc : IsCompact
    (Set.Icc (fun _ _ : I=>(0:ℝ)) (fun _ i : I=>residual d s i)))
  convert hi.inter_right hclosed using 1
  ext X
  constructor
  · rintro ⟨hn,hb⟩
    refine ⟨⟨hn,?_⟩,hb⟩
    intro l i
    exact (Finset.single_le_sum (fun k _=>hn k i) (Finset.mem_univ l)).trans (hb i)
  · rintro ⟨⟨hn,_⟩,hb⟩
    exact ⟨hn,hb⟩

private theorem residual_convex (d : I  →  ℕ) (s : ℝ) :
    Convex ℝ (residualSet d s) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨?_,?_⟩
  · intro l i
    change 0≤a*X l i+b*Y l i
    exact add_nonneg (mul_nonneg ha (hX.1 l i)) (mul_nonneg hb (hY.1 l i))
  · intro i
    change (∑ l,(a*X l i+b*Y l i))≤_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
    calc
      _≤a*residual d s i+b*residual d s i :=
        add_le_add (mul_le_mul_of_nonneg_left (hX.2 i) ha)
          (mul_le_mul_of_nonneg_left (hY.2 i) hb)
      _=residual d s i := by rw [←add_mul,hab,one_mul]

private theorem loss_affine_X (s : ℝ) (v : Moment I)
    (X Y : I  →  I  →  ℝ) (a b : ℝ) (hab : a+b=1) :
    loss s (a•X+b•Y) v=a*loss s X v+b*loss s Y v := by
  unfold loss
  have hh : (∑ l,∑ i,(a*X l i+b*Y l i)*v.1 l i)=
      a*(∑ l,∑ i,X l i*v.1 l i)+b*(∑ l,∑ i,Y l i*v.1 l i) := by
    simp_rw [add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  change v.2-(1-s)-s*diagonalMoment v-(∑ l,∑ i,(a*X l i+b*Y l i)*v.1 l i)=_
  rw [hh]
  linear_combination -(v.2-(1-s)-s*diagonalMoment v)*hab

private theorem loss_affine_v (s : ℝ) (X : I  →  I  →  ℝ)
    (v w : Moment I) (a b : ℝ) (hab : a+b=1) :
    loss s X (a•v+b•w)=a*loss s X v+b*loss s X w := by
  unfold loss diagonalMoment
  have hh : (∑ l,∑ i,X l i*(a*v.1 l i+b*w.1 l i))=
      a*(∑ l,∑ i,X l i*v.1 l i)+b*(∑ l,∑ i,X l i*w.1 l i) := by
    simp only [mul_add,Finset.sum_add_distrib]
    congr 1
    · simp_rw [show ∀ l i, X l i*(a*v.1 l i)=a*(X l i*v.1 l i) from fun l i=>by ring,
        ←Finset.mul_sum]
    · simp_rw [show ∀ l i, X l i*(b*w.1 l i)=b*(X l i*w.1 l i) from fun l i=>by ring,
        ←Finset.mul_sum]
  change a*v.2+b*w.2-(1-s)-s*(∑ i,(a*v.1 i i+b*w.1 i i))-
    (∑ l,∑ i,X l i*(a*v.1 l i+b*w.1 l i))=_
  rw [hh,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  linear_combination (1-s)*hab

private theorem moments_nonneg (v : Moment I) (hv : v∈moments I) (l i : I) :
    0≤v.1 l i := by
  have hs : pureMoments I⊆{v : Moment I | 0≤v.1 l i} := by
    rintro v ⟨p,q,hp,hq,rfl⟩
    exact mul_nonneg (hq.1 l) (hp.1 i)
  have hc : Convex ℝ {v : Moment I | 0≤v.1 l i} := by
    intro x hx y hy a b ha hb _
    change 0≤a*x.1 l i+b*y.1 l i
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  exact convexHull_min hs hc hv

private theorem column_le (v : Moment I) (l i : I) :
    v.1 l i≤columnMax v i :=
  Finset.le_sup' (fun k=>v.1 k i) (Finset.mem_univ l)

theorem dualTest_iff (d : I  →  ℕ) (s : ℝ) (v : Moment I) :
    dualTest d s v ↔
      v.2≤1-s+s*diagonalMoment v+∑ i,residual d s i*columnMax v i := by
  unfold dualTest residual
  have hh : (∑ i,(1-((d i:ℝ)+1)*s)*columnMax v i)=
      (∑ i,columnMax v i)-s*(∑ i,((d i:ℝ)+1)*columnMax v i) := by
    simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hh]
  constructor <;> intro h <;> linarith only [h]

private theorem exact_column_max (d : I  →  ℕ) (s : ℝ) (v : Moment I)
    (h : ∀ i,0≤residual d s i) :
    (∃ X∈residualSet d s,
      (∑ l,∑ i,X l i*v.1 l i)=∑ i,residual d s i*columnMax v i) := by
  classical
  have hchoose (i : I) : ∃ l : I,columnMax v i=v.1 l i := by
    obtain ⟨l,_,hl⟩:=Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun l=>v.1 l i)
    exact ⟨l,hl⟩
  choose pick hpick using hchoose
  let X (l i : I) : ℝ := if l=pick i then residual d s i else 0
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · intro l i
    dsimp [X]
    split <;> first | exact h i | exact le_rfl
  · intro i
    simp [X]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [X,hpick i]

private theorem column_bound (d : I  →  ℕ) (s : ℝ) (v : Moment I)
    (hv : v∈moments I) (X : I  →  I  →  ℝ) (hX : X∈residualSet d s) :
    (∑ l,∑ i,X l i*v.1 l i)≤∑ i,residual d s i*columnMax v i := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  calc
    _≤∑ l,X l i*columnMax v i :=
      Finset.sum_le_sum (fun l _=>mul_le_mul_of_nonneg_left (column_le v l i) (hX.1 l i))
    _=(∑ l,X l i)*columnMax v i := (Finset.sum_mul _ _ _).symm
    _≤_ := mul_le_mul_of_nonneg_right (hX.2 i)
      ((moments_nonneg v hv i i).trans (column_le v i i))

private theorem pure_loss_iff (s : ℝ) (X : I  →  I  →  ℝ) (p q : I  →  ℝ) :
    loss s X (pureMoment p q)≤0 ↔
      rowProbability (1-s) (reserveKernel s X) p q := by
  unfold loss diagonalMoment pureMoment fidelity rowProbability reserveKernel
  have hh : (∑ l,∑ i,((if l=i then s else 0)+X l i)*p i*q l)=
      s*(∑ i,q i*p i)+(∑ l,∑ i,X l i*(q l*p i)) := by
    have hsplit (l i : I) : ((if l=i then s else 0)+X l i)*p i*q l =
        (if l=i then s*p i*q l else 0)+X l i*(q l*p i) := by
      by_cases h : l=i <;> simp [h] <;> ring
    simp_rw [hsplit,Finset.sum_add_distrib]
    have he : (∑ l,∑ i,if l=i then s*p i*q l else 0)=s*(∑ i,q i*p i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_eq_single l]
      · simp <;> ring
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [he]
  rw [hh]
  constructor <;> intro h <;> linarith only [h]

/-- Complete finite-dimensional semi-infinite shared-row feasibility.
There is an actual nonnegative residual route meeting every full
probability row test iff every convex moment passes the explicit
decoder-free scalar dual. The converse uses compactness of the
physical residual columns and the pinned finite-subfamily Sion
theorem, not an assumed finite row discretization. -/
theorem actual_residual_route_iff_convex_dual (d : I  →  ℕ) (s : ℝ)
    (h : ∀ i,0≤residual d s i) :
    (∃ X∈residualSet d s,∀ p q,prob p  →  prob q  →  
      rowProbability (1-s) (reserveKernel s X) p q) ↔
      ∀ v∈moments I,dualTest d s v := by
  classical
  constructor
  · rintro ⟨X,hX,H⟩ v hv
    have hs : pureMoments I⊆{v : Moment I | loss s X v≤0} := by
      rintro y ⟨p,q,hp,hq,rfl⟩
      exact (pure_loss_iff s X p q).mpr (H p q hp hq)
    have hc : Convex ℝ {v : Moment I | loss s X v≤0} := by
      intro y hy z hz a b ha hb hab
      change loss s X (a•y+b•z)≤0
      rw [loss_affine_v s X y z a b hab]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hy)
        (mul_nonpos_of_nonneg_of_nonpos hb hz)
    have hl : loss s X v≤0 := convexHull_min hs hc hv
    have hb := column_bound d s v hv X hX
    apply (dualTest_iff d s v).mpr
    unfold loss at hl
    linarith only [hl,hb]
  · intro H
    by_contra hno
    let A:=residualSet d s
    let V:=moments I
    have hfy (v : Moment I) (_ : v∈V) :
        LowerSemicontinuousOn (fun X : I  →  I  →  ℝ=>loss s X v) A :=
      (show Continuous (fun X : I  →  I  →  ℝ=>loss s X v) from by unfold loss; fun_prop).continuousOn.lowerSemicontinuousOn
    have hfx (X : I  →  I  →  ℝ) (_ : X∈A) :
        UpperSemicontinuousOn (fun v : Moment I=>loss s X v) V :=
      (show Continuous (fun v : Moment I=>loss s X v) from by unfold loss diagonalMoment; fun_prop).continuousOn.upperSemicontinuousOn
    have hcV : Convex ℝ V := convex_convexHull ℝ _
    have hfy' (v : Moment I) (_ : v∈V) :
        QuasiconvexOn ℝ A (fun X=>loss s X v) := by
      apply ConvexOn.quasiconvexOn
      refine ⟨residual_convex d s,?_⟩
      intro X hX Y hY a b ha hb hab
      exact (loss_affine_X s v X Y a b hab).le
    have hfx' (X : I  →  I  →  ℝ) (_ : X∈A) :
        QuasiconcaveOn ℝ V (fun v=>loss s X v) := by
      apply ConcaveOn.quasiconcaveOn
      refine ⟨hcV,?_⟩
      intro v hv w hw a b ha hb hab
      exact (loss_affine_v s X v w a b hab).ge
    have hdisj : Disjoint A (⋂ v∈V,(fun X : I  →  I  →  ℝ=>loss s X v) ⁻¹' Iic 0) := by
      rw [Set.disjoint_left]
      intro X hX hh
      apply hno
      refine ⟨X,hX,?_⟩
      intro p q hp hq
      have hv : pureMoment p q∈V := subset_convexHull ℝ _ ⟨p,q,hp,hq,rfl⟩
      apply (pure_loss_iff s X p q).mp
      exact Set.mem_iInter.mp (Set.mem_iInter.mp hh (pureMoment p q)) hv
    obtain ⟨u,hu⟩ :=
      (LowerSemicontinuousOn.disjoint_biInter_preimage_Iic_iff_exists_finset
        (residual_compact d s) hfy).mp hdisj
    have hs (X : I  →  I  →  ℝ) (hX : X∈A) :
        ∃ v∈Subtype.val '' (u : Set V),0<loss s X v := by
      obtain ⟨v,hv,hv'⟩:=hu X hX
      use v.val
      simp [hv,hv']
    obtain ⟨v,hv,hall⟩:=Sion.exists_lt_iInf_of_lt_iInf_of_finite
      (residual_nonempty d s h) (residual_compact d s) hfy hfy' hcV hfx hfx'
      (residual_convex d s) (t:=0) (toFinite _) (Subtype.coe_image_subset V ↑u) hs
    obtain ⟨X,hX,hXeq⟩:=exact_column_max d s v h
    have hh := hall X hX
    have hd := (dualTest_iff d s v).mp (H v hv)
    unfold loss at hh
    rw [hXeq] at hh
    linarith only [hh,hd]

private def momentMass : Moment I →ₗ[ℝ] ℝ where
  toFun v := ∑ l,∑ i,v.1 l i
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [smul_eq_mul,←Finset.mul_sum]

private theorem pureMass (v : Moment I) (hv : v∈pureMoments I) :
    momentMass v=1 := by
  rcases hv with ⟨p,q,hp,hq,rfl⟩
  change (∑ l,∑ i,q l*p i)=1
  simp_rw [←Finset.mul_sum,hp.2,mul_one,hq.2]

private theorem massKer_dim :
    Module.finrank ℝ (momentMass (I:=I)).ker=Fintype.card I^2 := by
  classical
  let i : I:=Classical.choice ‹Nonempty I›
  have hsurj : Function.Surjective (momentMass (I:=I)) := by
    intro x
    refine ⟨(fun l j=>if l=i ∧ j=i then x else 0,0),?_⟩
    change (∑ l,∑ j,if l=i ∧ j=i then x else 0)=x
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  have hr := LinearMap.finrank_range_add_finrank_ker (momentMass (I:=I))
  have hdim : Module.finrank ℝ (Moment I)=Fintype.card I^2+1 := by
    simp [Moment,Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi,Module.finrank_self,pow_two]
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,hdim] at hr
  omega

/-- Every dual adversarial moment has a normalized nonnegative
witness on at most m²+1 actual pairs. The affine mass hyperplane
removes one coordinate from the ambient Carathéodory bound. -/
theorem actual_finite_adversary_compression (v : Moment I) (hv : v∈moments I) :
    ∃ S : Finset (Moment I),∃ a : Moment I  →  ℝ,
      (↑S : Set (Moment I))⊆pureMoments I ∧ S.card≤Fintype.card I^2+1 ∧
      (∀ u∈S,0≤a u) ∧ (∑ u∈S,a u)=1 ∧
      ∑ u∈S,a u•u=v := by
  classical
  change v∈convexHull ℝ (pureMoments I) at hv
  let S := Caratheodory.minCardFinsetOfMemConvexHull hv
  have hsub : (↑S : Set (Moment I))⊆pureMoments I :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hv
  have hm : v∈convexHull ℝ (↑S : Set (Moment I)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hv
  have hind : AffineIndependent ℝ ((↑) : S  →  Moment I) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hv
  have hn : S.Nonempty := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hv
  obtain ⟨u,hu⟩:=hn
  let u0 : S:=⟨u,hu⟩
  have hspan : vectorSpan ℝ (Set.range ((↑) : S  →  Moment I))≤(momentMass (I:=I)).ker := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ _ u0]
    apply Submodule.span_le.mpr
    rintro x ⟨z,rfl⟩
    change ((z:Moment I)-(u0:Moment I)) ∈ (momentMass (I:=I)).ker
    rw [LinearMap.mem_ker]
    rw [map_sub,pureMass _ (hsub z.2),pureMass _ (hsub u0.2),sub_self]
  have hcard : S.card≤Fintype.card I^2+1 := by
    calc
      S.card=Fintype.card S := by simp
      _≤Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : S  →  Moment I)))+1 :=
        hind.card_le_finrank_succ
      _≤Module.finrank ℝ (momentMass (I:=I)).ker+1 :=
        Nat.add_le_add_right (Submodule.finrank_mono hspan) 1
      _=_ := by rw [massKer_dim]
  simp only [Finset.convexHull_eq,Set.mem_ofPred_eq] at hm
  obtain ⟨a,ha,hs,he⟩:=hm
  rw [S.centerMass_eq_of_sum_1 id hs] at he
  exact ⟨S,a,hsub,hcard,ha,hs,by simpa only [id_eq] using he⟩

/-- Full finite adversary test for the actual shared residual cone.
Only mixtures with the affine Carathéodory cardinal bound are
needed; no finite approximation to either probability simplex is
made. -/
private theorem actual_residual_route_iff_finite_dual (d : I  →  ℕ) (s : ℝ)
    (h : ∀ i,0≤residual d s i) :
    (∃ X∈residualSet d s,∀ p q,prob p  →  prob q  →  
      rowProbability (1-s) (reserveKernel s X) p q) ↔
      ∀ (S : Finset (Moment I)) (a : Moment I  →  ℝ),
        (↑S : Set (Moment I))⊆pureMoments I  →  S.card≤Fintype.card I^2+1  →  
        (∀ u∈S,0≤a u)  →  (∑ u∈S,a u)=1  →  
        dualTest d s (∑ u∈S,a u•u) := by
  rw [actual_residual_route_iff_convex_dual d s h]
  constructor
  · intro H S a hsub _ ha hs
    apply H
    have hpos : 0<∑ u∈S,a u := by rw [hs]; norm_num
    have hc : S.centerMass a id ∈ convexHull ℝ (pureMoments I) :=
      Finset.centerMass_mem_convexHull S ha hpos (fun u hu=>hsub hu)
    rw [S.centerMass_eq_of_sum_1 id hs] at hc
    change (∑ u∈S,a u•u)∈convexHull ℝ (pureMoments I)
    simpa only [id_eq] using hc
  · intro H v hv
    obtain ⟨S,a,hsub,hcard,ha,hs,he⟩:=actual_finite_adversary_compression v hv
    rw [←he]
    exact H S a hsub hcard ha hs

/-- Literal shared-column cone induced by the private singleton
allocation. No symmetry or support restriction appears in the
shared probability tests. -/
def actualSharedCone (d : I → ℕ) (s : ℝ) (B : I → I → ℝ) : Prop :=
  (∀ l i,0≤B l i) ∧ (∀ i,s≤B i i) ∧
  (∀ i,(∑ l,B l i)≤1-(d i:ℝ)*s) ∧
  ∀ p q,prob p → prob q → rowProbability (1-s) B p q

/-- Exact all-route finite-adversary characterization of the actual
shared/private scalar cone, including the singleton success bound.
The physical private rows consume the displayed column budget;
the full operator-level reduction to this cone is the independent
written all-CPTP branching theorem. -/
theorem actual_shared_cone_iff_finite_dual (d : I → ℕ) (s : ℝ) (hs : 0≤s) :
    (∃ B,actualSharedCone d s B) ↔
      (∀ i,0≤residual d s i) ∧
      ∀ (S : Finset (Moment I)) (a : Moment I → ℝ),
        (↑S : Set (Moment I))⊆pureMoments I → S.card≤Fintype.card I^2+1 → 
        (∀ u∈S,0≤a u) → (∑ u∈S,a u)=1 → 
        dualTest d s (∑ u∈S,a u•u) := by
  constructor
  · rintro ⟨B,hB,hd,hb,H⟩
    have hr (i : I) : 0≤residual d s i := by
      have hi := (hd i).trans
        (Finset.single_le_sum (fun l _=>hB l i) (Finset.mem_univ i))
      unfold residual
      linarith only [hi,hb i]
    refine ⟨hr,(actual_residual_route_iff_finite_dual d s hr).mp ?_⟩
    let X (l i : I) := B l i-(if l=i then s else 0)
    refine ⟨X,⟨?_,?_⟩,?_⟩
    · intro l i
      dsimp [X]
      by_cases he : l=i
      · subst l
        simpa using sub_nonneg.mpr (hd i)
      · simpa [he] using hB l i
    · intro i
      change (∑ l, (B l i-(if l=i then s else 0)))≤_
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
      unfold residual
      linarith only [hb i]
    · have he : reserveKernel s X=B := by
        funext l i
        unfold reserveKernel X
        ring
      intro p q hp hq
      rw [he]
      exact H p q hp hq
  · rintro ⟨hr,H⟩
    obtain ⟨X,hX,hrows⟩:=(actual_residual_route_iff_finite_dual d s hr).mpr H
    refine ⟨reserveKernel s X,?_,?_,?_,hrows⟩
    · intro l i
      unfold reserveKernel
      exact add_nonneg (by split <;> first | exact hs | exact le_rfl) (hX.1 l i)
    · intro i
      simpa [reserveKernel] using (show s≤s+X i i from le_add_of_nonneg_right (hX.1 i i))
    · intro i
      simp only [reserveKernel,Finset.sum_add_distrib,
        Finset.sum_ite_eq',Finset.mem_univ,if_true]
      have hh := hX.2 i
      unfold residual at hh
      linarith only [hh]

#print axioms dualTest_iff
#print axioms actual_residual_route_iff_convex_dual
#print axioms actual_finite_adversary_compression
#print axioms actual_shared_cone_iff_finite_dual
end
end D5.S3.Quantum.Recovery.Projection.SharedPrivateAdversaryDual
