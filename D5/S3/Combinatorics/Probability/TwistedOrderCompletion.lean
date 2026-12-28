/- GID: D5/S3/Combinatorics/Probability/TwistedOrderCompletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/TwistedOrderCompletion
   mirror-E: none(waiver:finite-group-twisted-order-observation)
   anchors: []
   utility: none
   digest: Integral commuting-wedge quotient, genuine twisted group, and universal both-order observation quotient factorization. -/
import D5.S3.Combinatorics.Probability.GlobalOrderDefect
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.TwistedOrderCompletion

open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.GlobalOrderDefect
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def leftRelation (x y z : G) : G × G → ℤ :=
  delta (x*y,z) - delta (x,z) - delta (y,z)
def rightRelation (x y z : G) : G × G → ℤ :=
  delta (x,y*z) - delta (x,y) - delta (x,z)

def wedgeGenerators : Set (G × G → ℤ) :=
  {r | (∃ x y z, r = leftRelation x y z) ∨
       (∃ x y z, r = rightRelation x y z) ∨
       (∃ x y : G, Commute x y ∧ r = delta (x,y))}

def wedgeSubgroup : AddSubgroup (G × G → ℤ) :=
  AddSubgroup.closure wedgeGenerators

abbrev OrderWedge (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  (G × G → ℤ) ⧸ wedgeSubgroup

def wedgeMap : (G × G → ℤ) →+ OrderWedge G := QuotientAddGroup.mk' wedgeSubgroup

def wedge (x y : G) : OrderWedge G := wedgeMap (delta (x,y))

theorem wedgeMap_gen_zero (r : G × G → ℤ) (h : r ∈ wedgeGenerators) :
    wedgeMap r = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact AddSubgroup.subset_closure h

theorem wedge_mul_left (x y z : G) :
    wedge (x*y) z = wedge x z+wedge y z := by
  have h := wedgeMap_gen_zero (leftRelation x y z) (Or.inl ⟨x,y,z,rfl⟩)
  unfold wedge
  simp only [leftRelation,map_sub] at h
  apply sub_eq_zero.mp
  calc
    _ = wedgeMap (delta (x*y,z))-wedgeMap (delta (x,z))-wedgeMap (delta (y,z)) := by abel
    _ = 0 := h

theorem wedge_mul_right (x y z : G) :
    wedge x (y*z) = wedge x y+wedge x z := by
  have h := wedgeMap_gen_zero (rightRelation x y z) (Or.inr (Or.inl ⟨x,y,z,rfl⟩))
  unfold wedge
  simp only [rightRelation,map_sub] at h
  apply sub_eq_zero.mp
  calc
    _ = wedgeMap (delta (x,y*z))-wedgeMap (delta (x,y))-wedgeMap (delta (x,z)) := by abel
    _ = 0 := h

theorem wedge_commute (x y : G) (h : Commute x y) : wedge x y = 0 :=
  wedgeMap_gen_zero _ (Or.inr (Or.inr ⟨x,y,h,rfl⟩))

@[simp] theorem wedge_one_left (x : G) : wedge 1 x = 0 :=
  wedge_commute 1 x (by exact Commute.one_left x)
@[simp] theorem wedge_one_right (x : G) : wedge x 1 = 0 :=
  wedge_commute x 1 (by exact Commute.one_right x)
@[simp] theorem wedge_self (x : G) : wedge x x = 0 :=
  wedge_commute x x (Commute.refl x)

theorem wedge_inv_left (x y : G) : wedge x⁻¹ y = -wedge x y := by
  have h := wedge_mul_left x⁻¹ x y
  rw [inv_mul_cancel,wedge_one_left] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem wedge_inv_right (x y : G) : wedge x y⁻¹ = -wedge x y := by
  have h := wedge_mul_right x y⁻¹ y
  rw [inv_mul_cancel,wedge_one_right] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem wedge_skew (x y : G) : wedge y x = -wedge x y := by
  have h := wedge_self (x*y)
  rw [wedge_mul_left,wedge_mul_right,wedge_mul_right,wedge_self,wedge_self] at h
  simp only [zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem wedge_conj_left (a x y : G) : wedge (a⁻¹*x*a) y = wedge x y := by
  rw [wedge_mul_left,wedge_mul_left,wedge_inv_left]
  abel

theorem wedge_conj_right (a x y : G) : wedge x (a⁻¹*y*a) = wedge x y := by
  rw [wedge_mul_right,wedge_mul_right,wedge_inv_right]
  abel

/-- The actual normalized defect sends each formal wedge to the paired observation quotient. -/
def actualWedgeMoment : (G × G → ℤ) →+ PairedQuotient G where
  toFun w := ∑ p : G × G, w p • defect universalU p.1 p.2
  map_zero' := by simp
  map_add' a b := by simp [add_zsmul,Finset.sum_add_distrib]

theorem actualWedgeMoment_delta (x y : G) :
    actualWedgeMoment (delta (x,y)) = defect universalU x y := by
  classical
  change (∑ p : G × G, (if p = (x,y) then (1:ℤ) else 0) • defect universalU p.1 p.2) = _
  simp [ite_smul]

theorem wedgeSubgroup_le_actual_kernel :
    wedgeSubgroup ≤ (actualWedgeMoment (G:=G)).ker := by
  rw [wedgeSubgroup,AddSubgroup.closure_le]
  intro r hr
  rcases hr with ⟨x,y,z,rfl⟩ | ⟨x,y,z,rfl⟩ | ⟨x,y,h,rfl⟩
  · change actualWedgeMoment (leftRelation x y z) = 0
    simp only [leftRelation,map_sub,actualWedgeMoment_delta,defect_left_mul actual_order_relation]
    abel
  · change actualWedgeMoment (rightRelation x y z) = 0
    simp only [rightRelation,map_sub,actualWedgeMoment_delta,defect_right_mul actual_order_relation]
    abel
  · change actualWedgeMoment (delta (x,y)) = 0
    rw [actualWedgeMoment_delta]
    exact defect_commute actual_order_relation x y h

def actualWedgeLift : OrderWedge G →+ PairedQuotient G :=
  QuotientAddGroup.lift _ actualWedgeMoment wedgeSubgroup_le_actual_kernel

theorem actualWedgeLift_wedge (x y : G) :
    actualWedgeLift (wedge x y) = defect universalU x y := by
  change actualWedgeMoment (delta (x,y)) = _
  exact actualWedgeMoment_delta x y

/-- The actual twisted group, not the ordinary product group. -/
structure Twisted (G : Type*) [Group G] [Fintype G] [DecidableEq G] where
  g : G
  s : OrderWedge G
@[ext] theorem Twisted.ext {x y : Twisted G} (hg : x.g=y.g) (hs : x.s=y.s) : x=y := by
  cases x; cases y; simp_all

instance : Group (Twisted G) where
  mul x y := ⟨x.g*y.g,x.s+y.s-wedge x.g y.g⟩
  one := ⟨1,0⟩
  inv x := ⟨x.g⁻¹,-x.s⟩
  mul_assoc x y z := by
    apply Twisted.ext
    · exact mul_assoc _ _ _
    · change (x.s+y.s-wedge x.g y.g)+z.s-wedge (x.g*y.g) z.g =
        x.s+(y.s+z.s-wedge y.g z.g)-wedge x.g (y.g*z.g)
      rw [wedge_mul_left,wedge_mul_right]
      abel
  one_mul x := by
    apply Twisted.ext
    · exact one_mul _
    · change 0+x.s-wedge 1 x.g = x.s
      simp
  mul_one x := by
    apply Twisted.ext
    · exact mul_one _
    · change x.s+0-wedge x.g 1 = x.s
      simp
  inv_mul_cancel x := by
    apply Twisted.ext
    · exact inv_mul_cancel _
    · change -x.s+x.s-wedge x.g⁻¹ x.g = 0
      rw [wedge_inv_left,wedge_self]
      abel

theorem twisted_mul_g (x y : Twisted G) : (x*y).g=x.g*y.g := rfl
theorem twisted_mul_s (x y : Twisted G) : (x*y).s=x.s+y.s-wedge x.g y.g := rfl

abbrev TwistedAb (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  Additive (Abelianization (Twisted G))

def twistedU (g : G) : TwistedAb G :=
  Additive.ofMul (Abelianization.of (⟨g,0⟩ : Twisted G))
def twistedS : OrderWedge G →+ TwistedAb G where
  toFun s := Additive.ofMul (Abelianization.of (⟨1,s⟩ : Twisted G))
  map_zero' := by rfl
  map_add' a b := by
    change Abelianization.of (⟨1,a+b⟩ : Twisted G) =
      Abelianization.of (⟨1,a⟩ : Twisted G) * Abelianization.of (⟨1,b⟩ : Twisted G)
    rw [← map_mul]
    congr 1
    apply Twisted.ext
    · change (1:G)=1*1
      simp
    · change a+b = a+b-wedge 1 1
      simp

theorem twistedU_one : twistedU (1:G) = 0 := by rfl

theorem twisted_decompose (g : G) (s : OrderWedge G) :
    Additive.ofMul (Abelianization.of (⟨g,s⟩ : Twisted G)) = twistedU g+twistedS s := by
  change Abelianization.of (⟨g,s⟩ : Twisted G) =
    Abelianization.of (⟨g,0⟩ : Twisted G) * Abelianization.of (⟨1,s⟩ : Twisted G)
  rw [← map_mul]
  congr 1
  apply Twisted.ext
  · change g=g*1
    simp
  · change s = 0+s-wedge g 1
    simp

theorem twistedU_defect (x y : G) :
    defect twistedU x y = twistedS (wedge x y) := by
  have h : (⟨x,0⟩ : Twisted G)*(⟨y,0⟩ : Twisted G) = ⟨x*y,-wedge x y⟩ := by
    apply Twisted.ext
    · rfl
    · change 0+0-wedge x y = -wedge x y
      simp
  have ha : twistedU x+twistedU y =
      Additive.ofMul (Abelianization.of (⟨x*y,-wedge x y⟩ : Twisted G)) := by
    change Abelianization.of (⟨x,0⟩ : Twisted G) * Abelianization.of (⟨y,0⟩ : Twisted G) = _
    rw [← map_mul,h]
    rfl
  rw [twisted_decompose,map_neg] at ha
  unfold defect
  calc
    _ = twistedU (x*y)-(twistedU x+twistedU y) := by abel
    _ = _ := by rw [ha]; abel

/-- A homomorphism integrating the actual paired-boundary observation defect. -/
def actualTwistedHom : Twisted G →* Multiplicative (PairedQuotient G) where
  toFun x := Multiplicative.ofAdd (universalU x.g+actualWedgeLift x.s)
  map_one' := by
    change universalU (1:G)+actualWedgeLift 0=0
    simp [universalU]
    exact map_zero (pairedQuotientMap (G:=G))
  map_mul' x y := by
    change universalU (x.g*y.g)+actualWedgeLift (x.s+y.s-wedge x.g y.g) =
      (universalU x.g+actualWedgeLift x.s)+(universalU y.g+actualWedgeLift y.s)
    simp only [map_add,map_sub,actualWedgeLift_wedge,defect]
    abel

def actualTwistedLift : TwistedAb G →+ PairedQuotient G :=
  (Abelianization.lift actualTwistedHom).toAdditive

theorem actualTwistedLift_of (g : G) (s : OrderWedge G) :
    actualTwistedLift (Additive.ofMul (Abelianization.of (⟨g,s⟩ : Twisted G))) =
      universalU g+actualWedgeLift s := by
  change Abelianization.lift actualTwistedHom (Abelianization.of (⟨g,s⟩ : Twisted G)) =
    Multiplicative.ofAdd (universalU g+actualWedgeLift s)
  rw [Abelianization.lift_apply_of]
  rfl

theorem actualTwistedLift_U (g : G) : actualTwistedLift (twistedU g) = universalU g := by
  unfold twistedU
  rw [actualTwistedLift_of,map_zero,add_zero]

/-- Choose the same representative for every element of a conjugacy class. -/
def classRepOf (c : ConjClasses G) : G := Classical.choose (ConjClasses.exists_rep c)
def classRep (g : G) : G := classRepOf (ConjClasses.mk g)

omit [Fintype G] [DecidableEq G] in
theorem classRep_spec (g : G) : ConjClasses.mk (classRep g) = ConjClasses.mk g :=
  Classical.choose_spec (ConjClasses.exists_rep (ConjClasses.mk g))

omit [Fintype G] [DecidableEq G] in
theorem classRep_eq (x y : G) (h : IsConj x y) : classRep x = classRep y :=
  congrArg classRepOf (ConjClasses.mk_eq_mk_iff_isConj.mpr h)

omit [Fintype G] [DecidableEq G] in
theorem classRep_conj (g : G) : IsConj (classRep g) g :=
  ConjClasses.mk_eq_mk_iff_isConj.mp (classRep_spec g)

def conjugator (g : G) : G :=
  Classical.choose (isConj_iff.mp (classRep_conj g))

omit [Fintype G] [DecidableEq G] in
theorem conjugator_spec (g : G) :
    conjugator g * classRep g * (conjugator g)⁻¹ = g :=
  Classical.choose_spec (isConj_iff.mp (classRep_conj g))

omit [Fintype G] [DecidableEq G] in
theorem classRep_one : classRep (1:G) = 1 := by
  have h := conjugator_spec (1:G)
  calc
    _ = (conjugator (1:G))⁻¹ * (conjugator (1:G) * classRep (1:G) * (conjugator (1:G))⁻¹) * conjugator (1:G) := by group
    _ = 1 := by rw [h]; group

theorem wedge_conjugator_independent (c d r : G)
    (h : c*r*c⁻¹=d*r*d⁻¹) : wedge c r=wedge d r := by
  have hc : Commute (d⁻¹*c) r := by
    change (d⁻¹*c)*r=r*(d⁻¹*c)
    calc
      _ = d⁻¹*(c*r*c⁻¹)*c := by group
      _ = d⁻¹*(d*r*d⁻¹)*c := by rw [h]
      _ = _ := by group
  have hz := wedge_commute _ _ hc
  rw [wedge_mul_left,wedge_inv_left] at hz
  apply sub_eq_zero.mp
  calc
    _ = -wedge d r+wedge c r := by abel
    _=0 := hz

def twistedK (g : G) : TwistedAb G :=
  twistedS (wedge (conjugator g) (classRep g))

theorem twistedK_one : twistedK (1:G)=0 := by
  unfold twistedK
  rw [classRep_one,wedge_one_right,map_zero]

theorem twistedK_order (x y : G) :
    twistedK (x*y)-twistedK (y*x)=twistedS (wedge x y) := by
  have hrep : classRep (x*y)=classRep (y*x) := by
    apply classRep_eq
    apply isConj_iff.mpr
    exact ⟨x⁻¹,by group⟩
  have hc : (x⁻¹*conjugator (x*y))*classRep (y*x)*(x⁻¹*conjugator (x*y))⁻¹ = y*x := by
    rw [← hrep]
    calc
      _ = x⁻¹*(conjugator (x*y)*classRep (x*y)*(conjugator (x*y))⁻¹)*x := by group
      _=y*x := by rw [conjugator_spec]; group
  have hw := wedge_conjugator_independent (conjugator (y*x)) (x⁻¹*conjugator (x*y))
    (classRep (y*x)) ((conjugator_spec (y*x)).trans hc.symm)
  have hxy : wedge x (classRep (x*y)) = wedge x y := by
    have he := wedge_conj_right (conjugator (x*y))⁻¹ x (classRep (x*y))
    rw [inv_inv,conjugator_spec,wedge_mul_right,wedge_self,zero_add] at he
    exact he.symm
  unfold twistedK
  rw [hw,← hrep,wedge_mul_left,wedge_inv_left,hxy,map_add,map_neg]
  abel

theorem twisted_order_relation : OrderRelation (twistedU (G:=G)) twistedK := by
  intro x y
  rw [twistedU_defect,twistedK_order]

variable {A : Type*} [AddCommGroup A]

omit [Group G] in
theorem moment_delta_generic (U : G → A) (x : G) :
    moment U (delta x)=U x := by
  classical
  unfold moment delta
  simp [ite_smul]

theorem moment_bar (U : G → A) (x y : G) :
    moment U (barBoundary x y) = U (x*y)-U x-U y+U 1 := by
  unfold barBoundary
  have hadd (a b : G → ℤ) : moment U (a+b)=moment U a+moment U b := by
    simp [moment,add_zsmul,Finset.sum_add_distrib]
  rw [hadd,moment_sub,moment_sub]
  simp only [moment_delta_generic]

def twistedResidualMoment : ((G → ℤ) × (G → ℤ)) →+ TwistedAb G where
  toFun p := moment (fun g => twistedU g-twistedK g) p.1+moment twistedK p.2
  map_zero' := by simp [moment]
  map_add' a b := by
    simp [moment,add_zsmul,Finset.sum_add_distrib]
    abel

theorem twistedResidualMoment_boundary (x y : G) :
    twistedResidualMoment (pairedBoundary x y)=0 := by
  change moment (fun g => twistedU g-twistedK g) (barBoundary x y)+
    moment twistedK (barBoundary y x)=0
  rw [moment_bar,moment_bar]
  simp only [twistedU_one,twistedK_one,sub_zero,add_zero]
  have h := twisted_order_relation (G:=G) x y
  unfold defect at h
  calc
    _ = (twistedU (x*y)-twistedU x-twistedU y) -
      (twistedK (x*y)-twistedK (y*x)) := by abel
    _=0 := by rw [h,sub_self]

theorem pairedBoundary_le_twisted_kernel :
    pairedBoundaryGroup ≤ (twistedResidualMoment (G:=G)).ker := by
  rw [pairedBoundaryGroup,AddSubgroup.closure_le]
  rintro _ ⟨⟨a,b⟩,rfl⟩
  exact twistedResidualMoment_boundary a b

def twistedResidualLift : PairedQuotient G →+ TwistedAb G :=
  QuotientAddGroup.lift _ twistedResidualMoment pairedBoundary_le_twisted_kernel

theorem twistedResidualLift_U (g : G) :
    twistedResidualLift (universalU g)=twistedU g := by
  change twistedResidualMoment (delta g-delta 1,delta g-delta 1)=_
  change moment (fun x => twistedU x-twistedK x) (delta g-delta 1)+
    moment twistedK (delta g-delta 1)=_
  rw [moment_sub,moment_sub]
  simp only [moment_delta_generic,twistedU_one,twistedK_one,sub_zero]
  abel

theorem twistedResidualLift_wedge (x y : G) :
    twistedResidualLift (actualWedgeLift (wedge x y)) = twistedS (wedge x y) := by
  rw [actualWedgeLift_wedge]
  unfold defect
  rw [map_sub,map_sub,twistedResidualLift_U,twistedResidualLift_U,twistedResidualLift_U]
  exact twistedU_defect x y

theorem wedgeMap_expansion (w : G × G → ℤ) :
    wedgeMap w = ∑ p : G × G, w p • wedge p.1 p.2 := by
  calc
    _ = wedgeMap (∑ p : G × G, w p • delta p) := congrArg wedgeMap (delta_expansion w).symm
    _ = _ := by rw [map_sum]; simp only [map_zsmul,wedge]

theorem twistedResidualLift_S (s : OrderWedge G) :
    twistedResidualLift (actualWedgeLift s)=twistedS s := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (wedgeSubgroup (G:=G)) s
  change twistedResidualLift (actualWedgeLift (wedgeMap w))=twistedS (wedgeMap w)
  rw [wedgeMap_expansion]
  simp only [map_sum,map_zsmul,twistedResidualLift_wedge]

/-- The explicit twisted-group abelianization maps injectively to the actual observation quotient. -/
theorem actualTwistedLift_left_inverse (h : TwistedAb G) :
    twistedResidualLift (actualTwistedLift h)=h := by
  obtain ⟨⟨g,s⟩,rfl⟩ := QuotientGroup.mk'_surjective (commutator (Twisted G)) h
  change twistedResidualLift (actualTwistedLift
    (Additive.ofMul (Abelianization.of (⟨g,s⟩ : Twisted G))))=_
  rw [actualTwistedLift_of,map_add,twistedResidualLift_U,twistedResidualLift_S]
  exact (twisted_decompose g s).symm

theorem actualTwistedLift_injective : Function.Injective (actualTwistedLift (G:=G)) :=
  Function.LeftInverse.injective actualTwistedLift_left_inverse


theorem actualTwistedLift_S (s : OrderWedge G) :
    actualTwistedLift (twistedS s) = actualWedgeLift s := by
  change actualTwistedLift (Additive.ofMul (Abelianization.of (⟨1,s⟩ : Twisted G))) = _
  rw [actualTwistedLift_of]
  have h : universalU (1:G)=0 := by
    unfold universalU
    simp only [sub_self]
    exact map_zero (pairedQuotientMap (G:=G))
  rw [h,zero_add]

theorem actualTwistedLift_K (g : G) :
    actualTwistedLift (twistedK g)=universalK g-universalK (classRep g) := by
  unfold twistedK
  rw [actualTwistedLift_S,actualWedgeLift_wedge]
  have h := actual_order_relation (G:=G) (conjugator g) (classRep g*(conjugator g)⁻¹)
  have hh : defect universalU (conjugator g) (classRep g*(conjugator g)⁻¹) =
      defect universalU (conjugator g) (classRep g) := by
    rw [defect_right_mul actual_order_relation]
    have hc : Commute (conjugator g) (conjugator g)⁻¹ := by
      change conjugator g*(conjugator g)⁻¹=(conjugator g)⁻¹*conjugator g
      simp
    rw [defect_commute actual_order_relation _ _ hc,add_zero]
  have h1 : conjugator g*(classRep g*(conjugator g)⁻¹)=g := by
    rw [← mul_assoc,conjugator_spec]
  have h2 : (classRep g*(conjugator g)⁻¹)*conjugator g=classRep g := by group
  rw [hh,h1,h2] at h
  exact h

variable {B : Type*} [AddCommGroup B]

omit [Group G] [DecidableEq G] in
theorem map_moment (F : A →+ B) (U : G → A) (w : G → ℤ) :
    F (moment U w)=moment (fun g => F (U g)) w := by
  simp [moment,map_sum,map_zsmul]

omit [Group G] [DecidableEq G] in
theorem moment_fun_add (U K : G → A) (w : G → ℤ) :
    moment (fun g => U g+K g) w=moment U w+moment K w := by
  simp [moment,Finset.sum_add_distrib]

omit [Group G] [DecidableEq G] in
theorem moment_fun_sub (U K : G → A) (w : G → ℤ) :
    moment (fun g => U g-K g) w=moment U w-moment K w := by
  simp only [moment,zsmul_sub,Finset.sum_sub_distrib]

/-- The twisted abelianization moment maps to the actual universal quotient moment
whenever the two product tables have the same conjugacy-class readout. -/
theorem actualTwistedLift_omega (a b c d : G → ℤ)
    (hclass : push classRep c=push classRep d) :
    actualTwistedLift (omega twistedU twistedK a b c d) =
      omega universalU universalK a b c d := by
  have hh : moment (fun g => universalK (classRep g)) c =
      moment (fun g => universalK (classRep g)) d := by
    change (∑ g : G, c g • universalK (classRep g)) =
      (∑ g : G, d g • universalK (classRep g))
    rw [← moment_push universalK classRep c,← moment_push universalK classRep d,hclass]
  unfold omega
  simp only [map_neg,map_sub,map_add,map_moment,actualTwistedLift_U,actualTwistedLift_K]
  have he : (fun g : G => universalU g-(universalK g-universalK (classRep g))) =
      (fun g => (universalU g-universalK g)+universalK (classRep g)) := by
    funext g
    abel
  simp only [he,moment_fun_add,moment_fun_sub]
  rw [hh]
  abel

/-- The exact signed completion theorem now expressed in the actual twisted-group
abelianization, rather than just the free paired-boundary residual quotient. -/
theorem actual_face4_twisted_iff (a b c d : G → ℤ)
    (hab : (∑ g : G, a g)=∑ g : G, b g)
    (hac : (∑ g : G, a g)=∑ g : G, c g)
    (had : (∑ g : G, a g)=∑ g : G, d g)
    (hclass : push classRep c=push classRep d) :
    (∃ w : G × G → ℤ,
      (∀ x, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x) = a x) ∧
      (∀ x, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x) = b x) ∧
      (∀ x, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x) = c x) ∧
      (∀ x, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x) = d x)) ↔
      omega twistedU twistedK a b c d=0 := by
  rw [actual_face4_universal_iff a b c d hab hac had,
    ← actualTwistedLift_omega a b c d hclass]
  constructor
  · intro h
    apply actualTwistedLift_injective
    simpa using h
  · intro h
    rw [h,map_zero]

/-- All common totals and conjugacy equality are included, so no compatibility hypothesis
remains outside this complete literal four-face existence criterion. -/
theorem actual_face4_complete_twisted (a b c d : G → ℤ) :
    (∃ w : G × G → ℤ,
      (∀ x, faceMarginal anchor4 {0} (graphTable4 w) (slot4 0 x) = a x) ∧
      (∀ x, faceMarginal anchor4 {1} (graphTable4 w) (slot4 1 x) = b x) ∧
      (∀ x, faceMarginal anchor4 {2} (graphTable4 w) (slot4 2 x) = c x) ∧
      (∀ x, faceMarginal anchor4 {3} (graphTable4 w) (slot4 3 x) = d x)) ↔
      ((∑ g : G,a g)=∑ g : G,b g) ∧ ((∑ g : G,a g)=∑ g : G,c g) ∧
      ((∑ g : G,a g)=∑ g : G,d g) ∧ push classRep c=push classRep d ∧
      omega twistedU twistedK a b c d=0 := by
  constructor
  · rintro ⟨w,ha,hb,hc,hd⟩
    have ea : left w=a := by funext x; rw [← face4_zero]; exact ha x
    have eb : right w=b := by funext x; rw [← face4_one]; exact hb x
    have ec : product w=c := by funext x; rw [← face4_two]; exact hc x
    have ed : reverseProduct w=d := by funext x; rw [← face4_three]; exact hd x
    have hab : (∑ g : G,a g)=∑ g : G,b g := by rw [← ea,← eb,total_left,total_right]
    have hac : (∑ g : G,a g)=∑ g : G,c g := by rw [← ea,← ec,total_left,total_product]
    have had : (∑ g : G,a g)=∑ g : G,d g := by rw [← ea,← ed,total_left,total_reverse]
    have hclass : push classRep c=push classRep d := by
      rw [← ec,← ed]
      apply product_readout_eq
      intro x y
      apply classRep_eq
      exact isConj_iff.mpr ⟨x⁻¹,by group⟩
    exact ⟨hab,hac,had,hclass,(actual_face4_twisted_iff a b c d hab hac had hclass).mp
      ⟨w,ha,hb,hc,hd⟩⟩
  · rintro ⟨hab,hac,had,hclass,hΩ⟩
    exact (actual_face4_twisted_iff a b c d hab hac had hclass).mpr hΩ


abbrev FourTables (G : Type*) := (G → ℤ) × (G → ℤ) × (G → ℤ) × (G → ℤ)

def totalHom : (G → ℤ) →+ ℤ where
  toFun w := ∑ g : G, w g
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

def constraintHom : FourTables G →+ (ℤ × ℤ × ℤ × (G → ℤ)) where
  toFun t := (totalHom t.1-totalHom t.2.1,
    totalHom t.1-totalHom t.2.2.1,totalHom t.1-totalHom t.2.2.2,
    pushHom classRep t.2.2.1-pushHom classRep t.2.2.2)
  map_zero' := by simp
  map_add' a b := by
    apply Prod.ext
    · change totalHom (a.1+b.1)-totalHom (a.2.1+b.2.1) =
        (totalHom a.1-totalHom a.2.1)+(totalHom b.1-totalHom b.2.1)
      simp only [map_add]; abel
    · apply Prod.ext
      · change totalHom (a.1+b.1)-totalHom (a.2.2.1+b.2.2.1) =
          (totalHom a.1-totalHom a.2.2.1)+(totalHom b.1-totalHom b.2.2.1)
        simp only [map_add]; abel
      · apply Prod.ext
        · change totalHom (a.1+b.1)-totalHom (a.2.2.2+b.2.2.2) =
            (totalHom a.1-totalHom a.2.2.2)+(totalHom b.1-totalHom b.2.2.2)
          simp only [map_add]; abel
        · change pushHom classRep (a.2.2.1+b.2.2.1)-pushHom classRep (a.2.2.2+b.2.2.2) =
            (pushHom classRep a.2.2.1-pushHom classRep a.2.2.2)+
            (pushHom classRep b.2.2.1-pushHom classRep b.2.2.2)
          simp only [map_add]; abel

def compatibleTarget : AddSubgroup (FourTables G) := constraintHom.ker

theorem compatibleTarget_iff (a b c d : G → ℤ) :
    (a,b,c,d) ∈ compatibleTarget ↔
      ((∑ g : G,a g)=∑ g : G,b g) ∧ ((∑ g : G,a g)=∑ g : G,c g) ∧
      ((∑ g : G,a g)=∑ g : G,d g) ∧ push classRep c=push classRep d := by
  change (totalHom a-totalHom b,totalHom a-totalHom c,totalHom a-totalHom d,
    pushHom classRep c-pushHom classRep d) = 0 ↔ _
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,sub_eq_zero]
  rfl

def observeFourHom : (G × G → ℤ) →+ FourTables G :=
  (pushHom Prod.fst).prod ((pushHom Prod.snd).prod bothProduct)

def observeCompatibleHom : (G × G → ℤ) →+ compatibleTarget (G:=G) :=
  observeFourHom.codRestrict compatibleTarget (fun w => by
    change (left w,right w,product w,reverseProduct w) ∈ compatibleTarget
    apply (compatibleTarget_iff _ _ _ _).mpr
    refine ⟨(total_left w).trans (total_right w).symm,
      (total_left w).trans (total_product w).symm,
      (total_left w).trans (total_reverse w).symm, ?_⟩
    apply product_readout_eq
    intro x y
    apply classRep_eq
    exact isConj_iff.mpr ⟨x⁻¹,by group⟩)

def targetOmegaHom : compatibleTarget (G:=G) →+ TwistedAb G where
  toFun t := omega twistedU twistedK t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2
  map_zero' := by simp [omega,moment]
  map_add' a b := by
    change omega twistedU twistedK (a.1.1+b.1.1) (a.1.2.1+b.1.2.1)
      (a.1.2.2.1+b.1.2.2.1) (a.1.2.2.2+b.1.2.2.2) =
      omega twistedU twistedK a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2+
      omega twistedU twistedK b.1.1 b.1.2.1 b.1.2.2.1 b.1.2.2.2
    unfold omega
    have hm (f : G → TwistedAb G) (v w : G → ℤ) : moment f (v+w)=moment f v+moment f w := by
      simp [moment,add_zsmul,Finset.sum_add_distrib]
    simp only [hm]
    abel

theorem target_range_eq_kernel :
    (observeCompatibleHom (G:=G)).range=(targetOmegaHom (G:=G)).ker := by
  ext t
  constructor
  · rintro ⟨w,rfl⟩
    change omega twistedU twistedK (left w) (right w) (product w) (reverseProduct w)=0
    exact omega_zero twistedU twistedK twisted_order_relation w
  · intro ht
    rcases t with ⟨⟨a,b,c,d⟩,hmem⟩
    have hΩ : omega twistedU twistedK a b c d=0 := ht
    obtain ⟨hab,hac,had,hclass⟩ := (compatibleTarget_iff a b c d).mp hmem
    obtain ⟨w,ha,hb,hc,hd⟩ := (actual_face4_twisted_iff a b c d hab hac had hclass).mpr hΩ
    refine ⟨w,Subtype.ext ?_⟩
    change (left w,right w,product w,reverseProduct w)=(a,b,c,d)
    have ea : left w=a := by funext x; rw [← face4_zero]; exact ha x
    have eb : right w=b := by funext x; rw [← face4_one]; exact hb x
    have ec : product w=c := by funext x; rw [← face4_two]; exact hc x
    have ed : reverseProduct w=d := by funext x; rw [← face4_three]; exact hd x
    rw [ea,eb,ec,ed]

omit [Group G] in
theorem total_delta (g : G) : (∑ x : G, delta g x)=1 := by
  classical
  simp [delta]

theorem twistedU_in_target_range (g : G) :
    twistedU g ∈ (targetOmegaHom (G:=G)).range := by
  let w := delta g-delta (1:G)
  have ht : (∑ x : G,w x)=0 := by
    unfold w
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,total_delta,sub_self]
  have hmem : (0,0,w,w) ∈ compatibleTarget := by
    apply (compatibleTarget_iff _ _ _ _).mpr
    simp [ht]
  refine ⟨⟨(0,0,w,w),hmem⟩, ?_⟩
  change omega twistedU twistedK 0 0 w w=twistedU g
  unfold omega w
  rw [moment_sub,moment_sub]
  simp only [moment_delta_generic,twistedU_one,twistedK_one,sub_zero]
  have hz (f : G → TwistedAb G) : moment f 0=0 := by simp [moment]
  rw [hz]
  abel

theorem twistedWedge_in_target_range (x y : G) :
    twistedS (wedge x y) ∈ (targetOmegaHom (G:=G)).range := by
  let w := delta (x*y)-delta (y*x)
  have ht : (∑ g : G,w g)=0 := by
    unfold w
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,total_delta,sub_self]
  have hc : push classRep w=0 := by
    unfold w
    rw [push_as_hom,map_sub,← push_as_hom,← push_as_hom,push_delta,push_delta]
    have he : classRep (x*y)=classRep (y*x) := by
      apply classRep_eq
      exact isConj_iff.mpr ⟨x⁻¹,by group⟩
    rw [he,sub_self]
  have hp : push (classRep (G:=G)) 0=0 := by rw [push_as_hom,map_zero]
  have hmem : (0,0,0,w) ∈ compatibleTarget := by
    apply (compatibleTarget_iff _ _ _ _).mpr
    simp [ht,hc,hp]
  refine ⟨⟨(0,0,0,w),hmem⟩, ?_⟩
  change omega twistedU twistedK 0 0 0 w=twistedS (wedge x y)
  unfold omega w
  rw [moment_sub]
  simp only [moment_delta_generic]
  have hz (f : G → TwistedAb G) : moment f 0=0 := by simp [moment]
  rw [hz,hz]
  simp only [neg_zero,zero_sub,zero_add]
  exact (twistedK_order x y)

theorem twistedS_in_target_range (s : OrderWedge G) :
    twistedS s ∈ (targetOmegaHom (G:=G)).range := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (wedgeSubgroup (G:=G)) s
  change twistedS (wedgeMap w) ∈ _
  rw [wedgeMap_expansion,map_sum]
  apply AddSubgroup.sum_mem
  intro p _
  rw [map_zsmul]
  exact AddSubgroup.zsmul_mem _ (twistedWedge_in_target_range p.1 p.2) _

theorem targetOmega_surjective : Function.Surjective (targetOmegaHom (G:=G)) := by
  intro h
  obtain ⟨⟨g,s⟩,rfl⟩ := QuotientGroup.mk'_surjective (commutator (Twisted G)) h
  have hm : Additive.ofMul (Abelianization.of (⟨g,s⟩ : Twisted G)) ∈
      (targetOmegaHom (G:=G)).range := by
    rw [twisted_decompose]
    exact AddSubgroup.add_mem _ (twistedU_in_target_range g) (twistedS_in_target_range s)
  exact hm

/-- Exact literal compatible target / signed observation image is the abelianization of
the explicit twisted commuting-wedge group, for every finite group. -/
def exactTargetQuotient :
    (compatibleTarget (G:=G) ⧸ (observeCompatibleHom (G:=G)).range) ≃+ TwistedAb G :=
  (QuotientAddGroup.quotientAddEquivOfEq target_range_eq_kernel).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective targetOmegaHom targetOmega_surjective)


end
end D5.S3.Combinatorics.Probability.TwistedOrderCompletion
