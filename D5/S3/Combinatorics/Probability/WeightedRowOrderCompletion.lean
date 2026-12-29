/- GID: D5/S3/Combinatorics/Probability/WeightedRowOrderCompletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/WeightedRowOrderCompletion
   mirror-E: none(waiver:finite-group-weighted-two-row-positive-completion)
   anchors: []
   utility: none
   digest: Arbitrary weighted two-row completion, exact graph integer potential, bounded orbit coins and signed twisted residue. -/
import D5.S3.Combinatorics.Probability.SingletonRowOrderHoles
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion
open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.GlobalOrderDefect
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
open D5.S3.Combinatorics.Probability.SingletonRowOrderHoles

noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def weightedInput (x h : G) (b : G → ℤ) (r : ℤ) : G → ℤ :=
  (mass b-r) • delta x+r • delta (x*h)

def weightedIntLaw (x h : G) (b q : G → ℤ) : G × G → ℤ :=
  rowTable x (b-q)+rowTable (x*h) q

def castTable (q : G → ℤ) : G → ℝ := fun y => (q y:ℝ)

theorem cast_weightedInput (x h : G) (b : G → ℤ) (r : ℤ) :
    castTable (weightedInput x h b r)=
    ((mass b:ℝ)-(r:ℝ)) • realDelta x+(r:ℝ) • realDelta (x*h) := by
  ext z
  unfold weightedInput castTable
  simp only [Pi.add_apply,Int.cast_add]
  rw [cast_zdelta,cast_zdelta,Int.cast_sub]
  rfl

theorem weighted_total (x h : G) (b : G → ℤ) (r : ℤ) :
    (∑ z : G,weightedInput x h b r z)=mass b := by
  unfold weightedInput
  simp [Finset.sum_add_distrib,←Finset.mul_sum,total_delta]

/-- Real two-row law decomposition with arbitrary second row mass r. -/
theorem weighted_decompose (x h : G) (b : G → ℤ) (r : ℤ) (hne : h≠1)
    (v : G × G → ℝ) (hv : ∀ p,0≤v p)
    (ha : realPush Prod.fst v=castTable (weightedInput x h b r))
    (hb : realPush Prod.snd v=castTable b) :
    ∃ f : G → ℝ, (∀ y,0≤f y ∧ f y≤(b y:ℝ)) ∧
      (∑ y : G,f y)=(r:ℝ) ∧ v=singletonLaw x h b f := by
  have hx : x≠x*h := by intro he; apply hne; apply mul_left_cancel (a:=x); simpa using he.symm
  let f : G → ℝ := fun y => v (x*h,y)
  have zeros (z y : G) (h0 : z≠x) (h1 : z≠x*h) : v (z,y)=0 := by
    have hs : rowSum v z=0 := by
      rw [←real_left,ha,cast_weightedInput]
      simp [realDelta,h0,h1]
    have le : v (z,y)≤rowSum v z := by
      unfold rowSum
      exact Finset.single_le_sum (fun t _ => hv (z,t)) (Finset.mem_univ y)
    rw [hs] at le
    exact le_antisymm le (hv _)
  have hf1 : (∑ y : G,f y)=(r:ℝ) := by
    change rowSum v (x*h)=_
    rw [←real_left,ha,cast_weightedInput]
    simp [realDelta,Ne.symm hx]
  have col (y : G) : v (x,y)+f y=(b y:ℝ) := by
    change v (x,y)+v (x*h,y)=(b y:ℝ)
    rw [←sum_two_support (fun z => v (z,y)) x (x*h) hx (fun z h0 h1 => zeros z y h0 h1)]
    change colSum v y=_
    rw [←real_right,hb]
    rfl
  have fcap (y : G) : 0≤f y ∧ f y≤(b y:ℝ) := ⟨hv _,by linarith [col y,hv (x,y)]⟩
  have vx (y : G) : v (x,y)=(b y:ℝ)-f y := by linarith [col y]
  refine ⟨f,fcap,hf1,?_⟩
  funext p
  rcases p with ⟨z,y⟩
  unfold singletonLaw
  by_cases h0 : z=x
  · subst z; simp [rowReal,hx,vx]
  · by_cases h1 : z=x*h
    · subst z; simp [rowReal,Ne.symm hx,f]
    · simp [rowReal,h0,h1,zeros z y h0 h1]

theorem weighted_cast_intLaw (x h : G) (b q : G → ℤ) :
    castLaw (weightedIntLaw x h b q)=singletonLaw x h b (castTable q) := by
  funext p
  rcases p with ⟨z,y⟩
  unfold castLaw weightedIntLaw singletonLaw rowReal castTable
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,rowTable_eval]
  by_cases h0 : z=x <;> by_cases h1 : z=x*h <;> simp [h0,h1]

theorem weighted_intLaw_nonnegative (x h : G) (b q : G → ℤ)
    (hq : ∀ y,0≤q y ∧ q y≤b y) : ∀ p,0≤weightedIntLaw x h b q p := by
  intro p
  exact add_nonneg (rowTable_nonnegative x (b-q) (fun y => sub_nonneg.mpr (hq y).2) p)
    (rowTable_nonnegative (x*h) q (fun y => (hq y).1) p)

theorem weighted_intLaw_left (x h : G) (b q : G → ℤ) :
    left (weightedIntLaw x h b q)=weightedInput x h b (mass q) := by
  unfold weightedIntLaw left
  simp only [push_as_hom,map_add]
  simp only [←push_as_hom]
  change left (rowTable x (b-q))+left (rowTable (x*h) q)=_
  rw [rowTable_left,rowTable_left]
  have hm : mass (b-q)=mass b-mass q := by simp [mass,Finset.sum_sub_distrib]
  rw [hm]
  rfl

theorem weighted_intLaw_right (x h : G) (b q : G → ℤ) :
    right (weightedIntLaw x h b q)=b := by
  unfold weightedIntLaw right
  simp only [push_as_hom,map_add]
  simp only [←push_as_hom]
  change right (rowTable x (b-q))+right (rowTable (x*h) q)=_
  rw [rowTable_right,rowTable_right]
  abel

/-- Exact equations for the real allocation yielding two arbitrary integer
product targets. The left and right shifts are separate literal evaluations. -/
def RealWordEquations (x h : G) (b c d : G → ℤ) (f : G → ℝ) : Prop :=
  (∀ y, f y-f (h*y)=((c (x*(h*y))-b (h*y):ℤ):ℝ)) ∧
  (∀ y, f y-f (y*(x*h*x⁻¹))=((d ((y*(x*h*x⁻¹))*x)-b (y*(x*h*x⁻¹)):ℤ):ℝ))

def IntWordEquations (x h : G) (b c d q : G → ℤ) : Prop :=
  (∀ y,q y-q (h*y)=c (x*(h*y))-b (h*y)) ∧
  (∀ y,q y-q (y*(x*h*x⁻¹))=d ((y*(x*h*x⁻¹))*x)-b (y*(x*h*x⁻¹)))

theorem real_words_iff (x h : G) (b c d : G → ℤ) (f : G → ℝ) :
    (realPush (fun p : G × G => p.1*p.2) (singletonLaw x h b f)=castTable c ∧
     realPush (fun p : G × G => p.2*p.1) (singletonLaw x h b f)=castTable d) ↔
      RealWordEquations x h b c d f := by
  constructor
  · rintro ⟨hf,hr⟩
    refine ⟨?_,?_⟩
    · intro y
      have e := congrFun hf (x*(h*y))
      rw [singleton_forward_read] at e
      unfold castTable at e
      push_cast
      linarith
    · intro y
      have e := congrFun hr ((y*(x*h*x⁻¹))*x)
      rw [singleton_reverse_read] at e
      unfold castTable at e
      push_cast
      linarith
  · rintro ⟨hf,hr⟩
    constructor
    · funext z
      let y := (x*h)⁻¹*z
      have he : x*(h*y)=z := by dsimp [y]; group
      rw [←he,singleton_forward_read]
      have e := hf y
      push_cast at e
      unfold castTable
      linarith
    · funext z
      let y := z*(x*h)⁻¹
      have he : (y*(x*h*x⁻¹))*x=z := by dsimp [y]; group
      rw [←he,singleton_reverse_read]
      have e := hr y
      push_cast at e
      unfold castTable
      linarith

/-- Complete real feasibility in literal coordinates: a bounded potential
with the two integer shift-difference equations and prescribed row sum. -/
theorem weighted_real_iff (x h : G) (b c d : G → ℤ) (r : ℤ) (hne : h≠1) :
    RealFeasible (weightedInput x h b r) b c d ↔
    ∃ f : G → ℝ, (∀ y,0≤f y ∧ f y≤(b y:ℝ)) ∧ (∑ y : G,f y)=(r:ℝ) ∧
      RealWordEquations x h b c d f := by
  constructor
  · rintro ⟨v,hv,ha,hb,hc,hd⟩
    obtain ⟨f,hcap,ht,he⟩ := weighted_decompose x h b r hne v hv ha hb
    rw [he] at hc hd
    exact ⟨f,hcap,ht,(real_words_iff x h b c d f).mp ⟨hc,hd⟩⟩
  · rintro ⟨f,hcap,ht,hw⟩
    have hsum : (∑ y : G,(castTable b-f) y)=(mass b:ℝ)-(r:ℝ) := by
      simp only [Pi.sub_apply,Finset.sum_sub_distrib,ht]
      unfold castTable mass
      norm_cast
    obtain ⟨hf,hd⟩ := (real_words_iff x h b c d f).mpr hw
    refine ⟨singletonLaw x h b f,?_,?_,?_,hf,hd⟩
    · rintro ⟨z,y⟩
      unfold singletonLaw rowReal
      change 0≤(if z=x then (b y:ℝ)-f y else 0)+(if z=x*h then f y else 0)
      have h := hcap y
      split <;> split <;> linarith [h.1,h.2]
    · unfold singletonLaw
      change realPush Prod.fst (rowReal x (castTable b-f)+rowReal (x*h) f)=castTable (weightedInput x h b r)
      rw [realPush_add,rowReal_left,rowReal_left,hsum,ht,cast_weightedInput]
    · unfold singletonLaw
      change realPush Prod.snd (rowReal x (castTable b-f)+rowReal (x*h) f)=castTable b
      rw [realPush_add,rowReal_right,rowReal_right,sub_add_cancel]

omit [Fintype G] [DecidableEq G] in
theorem casts_word_equations_iff (x h : G) (b c d q : G → ℤ) :
    RealWordEquations x h b c d (castTable q) ↔ IntWordEquations x h b c d q := by
  unfold RealWordEquations IntWordEquations
  constructor
  · rintro ⟨hf,hr⟩
    refine ⟨?_,?_⟩
    · intro y; have e := hf y; unfold castTable at e; exact_mod_cast e
    · intro y; have e := hr y; unfold castTable at e; exact_mod_cast e
  · rintro ⟨hf,hr⟩
    refine ⟨?_,?_⟩
    · intro y; unfold castTable; exact_mod_cast hf y
    · intro y; unfold castTable; exact_mod_cast hr y

/-- Complete positive integer feasibility: the same literal difference graph
with an integer potential and exact row sum. -/
theorem weighted_positive_iff (x h : G) (b c d : G → ℤ) (r : ℤ) (hne : h≠1) :
    PositiveFeasible (weightedInput x h b r) b c d ↔
    ∃ q : G → ℤ, (∀ y,0≤q y ∧ q y≤b y) ∧ mass q=r ∧
      IntWordEquations x h b c d q := by
  constructor
  · rintro ⟨w,hw,ha,hb,hc,hd⟩
    have ea : left w=weightedInput x h b r := by funext z; rw [←face4_zero]; exact ha z
    have eb : right w=b := by funext z; rw [←face4_one]; exact hb z
    have ec : product w=c := by funext z; rw [←face4_two]; exact hc z
    have ed : reverseProduct w=d := by funext z; rw [←face4_three]; exact hd z
    have hv (p : G × G) : 0≤castLaw w p := by unfold castLaw; exact_mod_cast hw p
    have e₁ : realPush Prod.fst (castLaw w)=castTable (weightedInput x h b r) := by rw [real_cast_left,ea]; rfl
    have e₂ : realPush Prod.snd (castLaw w)=castTable b := by rw [real_cast_right,eb]; rfl
    obtain ⟨f,hcap,ht,he⟩ := weighted_decompose x h b r hne (castLaw w) hv e₁ e₂
    let q : G → ℤ := fun y => w (x*h,y)
    have hq : f=castTable q := by
      funext y
      have e := congrFun he (x*h,y)
      have hx : x≠x*h := by intro e'; apply hne; apply mul_left_cancel (a:=x); simpa using e'.symm
      simp [castLaw,singletonLaw,rowReal,Ne.symm hx] at e
      exact e.symm
    rw [hq] at hcap ht
    refine ⟨q,?_,?_,?_⟩
    · intro y
      obtain ⟨a,b'⟩ := hcap y
      unfold castTable at a b'
      exact ⟨by exact_mod_cast a,by exact_mod_cast b'⟩
    · unfold mass castTable at *
      exact_mod_cast ht
    · rw [hq] at he
      have e₃ : realPush (fun p : G × G => p.1*p.2) (singletonLaw x h b (castTable q))=castTable c := by
        rw [←he,real_cast_forward,ec]; rfl
      have e₄ : realPush (fun p : G × G => p.2*p.1) (singletonLaw x h b (castTable q))=castTable d := by
        rw [←he,real_cast_reverse,ed]; rfl
      exact (casts_word_equations_iff x h b c d q).mp ((real_words_iff x h b c d _).mp ⟨e₃,e₄⟩)
  · rintro ⟨q,hq,hm,hw⟩
    obtain ⟨hf,hr⟩ := (real_words_iff x h b c d _).mpr ((casts_word_equations_iff x h b c d q).mpr hw)
    refine ⟨weightedIntLaw x h b q,weighted_intLaw_nonnegative x h b q hq,actual_reads_of_cast _ _ _ _ _ ?_⟩
    change RealReads (castLaw (weightedIntLaw x h b q)) _ _ _ _
    refine ⟨?_,?_,?_,?_⟩
    · rw [real_cast_left,weighted_intLaw_left,hm]
    · rw [real_cast_right,weighted_intLaw_right]
    · rw [weighted_cast_intLaw]
      exact hf
    · rw [weighted_cast_intLaw]
      exact hr

/-- Floor preserves every difference that is already integral. -/
theorem floor_preserves_difference (a b : ℝ) (k : ℤ) (h : a-b=(k:ℝ)) :
    ⌊a⌋-⌊b⌋=k := by
  have he : a=b+(k:ℝ) := by linarith
  rw [he,Int.floor_add_intCast]
  omega

omit [Fintype G] [DecidableEq G] in
theorem floor_potential (x h : G) (b c d : G → ℤ) (f : G → ℝ)
    (hcap : ∀ y,0≤f y ∧ f y≤(b y:ℝ))
    (hw : RealWordEquations x h b c d f) :
    let q : G → ℤ := fun y => ⌊f y⌋
    (∀ y,0≤q y ∧ q y≤b y) ∧ IntWordEquations x h b c d q := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · intro y
    exact ⟨Int.floor_nonneg.mpr (hcap y).1,Int.floor_le_iff.mpr (by
      have he := (hcap y).2
      linarith)⟩
  · intro y; exact floor_preserves_difference _ _ _ (hw.1 y)
  · intro y; exact floor_preserves_difference _ _ _ (hw.2 y)

omit [Fintype G] [DecidableEq G] in
/-- Fractional parts of every real potential with integer word differences
are constant on the whole actual translation orbit. -/
theorem fractional_parts_constant (x h : G) (b c d : G → ℤ) (f : G → ℝ)
    (hw : RealWordEquations x h b c d f) (u v : G)
    (hv : ShiftOrbit h (x*h*x⁻¹) u v) :
    Int.fract (f v)=Int.fract (f u) := by
  apply shift_orbit_constant h (x*h*x⁻¹) (fun y => Int.fract (f y)) _ _ u v hv
  · intro y
    have e : f y=f (h*y)+((c (x*(h*y))-b (h*y):ℤ):ℝ) := by linarith [hw.1 y]
    conv_rhs => rw [e]
    rw [Int.fract_add_intCast]
  · intro y
    have e : f y=f (y*(x*h*x⁻¹))+((d ((y*(x*h*x⁻¹))*x)-b (y*(x*h*x⁻¹)):ℤ):ℝ) := by linarith [hw.2 y]
    conv_rhs => rw [e]
    rw [Int.fract_add_intCast]

theorem intLaw_words_of_equations (x h : G) (b c d q : G → ℤ)
    (hw : IntWordEquations x h b c d q) :
    product (weightedIntLaw x h b q)=c ∧ reverseProduct (weightedIntLaw x h b q)=d := by
  obtain ⟨hf,hr⟩ := (real_words_iff x h b c d _).mpr ((casts_word_equations_iff x h b c d q).mpr hw)
  rw [←weighted_cast_intLaw,real_cast_forward] at hf
  rw [←weighted_cast_intLaw,real_cast_reverse] at hr
  constructor
  · funext z; have e := congrFun hf z; unfold castTable at e; exact_mod_cast e
  · funext z; have e := congrFun hr z; unfold castTable at e; exact_mod_cast e

theorem weighted_moment {A : Type*} [AddCommGroup A] (U : G → A) (x h : G) (b : G → ℤ) (r : ℤ) :
    moment U (weightedInput x h b r)=(mass b-r) • U x+r • U (x*h) := by
  rw [weightedInput,moment_add_local,moment_zsmul_local,moment_zsmul_local,moment_delta_generic,moment_delta_generic]

theorem weighted_omega_difference (x h : G) (b c d q : G → ℤ) (r : ℤ)
    (hw : IntWordEquations x h b c d q) :
    omega twistedU twistedK (weightedInput x h b r) b c d=
      -((r-mass q) • (twistedU (x*h)-twistedU x)) := by
  obtain ⟨hc,hd⟩ := intLaw_words_of_equations x h b c d q hw
  have he := omega_zero twistedU twistedK (twisted_order_relation (G:=G)) (weightedIntLaw x h b q)
  rw [weighted_intLaw_left,weighted_intLaw_right,hc,hd] at he
  unfold omega at he ⊢
  rw [weighted_moment] at he ⊢
  calc
    _ = (-( (mass b-mass q) • twistedU x+mass q • twistedU (x*h))-
      moment twistedU b+moment (fun g => twistedU g-twistedK g) c+moment twistedK d)-
      ((r-mass q) • (twistedU (x*h)-twistedU x)) := by
        simp only [sub_zsmul,zsmul_sub]; abel
    _ = _ := by rw [he,zero_sub]

theorem abWedge_apply_of (x y : G) : abWedge y (Abelianization.of x)=Multiplicative.ofAdd (wedge x y) := by
  unfold abWedge
  rw [Abelianization.lift_apply_of]
  rfl

theorem scaled_wedge_zero (x h : G) (r : ℤ)
    (ha : (Abelianization.of h)^r=1) : r • wedge x h=0 := by
  have he := congrArg (abWedge x) ha
  rw [map_zpow,map_one,abWedge_apply_of] at he
  have eq : r • wedge h x=0 := he
  rw [wedge_skew h x]
  simp [eq]

theorem scaled_twisted_difference_zero_iff (x h : G) (r : ℤ) :
    r • (twistedU (x*h)-twistedU x)=0 ↔ r • twistedU h=0 := by
  have hd := twistedU_defect (G:=G) x h
  unfold defect at hd
  have he : twistedU (x*h)-twistedU x=twistedU h+twistedS (wedge x h) := by
    calc
      _ = (twistedU (x*h)-twistedU x-twistedU h)+twistedU h := by abel
      _ = _ := by rw [hd]; abel
  rw [he,smul_add,←map_zsmul]
  constructor
  · intro hz
    have hp := congrArg (twistedProjection (G:=G)) hz
    rw [map_add,map_zsmul,projection_U,projection_S,add_zero,map_zero] at hp
    have ha : (Abelianization.of h)^r=1 := hp
    rwa [scaled_wedge_zero x h r ha,map_zero,add_zero] at hz
  · intro hz
    have hp := congrArg (twistedProjection (G:=G)) hz
    rw [map_zsmul,projection_U,map_zero] at hp
    have ha : (Abelianization.of h)^r=1 := hp
    rw [hz,scaled_wedge_zero x h r ha,map_zero,add_zero]

/-- Given any integral reference potential for the two words, exact actual
signed lattice membership is a single residual twisted moment. No capacity
or sign assumption on that reference potential is needed. -/
theorem weighted_signed_iff (x h : G) (b c d q : G → ℤ) (r : ℤ)
    (hw : IntWordEquations x h b c d q) :
    SignedFeasible (weightedInput x h b r) b c d ↔ (r-mass q) • twistedU h=0 := by
  obtain ⟨hc,hd⟩ := intLaw_words_of_equations x h b c d q hw
  have ht₁ : (∑ z : G,c z)=mass b := by rw [←hc,total_product,←total_right,weighted_intLaw_right]; rfl
  have ht₂ : (∑ z : G,d z)=mass b := by rw [←hd,total_reverse,←total_right,weighted_intLaw_right]; rfl
  have hclass : push classRep c=push classRep d := by
    rw [←hc,←hd]
    apply product_readout_eq
    intro u v
    apply classRep_eq
    exact isConj_iff.mpr ⟨u⁻¹,by group⟩
  unfold SignedFeasible ActualReads
  rw [actual_face4_complete_twisted,weighted_total,ht₁,ht₂,hclass,weighted_omega_difference x h b c d q r hw]
  simp [mass,scaled_twisted_difference_zero_iff]

theorem twistedU_pow (h : G) (n : ℕ) : twistedU (h^n)=n • twistedU h := by
  induction n with
  | zero => simp [twistedU_one]
  | succ n ih =>
    have hw := wedge_commute (h^n) h ((Commute.refl h).pow_left n)
    have hd := twistedU_defect (G:=G) (h^n) h
    unfold defect at hd
    rw [hw,map_zero] at hd
    have he : twistedU (h^n*h)=twistedU (h^n)+twistedU h := by
      have e := sub_eq_zero.mp hd
      calc
        _ = (twistedU (h^n*h)-twistedU (h^n))+twistedU (h^n) := by abel
        _ = _ := by rw [e]; abel
    rw [pow_succ,he,ih,succ_nsmul]

theorem orderOf_smul_twistedU (h : G) : (orderOf h:ℤ) • twistedU h=0 := by
  have he := twistedU_pow h (orderOf h)
  rw [pow_orderOf_eq_one,twistedU_one] at he
  exact_mod_cast he.symm


omit [Fintype G] [DecidableEq G] in
def shiftSetoid (h k : G) : Setoid G where
  r := ShiftOrbit h k
  iseqv := ⟨fun a => Relation.EqvGen.refl a,
    fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

abbrev OrbitIndex (h k : G) := Quotient (shiftSetoid h k)

def orbitIndex (h k y : G) : OrbitIndex h k := Quotient.mk _ y

omit [Fintype G] [DecidableEq G] in
theorem orbitIndex_eq (h k u v : G) :
    orbitIndex h k u=orbitIndex h k v ↔ ShiftOrbit h k u v := by
  constructor
  · intro e
    exact Quotient.exact (s:=shiftSetoid h k) e
  · intro e
    exact Quotient.sound (s:=shiftSetoid h k) e

def orbitIndexSet (h k : G) : Finset (OrbitIndex h k) := by
  classical
  exact Finset.univ.image (orbitIndex h k)

def indexCard (h k : G) (i : OrbitIndex h k) : ℕ := by
  classical
  exact (Finset.univ.filter (fun y => orbitIndex h k y=i)).card

/-- Exact finite orbit-weighted sum. The index set is the image of the
actual finite alphabet, so each actual full orbit is counted once. -/
def coinSum (h k : G) (j : OrbitIndex h k → ℤ) : ℤ :=
  ∑ i ∈ orbitIndexSet h k, (indexCard h k i:ℤ)*j i

def realCoinSum (h k : G) (j : OrbitIndex h k → ℝ) : ℝ :=
  ∑ i ∈ orbitIndexSet h k, (indexCard h k i:ℝ)*j i

omit [DecidableEq G] in
theorem coinSum_sites (h k : G) (j : OrbitIndex h k → ℤ) :
    coinSum h k j=∑ y : G,j (orbitIndex h k y) := by
  classical
  unfold coinSum indexCard
  have hm : ∀ y ∈ (Finset.univ:Finset G),orbitIndex h k y∈orbitIndexSet h k := by
    intro y _
    unfold orbitIndexSet
    exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to' hm j]
  apply Finset.sum_congr rfl
  intro i _
  simp

omit [DecidableEq G] in
theorem realCoinSum_sites (h k : G) (j : OrbitIndex h k → ℝ) :
    realCoinSum h k j=∑ y : G,j (orbitIndex h k y) := by
  classical
  unfold realCoinSum indexCard
  have hm : ∀ y ∈ (Finset.univ:Finset G),orbitIndex h k y∈orbitIndexSet h k := by
    intro y _
    unfold orbitIndexSet
    exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to' hm j]
  apply Finset.sum_congr rfl
  intro i _
  simp [nsmul_eq_mul]

omit [DecidableEq G] in
theorem indexCard_orbitSupport (h k u : G) :
    indexCard h k (orbitIndex h k u)=(orbitSupport h k u).card := by
  classical
  unfold indexCard
  congr 1
  ext v
  rw [Finset.mem_filter,mem_orbitSupport]
  simp only [Finset.mem_univ,true_and,orbitIndex_eq]
  exact ⟨fun h' => Relation.EqvGen.symm _ _ h',fun h' => Relation.EqvGen.symm _ _ h'⟩

omit [Fintype G] [DecidableEq G] in
/-- Two integer solutions to the same word equations differ by an exact
orbit-constant integral vector. -/
theorem int_solution_diff_constant (x h : G) (b c d p q : G → ℤ)
    (hp : IntWordEquations x h b c d p) (hq : IntWordEquations x h b c d q)
    (u v : G) (hv : ShiftOrbit h (x*h*x⁻¹) u v) :
    p v-q v=p u-q u := by
  have hr := shift_orbit_constant h (x*h*x⁻¹) (fun y => ((p y-q y:ℤ):ℝ))
    (fun y => by have e₁ := hp.1 y; have e₂ := hq.1 y; exact_mod_cast (show p (h*y)-q (h*y)=p y-q y by omega))
    (fun y => by have e₁ := hp.2 y; have e₂ := hq.2 y; exact_mod_cast (show p (y*(x*h*x⁻¹))-q (y*(x*h*x⁻¹))=p y-q y by omega)) u v hv
  exact_mod_cast hr

omit [Fintype G] [DecidableEq G] in
theorem real_solution_diff_constant (x h : G) (b c d : G → ℤ) (f : G → ℝ) (q : G → ℤ)
    (hf : RealWordEquations x h b c d f) (hq : IntWordEquations x h b c d q)
    (u v : G) (hv : ShiftOrbit h (x*h*x⁻¹) u v) :
    f v-(q v:ℝ)=f u-(q u:ℝ) := by
  have hq' := (casts_word_equations_iff x h b c d q).mpr hq
  exact shift_orbit_constant h (x*h*x⁻¹) (fun y => f y-(q y:ℝ))
    (fun y => by have e₁ := hf.1 y; have e₂ := hq'.1 y; unfold castTable at e₂; linarith)
    (fun y => by have e₁ := hf.2 y; have e₂ := hq'.2 y; unfold castTable at e₂; linarith) u v hv

/-- The finite bounded coin problem on actual orbit indices.
Bounds at all sites of an orbit are equivalent to the intersection interval
of lower and upper bounds; no uniform orbit size is assumed. -/
def BoundedOrbitCoins (x h : G) (b q : G → ℤ) (r : ℤ) : Prop :=
  ∃ j : OrbitIndex h (x*h*x⁻¹) → ℤ,
    (∀ y,-q y≤j (orbitIndex h (x*h*x⁻¹) y) ∧ j (orbitIndex h (x*h*x⁻¹) y)≤b y-q y) ∧
    coinSum h (x*h*x⁻¹) j=r-mass q

def RealOrbitCoins (x h : G) (b q : G → ℤ) (r : ℤ) : Prop :=
  ∃ j : OrbitIndex h (x*h*x⁻¹) → ℝ,
    (∀ y,-(q y:ℝ)≤j (orbitIndex h (x*h*x⁻¹) y) ∧ j (orbitIndex h (x*h*x⁻¹) y)≤(b y:ℝ)-(q y:ℝ)) ∧
    realCoinSum h (x*h*x⁻¹) j=(r:ℝ)-(mass q:ℝ)

/-- Complete positive integer completion iff the bounded orbit-size coin
equation is solvable. Reference q need only satisfy the integer word
differences; its arbitrary per-orbit shifts do not change the criterion. -/
theorem weighted_positive_iff_orbit_coins (x h : G) (b c d q : G → ℤ) (r : ℤ)
    (hne : h≠1) (hq : IntWordEquations x h b c d q) :
    PositiveFeasible (weightedInput x h b r) b c d ↔ BoundedOrbitCoins x h b q r := by
  rw [weighted_positive_iff x h b c d r hne]
  constructor
  · rintro ⟨p,hcap,hm,hp⟩
    let j : OrbitIndex h (x*h*x⁻¹) → ℤ :=
      Quotient.lift (fun y => p y-q y) (fun u v huv => (int_solution_diff_constant x h b c d p q hp hq u v huv).symm)
    have e (y : G) : j (orbitIndex h (x*h*x⁻¹) y)=p y-q y := rfl
    refine ⟨j,?_,?_⟩
    · intro y; rw [e]; constructor <;> have h := hcap y <;> omega
    · rw [coinSum_sites]
      simp only [e,Finset.sum_sub_distrib]
      change mass p-mass q=r-mass q
      rw [hm]
  · rintro ⟨j,hcap,hm⟩
    let p : G → ℤ := fun y => q y+j (orbitIndex h (x*h*x⁻¹) y)
    have hi₁ (y : G) : orbitIndex h (x*h*x⁻¹) (h*y)=orbitIndex h (x*h*x⁻¹) y :=
      (orbitIndex_eq _ _ _ _).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    have hi₂ (y : G) : orbitIndex h (x*h*x⁻¹) (y*(x*h*x⁻¹))=orbitIndex h (x*h*x⁻¹) y :=
      (orbitIndex_eq _ _ _ _).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
    refine ⟨p,?_,?_,?_,?_⟩
    · intro y; dsimp [p]; constructor <;> have h := hcap y <;> omega
    · rw [coinSum_sites] at hm
      simp only [mass,p,Finset.sum_add_distrib]
      change mass q+∑ y : G,j (orbitIndex h (x*h*x⁻¹) y)=r
      omega
    · intro y; dsimp [p]; rw [hi₁]
      have he := hq.1 y; omega
    · intro y; dsimp [p]; rw [hi₂]
      have he := hq.2 y; omega

theorem weighted_real_iff_orbit_coins (x h : G) (b c d q : G → ℤ) (r : ℤ)
    (hne : h≠1) (hq : IntWordEquations x h b c d q) :
    RealFeasible (weightedInput x h b r) b c d ↔ RealOrbitCoins x h b q r := by
  rw [weighted_real_iff x h b c d r hne]
  constructor
  · rintro ⟨f,hcap,hm,hf⟩
    let j : OrbitIndex h (x*h*x⁻¹) → ℝ :=
      Quotient.lift (fun y => f y-(q y:ℝ)) (fun u v huv => (real_solution_diff_constant x h b c d f q hf hq u v huv).symm)
    have e (y : G) : j (orbitIndex h (x*h*x⁻¹) y)=f y-(q y:ℝ) := rfl
    refine ⟨j,?_,?_⟩
    · intro y; rw [e]; constructor <;> have h := hcap y <;> linarith [h.1,h.2]
    · rw [realCoinSum_sites]
      simp only [e,Finset.sum_sub_distrib,hm]
      unfold mass
      norm_cast
  · rintro ⟨j,hcap,hm⟩
    let f : G → ℝ := fun y => (q y:ℝ)+j (orbitIndex h (x*h*x⁻¹) y)
    have hi₁ (y : G) : orbitIndex h (x*h*x⁻¹) (h*y)=orbitIndex h (x*h*x⁻¹) y :=
      (orbitIndex_eq _ _ _ _).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    have hi₂ (y : G) : orbitIndex h (x*h*x⁻¹) (y*(x*h*x⁻¹))=orbitIndex h (x*h*x⁻¹) y :=
      (orbitIndex_eq _ _ _ _).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
    have hq' := (casts_word_equations_iff x h b c d q).mpr hq
    refine ⟨f,?_,?_,?_,?_⟩
    · intro y; dsimp [f]; constructor <;> have h := hcap y <;> linarith [h.1,h.2]
    · rw [realCoinSum_sites] at hm
      simp only [f,Finset.sum_add_distrib]
      rw [←Int.cast_sum]
      change (mass q:ℝ)+∑ y : G,j (orbitIndex h (x*h*x⁻¹) y)=(r:ℝ)
      linarith
    · intro y; dsimp [f]; rw [hi₁]
      have he := hq'.1 y
      unfold castTable at he
      linarith
    · intro y; dsimp [f]; rw [hi₂]
      have he := hq'.2 y
      unfold castTable at he
      linarith

/-- If a real feasible law exists, its pointwise floor is an actual
nonnegative-capacity integer reference for the bounded orbit coin theorem. -/
theorem weighted_real_has_integer_reference (x h : G) (b c d : G → ℤ) (r : ℤ)
    (hne : h≠1) (hr : RealFeasible (weightedInput x h b r) b c d) :
    ∃ q : G → ℤ, (∀ y,0≤q y ∧ q y≤b y) ∧ IntWordEquations x h b c d q ∧
      RealOrbitCoins x h b q r := by
  obtain ⟨f,hcap,_,hw⟩ := (weighted_real_iff x h b c d r hne).mp hr
  obtain ⟨hq,hwords⟩ := floor_potential x h b c d f hcap hw
  exact ⟨fun y => ⌊f y⌋,hq,hwords,(weighted_real_iff_orbit_coins x h b c d _ r hne hwords).mp hr⟩

/-- The complete true relative-lattice weighted two-row hole criterion
in exact real orbit coins, actual signed residue, and integer orbit coins. -/
theorem weighted_hole_iff_coins (x h : G) (b c d q : G → ℤ) (r : ℤ)
    (hne : h≠1) (hq : IntWordEquations x h b c d q) :
    (RealFeasible (weightedInput x h b r) b c d ∧
      SignedFeasible (weightedInput x h b r) b c d ∧
      ¬PositiveFeasible (weightedInput x h b r) b c d) ↔
    RealOrbitCoins x h b q r ∧ (r-mass q) • twistedU h=0 ∧ ¬BoundedOrbitCoins x h b q r := by
  rw [weighted_real_iff_orbit_coins x h b c d q r hne hq,weighted_signed_iff x h b c d q r hq,
    weighted_positive_iff_orbit_coins x h b c d q r hne hq]


/-- All sites of an actual orbit quotient index. -/
def indexSites (h k : G) (i : OrbitIndex h k) : Finset G := by
  classical
  exact Finset.univ.filter (fun y => orbitIndex h k y=i)

omit [DecidableEq G] in
theorem indexSites_nonempty (h k : G) (i : OrbitIndex h k) : (indexSites h k i).Nonempty := by
  classical
  refine Quotient.inductionOn i ?_
  intro y
  refine ⟨y,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

def minOnIndex (h k : G) (q : G → ℤ) (i : OrbitIndex h k) : ℤ := by
  classical
  exact ((indexSites h k i).image q).min' ((indexSites_nonempty h k i).image q)

omit [DecidableEq G] in
theorem minOnIndex_le (h k : G) (q : G → ℤ) (y : G) :
    minOnIndex h k q (orbitIndex h k y)≤q y := by
  classical
  unfold minOnIndex
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨y,by simp [indexSites],rfl⟩

omit [DecidableEq G] in
theorem minOnIndex_attained (h k : G) (q : G → ℤ) (i : OrbitIndex h k) :
    ∃ y : G, orbitIndex h k y=i ∧ q y=minOnIndex h k q i := by
  classical
  have h := Finset.min'_mem ((indexSites h k i).image q) ((indexSites_nonempty h k i).image q)
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
  exact ⟨y,by simpa [indexSites] using hy,he⟩

def normalizedPotential (h k : G) (q : G → ℤ) : G → ℤ :=
  fun y => q y-minOnIndex h k q (orbitIndex h k y)

def ZeroOnEveryOrbit (h k : G) (q : G → ℤ) : Prop :=
  ∀ i : OrbitIndex h k, ∃ y : G, orbitIndex h k y=i ∧ q y=0

def OrbitCapacity (h k : G) (b q : G → ℤ) (i : OrbitIndex h k) : ℤ :=
  minOnIndex h k (b-q) i

omit [DecidableEq G] in
theorem normalized_potential_properties (x h : G) (b c d q : G → ℤ)
    (hcap : ∀ y,0≤q y ∧ q y≤b y) (hw : IntWordEquations x h b c d q) :
    let p := normalizedPotential h (x*h*x⁻¹) q
    (∀ y,0≤p y ∧ p y≤b y) ∧ ZeroOnEveryOrbit h (x*h*x⁻¹) p ∧
    IntWordEquations x h b c d p := by
  dsimp
  let k := x*h*x⁻¹
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    unfold normalizedPotential
    have le := minOnIndex_le h k q y
    obtain ⟨z,_,hz⟩ := minOnIndex_attained h k q (orbitIndex h k y)
    have hmin : 0≤minOnIndex h k q (orbitIndex h k y) := by rw [←hz]; exact (hcap z).1
    exact ⟨sub_nonneg.mpr le,(sub_le_self _ hmin).trans (hcap y).2⟩
  · intro i
    obtain ⟨y,hy,he⟩ := minOnIndex_attained h k q i
    refine ⟨y,hy,?_⟩
    unfold normalizedPotential
    rw [hy,←he,sub_self]
  · intro y
    have hi : orbitIndex h k (h*y)=orbitIndex h k y :=
      (orbitIndex_eq _ _ _ _).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl)))
    unfold normalizedPotential
    dsimp [k] at hi
    rw [hi]
    have he := hw.1 y
    omega
  · intro y
    have hi : orbitIndex h k (y*k)=orbitIndex h k y :=
      (orbitIndex_eq _ _ _ _).mpr (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr rfl)))
    unfold normalizedPotential
    dsimp [k] at hi
    rw [hi]
    have he := hw.2 y
    omega

omit [DecidableEq G] in
theorem capacity_nonnegative (h k : G) (b q : G → ℤ) (hcap : ∀ y,0≤q y ∧ q y≤b y)
    (i : OrbitIndex h k) : 0≤OrbitCapacity h k b q i := by
  obtain ⟨y,_,he⟩ := minOnIndex_attained h k (b-q) i
  unfold OrbitCapacity
  rw [←he]
  exact sub_nonneg.mpr (hcap y).2

omit [DecidableEq G] in
/-- Integer bounds at every site are precisely the orbit capacity interval
once the integer reference potential is normalized to zero on each orbit. -/
theorem normalized_bounded_coins (x h : G) (b q : G → ℤ) (r : ℤ)
    (hcap : ∀ y,0≤q y ∧ q y≤b y) (hz : ZeroOnEveryOrbit h (x*h*x⁻¹) q) :
    BoundedOrbitCoins x h b q r ↔
    ∃ j : OrbitIndex h (x*h*x⁻¹) → ℤ,
      (∀ i,0≤j i ∧ j i≤OrbitCapacity h (x*h*x⁻¹) b q i) ∧
      coinSum h (x*h*x⁻¹) j=r-mass q := by
  constructor
  · rintro ⟨j,hj,hs⟩
    refine ⟨j,?_,hs⟩
    intro i
    obtain ⟨y,hy,hq⟩ := hz i
    obtain ⟨z,hz',he⟩ := minOnIndex_attained h (x*h*x⁻¹) (b-q) i
    have e₁ := (hj y).1
    rw [hy,hq,neg_zero] at e₁
    have e₂ := (hj z).2
    rw [hz'] at e₂
    exact ⟨e₁,by unfold OrbitCapacity; rw [←he]; exact e₂⟩
  · rintro ⟨j,hj,hs⟩
    refine ⟨j,?_,hs⟩
    intro y
    obtain ⟨h0,h1⟩ := hj (orbitIndex h (x*h*x⁻¹) y)
    refine ⟨by have e := (hcap y).1; omega,?_⟩
    exact h1.trans (minOnIndex_le h (x*h*x⁻¹) (b-q) y)

omit [DecidableEq G] in
theorem normalized_real_coins (x h : G) (b q : G → ℤ) (r : ℤ)
    (hcap : ∀ y,0≤q y ∧ q y≤b y) (hz : ZeroOnEveryOrbit h (x*h*x⁻¹) q) :
    RealOrbitCoins x h b q r ↔
    ∃ j : OrbitIndex h (x*h*x⁻¹) → ℝ,
      (∀ i,0≤j i ∧ j i≤(OrbitCapacity h (x*h*x⁻¹) b q i:ℝ)) ∧
      realCoinSum h (x*h*x⁻¹) j=(r:ℝ)-(mass q:ℝ) := by
  constructor
  · rintro ⟨j,hj,hs⟩
    refine ⟨j,?_,hs⟩
    intro i
    obtain ⟨y,hy,hq⟩ := hz i
    obtain ⟨z,hz',he⟩ := minOnIndex_attained h (x*h*x⁻¹) (b-q) i
    have e₁ := (hj y).1
    rw [hy,hq] at e₁
    have e₂ := (hj z).2
    rw [hz'] at e₂
    refine ⟨by simpa using e₁,?_⟩
    unfold OrbitCapacity
    rw [←he]
    change j i≤((b z-q z:ℤ):ℝ)
    push_cast
    exact e₂
  · rintro ⟨j,hj,hs⟩
    refine ⟨j,?_,hs⟩
    intro y
    obtain ⟨h0,h1⟩ := hj (orbitIndex h (x*h*x⁻¹) y)
    have hq : (0:ℝ)≤(q y:ℝ) := by exact_mod_cast (hcap y).1
    refine ⟨by linarith,?_⟩
    apply h1.trans
    have he := minOnIndex_le h (x*h*x⁻¹) (b-q) y
    unfold OrbitCapacity
    exact_mod_cast he

omit [DecidableEq G] in
theorem realCoinSum_cast (h k : G) (j : OrbitIndex h k → ℤ) :
    realCoinSum h k (fun i => (j i:ℝ))=(coinSum h k j:ℝ) := by
  unfold realCoinSum coinSum
  push_cast
  rfl

omit [DecidableEq G] in
/-- The exact real coin interval after normalization, with no integrality
relaxation of the capacity endpoints. -/
theorem normalized_real_coin_interval (x h : G) (b q : G → ℤ) (r : ℤ)
    (hcap : ∀ y,0≤q y ∧ q y≤b y) (hz : ZeroOnEveryOrbit h (x*h*x⁻¹) q) :
    RealOrbitCoins x h b q r ↔
    0≤r-mass q ∧ r-mass q≤coinSum h (x*h*x⁻¹) (OrbitCapacity h (x*h*x⁻¹) b q) := by
  rw [normalized_real_coins x h b q r hcap hz]
  let k := x*h*x⁻¹
  let C := OrbitCapacity h k b q
  let T := coinSum h k C
  let R := r-mass q
  change (∃ j : OrbitIndex h k → ℝ,(∀ i,0≤j i ∧ j i≤(C i:ℝ)) ∧ realCoinSum h k j=(r:ℝ)-(mass q:ℝ)) ↔
    0≤R ∧ R≤T
  constructor
  · rintro ⟨j,hj,hs⟩
    have lower : 0≤realCoinSum h k j := by
      unfold realCoinSum
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hj i).1)
    have upper : realCoinSum h k j≤realCoinSum h k (fun i => (C i:ℝ)) := by
      unfold realCoinSum
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hj i).2 (by positivity))
    rw [hs,realCoinSum_cast] at upper
    rw [hs] at lower
    change (r:ℝ)-(mass q:ℝ)≤(T:ℝ) at upper
    have e : (R:ℝ)=(r:ℝ)-(mass q:ℝ) := by dsimp [R]; push_cast; rfl
    rw [←e] at lower upper
    exact ⟨by exact_mod_cast lower,by exact_mod_cast upper⟩
  · rintro ⟨h0,h1⟩
    by_cases hT : T=0
    · have hR : R=0 := by omega
      refine ⟨0,?_,?_⟩
      · intro i
        exact ⟨le_rfl,by change (0:ℝ)≤(C i:ℝ); exact_mod_cast capacity_nonnegative h k b q hcap i⟩
      · unfold realCoinSum
        simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
        dsimp [R] at hR
        have e : r=mass q := sub_eq_zero.mp hR
        rw [e,sub_self]
    · have hTpos : 0<T := by omega
      have hTpos' : (0:ℝ)<(T:ℝ) := by exact_mod_cast hTpos
      let t : ℝ := (R:ℝ)/(T:ℝ)
      have t0 : 0≤t := by dsimp [t]; exact div_nonneg (by exact_mod_cast h0) (by linarith)
      have t1 : t≤1 := by
        dsimp [t]
        apply (div_le_iff₀ hTpos').mpr
        simpa using (show (R:ℝ)≤(T:ℝ) by exact_mod_cast h1)
      refine ⟨fun i => t*(C i:ℝ),?_,?_⟩
      · intro i
        have hC : (0:ℝ)≤(C i:ℝ) := by exact_mod_cast capacity_nonnegative h k b q hcap i
        exact ⟨mul_nonneg t0 hC,by simpa using mul_le_mul_of_nonneg_right t1 hC⟩
      · have e : realCoinSum h k (fun i => t*(C i:ℝ))=t*realCoinSum h k (fun i => (C i:ℝ)) := by
          unfold realCoinSum
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [e,realCoinSum_cast]
        change t*(T:ℝ)=_
        dsimp [t,R]
        push_cast
        field_simp

/-- The normalized floor of any feasible real law supplies a bounded
integer reference, and every orbit has a site of zero potential. -/
theorem weighted_real_has_normalized_reference (x h : G) (b c d : G → ℤ) (r : ℤ)
    (hne : h≠1) (hr : RealFeasible (weightedInput x h b r) b c d) :
    ∃ q : G → ℤ, (∀ y,0≤q y ∧ q y≤b y) ∧ ZeroOnEveryOrbit h (x*h*x⁻¹) q ∧
      IntWordEquations x h b c d q ∧
      0≤r-mass q ∧ r-mass q≤coinSum h (x*h*x⁻¹) (OrbitCapacity h (x*h*x⁻¹) b q) := by
  obtain ⟨q,hcap,hw,_⟩ := weighted_real_has_integer_reference x h b c d r hne hr
  obtain ⟨hp,hz,hword⟩ := normalized_potential_properties x h b c d q hcap hw
  let p := normalizedPotential h (x*h*x⁻¹) q
  have hc := (weighted_real_iff_orbit_coins x h b c d p r hne hword).mp hr
  exact ⟨p,hp,hz,hword,(normalized_real_coin_interval x h b p r hp hz).mp hc⟩

/-- Complete normalized arbitrary-weight hole criterion with explicit
continuous interval, actual signed moment, and bounded integer coin sum. -/
theorem weighted_normalized_hole_iff (x h : G) (b c d q : G → ℤ) (r : ℤ)
    (hne : h≠1) (hcap : ∀ y,0≤q y ∧ q y≤b y)
    (hz : ZeroOnEveryOrbit h (x*h*x⁻¹) q) (hw : IntWordEquations x h b c d q) :
    (RealFeasible (weightedInput x h b r) b c d ∧ SignedFeasible (weightedInput x h b r) b c d ∧
      ¬PositiveFeasible (weightedInput x h b r) b c d) ↔
    (0≤r-mass q ∧ r-mass q≤coinSum h (x*h*x⁻¹) (OrbitCapacity h (x*h*x⁻¹) b q)) ∧
    (r-mass q) • twistedU h=0 ∧
    ¬∃ j : OrbitIndex h (x*h*x⁻¹) → ℤ,
      (∀ i,0≤j i ∧ j i≤OrbitCapacity h (x*h*x⁻¹) b q i) ∧
      coinSum h (x*h*x⁻¹) j=r-mass q := by
  rw [weighted_hole_iff_coins x h b c d q r hne hw,normalized_real_coin_interval x h b q r hcap hz,
    normalized_bounded_coins x h b q r hcap hz]


/-- Complete true-hole criterion with no supplied reference potential:
the integer reference is obtained from any real lift by normalized floor. -/
theorem weighted_full_hole_iff (x h : G) (b c d : G → ℤ) (r : ℤ) (hne : h≠1) :
    (RealFeasible (weightedInput x h b r) b c d ∧ SignedFeasible (weightedInput x h b r) b c d ∧
      ¬PositiveFeasible (weightedInput x h b r) b c d) ↔
    ∃ q : G → ℤ, (∀ y,0≤q y ∧ q y≤b y) ∧ ZeroOnEveryOrbit h (x*h*x⁻¹) q ∧
      IntWordEquations x h b c d q ∧
      (0≤r-mass q ∧ r-mass q≤coinSum h (x*h*x⁻¹) (OrbitCapacity h (x*h*x⁻¹) b q)) ∧
      (r-mass q) • twistedU h=0 ∧
      ¬∃ j : OrbitIndex h (x*h*x⁻¹) → ℤ,
        (∀ i,0≤j i ∧ j i≤OrbitCapacity h (x*h*x⁻¹) b q i) ∧
        coinSum h (x*h*x⁻¹) j=r-mass q := by
  constructor
  · intro hh
    obtain ⟨q,hcap,hz,hw,_⟩ := weighted_real_has_normalized_reference x h b c d r hne hh.1
    exact ⟨q,hcap,hz,hw,(weighted_normalized_hole_iff x h b c d q r hne hcap hz hw).mp hh⟩
  · rintro ⟨q,hcap,hz,hw,hh⟩
    exact (weighted_normalized_hole_iff x h b c d q r hne hcap hz hw).mpr hh


end
end D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion
