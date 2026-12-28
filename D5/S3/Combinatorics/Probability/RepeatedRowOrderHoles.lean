/- GID: D5/S3/Combinatorics/Probability/RepeatedRowOrderHoles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/RepeatedRowOrderHoles
   mirror-E: none(waiver:finite-group-repeated-row-positive-completion)
   anchors: []
   utility: none
   digest: Arbitrary-degree repeated-row semigroup holes from two exact word invariances and twisted group obstruction. -/
import D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.GlobalOrderDefect
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal

noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def mass (b : G → ℤ) : ℤ := ∑ y : G,b y

def rowTable (x : G) (b : G → ℤ) : G × G → ℤ :=
  push (fun y => (x,y)) b

def repeatedInput (x h : G) (b : G → ℤ) : G → ℤ :=
  (mass b-1) • delta x+delta (x*h)

omit [Group G] in
theorem rowTable_eval (x z y : G) (b : G → ℤ) :
    rowTable x b (z,y)=if z=x then b y else 0 := by
  unfold rowTable push
  by_cases hz : z=x
  · subst z; simp
  · have he : x≠z := Ne.symm hz
    simp [he,hz]

omit [Group G] in
theorem rowTable_nonnegative (x : G) (b : G → ℤ) (hb : ∀ y, 0≤b y) :
    ∀ p, 0≤rowTable x b p := by
  rintro ⟨z,y⟩
  rw [rowTable_eval]
  split <;> simp_all

omit [Group G] in
theorem rowTable_left (x : G) (b : G → ℤ) :
    left (rowTable x b)=mass b • delta x := by
  unfold left rowTable
  rw [push_comp]
  ext z
  by_cases hz : z=x
  · subst z; simp [push,mass,delta]
  · simp [push,mass,delta,hz,Ne.symm hz]

omit [Group G] in
theorem rowTable_right (x : G) (b : G → ℤ) :
    right (rowTable x b)=b := by
  unfold right rowTable
  rw [push_comp]
  ext z
  simp [push]

theorem rowTable_forward (x : G) (b : G → ℤ) :
    product (rowTable x b)=push (fun y => x*y) b := by
  unfold product rowTable
  rw [push_comp]
  rfl

theorem rowTable_reverse (x : G) (b : G → ℤ) :
    reverseProduct (rowTable x b)=push (fun y => y*x) b := by
  unfold reverseProduct rowTable
  rw [push_comp]
  rfl

theorem total_repeatedInput (x h : G) (b : G → ℤ) :
    (∑ z : G,repeatedInput x h b z)=mass b := by
  unfold repeatedInput
  simp [Finset.sum_add_distrib,←Finset.mul_sum,total_delta]

theorem forward_row_invariance (x h : G) (b : G → ℤ)
    (hi : push (fun y => h*y) b=b) :
    product (rowTable (x*h) b)=product (rowTable x b) := by
  rw [rowTable_forward,rowTable_forward]
  calc
    push (fun y => (x*h)*y) b = push ((fun y => x*y) ∘ (fun y => h*y)) b := by
      congr 1; funext y; simp [mul_assoc]
    _ = push (fun y => x*y) (push (fun y => h*y) b) := by rw [push_comp]
    _ = _ := by rw [hi]

theorem reverse_row_invariance (x h : G) (b : G → ℤ)
    (hi : push (fun y => y*(x*h*x⁻¹)) b=b) :
    reverseProduct (rowTable (x*h) b)=reverseProduct (rowTable x b) := by
  rw [rowTable_reverse,rowTable_reverse]
  calc
    push (fun y => y*(x*h)) b = push ((fun y => y*x) ∘ (fun y => y*(x*h*x⁻¹))) b := by
      congr 1; funext y; simp only [Function.comp_apply]; group
    _ = push (fun y => y*x) (push (fun y => y*(x*h*x⁻¹)) b) := by rw [push_comp]
    _ = _ := by rw [hi]

omit [Group G] [DecidableEq G] in
theorem moment_add_local {A : Type*} [AddCommGroup A] (U : G → A) (a b : G → ℤ) :
    moment U (a+b)=moment U a+moment U b := by
  simp [moment,add_zsmul,Finset.sum_add_distrib]

omit [Group G] [DecidableEq G] in
theorem moment_zsmul_local {A : Type*} [AddCommGroup A] (U : G → A) (k : ℤ) (b : G → ℤ) :
    moment U (k • b)=k • moment U b := by
  unfold moment
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [←mul_zsmul]
  rfl

theorem moment_repeatedInput {A : Type*} [AddCommGroup A] (U : G → A) (x h : G) (b : G → ℤ) :
    moment U (repeatedInput x h b)=(mass b-1) • U x+U (x*h) := by
  rw [repeatedInput,moment_add_local,moment_zsmul_local,moment_delta_generic,moment_delta_generic]

/-- The signed obstruction is independent of the second marginal and its mass:
it is the same zero-wedge group lift tested by the degree-two rectangle. -/
theorem repeated_omega (x h : G) (b : G → ℤ) :
    omega twistedU twistedK (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))=
      -twistedU h-twistedS (wedge x h) := by
  have base := omega_zero twistedU twistedK (twisted_order_relation (G:=G)) (rowTable x b)
  rw [rowTable_left,rowTable_right] at base
  unfold omega at base ⊢
  rw [moment_zsmul_local,moment_delta_generic] at base
  rw [moment_repeatedInput]
  have hd := twistedU_defect (G:=G) x h
  unfold defect at hd
  have he : (mass b-1) • twistedU x=mass b • twistedU x-twistedU x := by
    rw [sub_zsmul,one_zsmul]
    abel
  rw [he]
  calc
    _ = (-(mass b • twistedU x)-moment twistedU b+
      moment (fun g => twistedU g-twistedK g) (product (rowTable x b))+
      moment twistedK (reverseProduct (rowTable x b)))+
      (twistedU x-twistedU (x*h)) := by abel
    _ = twistedU x-twistedU (x*h) := by
      rw [base,zero_add]
    _ = -(twistedU (x*h)-twistedU x-twistedU h)-twistedU h := by abel
    _ = _ := by rw [hd]; abel

theorem repeated_omega_zero_iff (x h : G) (b : G → ℤ) :
    omega twistedU twistedK (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))=0 ↔ twistedU h=0 := by
  rw [repeated_omega,←rectangle_omega x (1:G) h,rectangle_omega_zero_iff]

theorem repeated_class (x : G) (b : G → ℤ) :
    push classRep (product (rowTable x b))=push classRep (reverseProduct (rowTable x b)) := by
  apply product_readout_eq
  intro u v
  apply classRep_eq
  exact isConj_iff.mpr ⟨u⁻¹,by group⟩

theorem repeated_signed_iff (x h : G) (b : G → ℤ) :
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ↔ twistedU h=0 := by
  unfold SignedFeasible ActualReads
  rw [actual_face4_complete_twisted,total_repeatedInput,repeated_class,repeated_omega_zero_iff]
  have h₁ : (∑ z : G,product (rowTable x b) z)=mass b := by
    rw [total_product,←total_right,rowTable_right]; rfl
  have h₂ : (∑ z : G,reverseProduct (rowTable x b) z)=mass b := by
    rw [total_reverse,←total_right,rowTable_right]; rfl
  simp [mass,h₁,h₂]

def castLaw (w : G × G → ℤ) : G × G → ℝ := fun p => (w p:ℝ)

omit [Group G] in
theorem real_cast_left (w : G × G → ℤ) :
    realPush Prod.fst (castLaw w)=(fun z => (left w z:ℝ)) := by
  funext z
  exact realPush_cast Prod.fst w z

omit [Group G] in
theorem real_cast_right (w : G × G → ℤ) :
    realPush Prod.snd (castLaw w)=(fun z => (right w z:ℝ)) := by
  funext z
  exact realPush_cast Prod.snd w z

theorem real_cast_forward (w : G × G → ℤ) :
    realPush (fun p : G × G => p.1*p.2) (castLaw w)=(fun z => (product w z:ℝ)) := by
  funext z
  exact realPush_cast _ w z

theorem real_cast_reverse (w : G × G → ℤ) :
    realPush (fun p : G × G => p.2*p.1) (castLaw w)=(fun z => (reverseProduct w z:ℝ)) := by
  funext z
  exact realPush_cast _ w z

omit [Group G] [Fintype G] in
theorem cast_zdelta (k : ℤ) (a z : G) :
    ((k • delta a) z:ℝ)=(k:ℝ)*realDelta a z := by
  simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,delta,realDelta]
  split <;> simp_all

theorem cast_repeatedInput (x h : G) (b : G → ℤ) :
    (fun z => (repeatedInput x h b z:ℝ))=
      ((mass b:ℝ)-1) • realDelta x+realDelta (x*h) := by
  ext z
  unfold repeatedInput
  simp only [Pi.add_apply,Int.cast_add,Pi.smul_apply,smul_eq_mul]
  unfold delta realDelta
  split <;> simp

omit [Group G] in
theorem real_row_left (x : G) (b : G → ℤ) :
    realPush Prod.fst (castLaw (rowTable x b))=(mass b:ℝ) • realDelta x := by
  rw [real_cast_left,rowTable_left]
  ext z
  rw [cast_zdelta]
  rfl

def repeatedRealLaw (x h : G) (b : G → ℤ) : G × G → ℝ :=
  (1-(1:ℝ)/(mass b:ℝ)) • castLaw (rowTable x b)+
    ((1:ℝ)/(mass b:ℝ)) • castLaw (rowTable (x*h) b)

/-- Invariant second marginal makes the two single-row endpoint observations
identical on both product orders. Their indicated mixture is an actual real
nonnegative law, with precisely one unit moved to the second row. -/
theorem repeated_real_feasible (x h : G) (b : G → ℤ)
    (hb : ∀ y,0≤b y) (hm : 0<mass b)
    (hf : push (fun y => h*y) b=b)
    (hr : push (fun y => y*(x*h*x⁻¹)) b=b) :
    RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) := by
  have hm0 : (0:ℝ)<(mass b:ℝ) := by exact_mod_cast hm
  have hm1 : (1:ℝ)≤(mass b:ℝ) := by exact_mod_cast (show (1:ℤ)≤mass b by omega)
  have hu : 0≤(1:ℝ)/(mass b:ℝ) := by positivity
  have hu' : (1:ℝ)/(mass b:ℝ)≤1 := by
    apply (div_le_iff₀ hm0).mpr
    simpa using hm1
  refine ⟨repeatedRealLaw x h b,?_,?_,?_,?_,?_⟩
  · intro p
    have h₁ : (0:ℝ)≤(rowTable x b p:ℝ) := by exact_mod_cast rowTable_nonnegative x b hb p
    have h₂ : (0:ℝ)≤(rowTable (x*h) b p:ℝ) := by exact_mod_cast rowTable_nonnegative (x*h) b hb p
    unfold repeatedRealLaw castLaw
    change 0≤(1-1/(mass b:ℝ))*(rowTable x b p:ℝ)+(1/(mass b:ℝ))*(rowTable (x*h) b p:ℝ)
    exact add_nonneg (mul_nonneg (by linarith) h₁) (mul_nonneg hu h₂)
  · unfold repeatedRealLaw
    rw [realPush_add,realPush_smul,realPush_smul,real_row_left,real_row_left,cast_repeatedInput]
    ext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
  · unfold repeatedRealLaw
    rw [realPush_add,realPush_smul,realPush_smul,real_cast_right,real_cast_right,rowTable_right,rowTable_right]
    ext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · unfold repeatedRealLaw
    rw [realPush_add,realPush_smul,realPush_smul,real_cast_forward,real_cast_forward,forward_row_invariance x h b hf]
    ext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · unfold repeatedRealLaw
    rw [realPush_add,realPush_smul,realPush_smul,real_cast_reverse,real_cast_reverse,reverse_row_invariance x h b hr]
    ext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring


omit [Group G] in
theorem integer_left_row (w : G × G → ℤ) (x : G) :
    left w x=∑ y : G,w (x,y) := by
  unfold left push
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp

omit [Group G] in
theorem integer_right_col (w : G × G → ℤ) (y : G) :
    right w y=∑ x : G,w (x,y) := by
  unfold right push
  rw [Fintype.sum_prod_type]
  simp

omit [Group G] in
theorem int_sum_two_support (f : G → ℤ) (a b : G) (hab : a≠b)
    (hf : ∀ z,z≠a → z≠b → f z=0) :
    (∑ z : G,f z)=f a+f b := by
  have he : (∑ z ∈ ({a,b}:Finset G), f z)=∑ z : G,f z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    apply hf
    · intro h; apply hz; simp [h]
    · intro h; apply hz; simp [h]
  rw [←he]
  simp [hab]

omit [Group G] in
theorem unit_integer_row (f : G → ℤ) (hf : ∀ z,0≤f z)
    (ht : (∑ z : G,f z)=1) : ∃ y,f=delta y := by
  have exists_pos : ∃ y, 0<f y := by
    by_contra! h
    have hz (z : G) : f z=0 := le_antisymm (h z) (hf z)
    simp [hz] at ht
  obtain ⟨y,hy⟩ := exists_pos
  have le : f y≤∑ z : G,f z := Finset.single_le_sum (fun z _ => hf z) (Finset.mem_univ y)
  have ey : f y=1 := by omega
  have hz : (∑ z ∈ Finset.univ.erase y,f z)=0 := by
    have e := Finset.sum_erase_add Finset.univ f (Finset.mem_univ y)
    rw [ey,ht] at e
    omega
  refine ⟨y,?_⟩
  funext z
  by_cases h : z=y
  · subst z; simp [delta,ey]
  · have le' : f z≤∑ z ∈ Finset.univ.erase y,f z :=
      Finset.single_le_sum (fun r _ => hf r) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ z⟩)
    rw [hz] at le'
    simp [delta,h,le_antisymm le' (hf z)]

/-- Any nonnegative integer law with the prescribed input marginals is
necessarily obtained by moving one literal column cell from the first row
to the second row. -/
theorem repeated_integer_transfer (w : G × G → ℤ) (x h : G) (b : G → ℤ)
    (hne : h≠1) (hw : ∀ p,0≤w p) (ha : left w=repeatedInput x h b) (hb : right w=b) :
    ∃ y, w=rowTable x b-delta (x,y)+delta (x*h,y) := by
  have hx : x≠x*h := by
    intro he; apply hne; apply mul_left_cancel (a:=x); simpa using he.symm
  have hz (z y : G) (h0 : z≠x) (h1 : z≠x*h) : w (z,y)=0 := by
    have hleft : (∑ t : G,w (z,t))=0 := by
      rw [←integer_left_row,ha]
      simp [repeatedInput,delta,h0,h1]
    have le : w (z,y)≤∑ t : G,w (z,t) :=
      Finset.single_le_sum (fun t _ => hw (z,t)) (Finset.mem_univ y)
    rw [hleft] at le
    exact le_antisymm le (hw _)
  have hrow : (∑ y : G,w (x*h,y))=1 := by
    rw [←integer_left_row,ha]
    simp [repeatedInput,delta,Ne.symm hx]
  obtain ⟨y,hy⟩ := unit_integer_row (fun t => w (x*h,t)) (fun t => hw _) hrow
  have hc (t : G) : w (x,t)+w (x*h,t)=b t := by
    rw [←int_sum_two_support (fun z => w (z,t)) x (x*h) hx (fun z h0 h1 => hz z t h0 h1),←integer_right_col,hb]
  have hmain (t : G) : w (x,t)=b t-delta y t := by
    have e := hc t
    rw [show w (x*h,t)=delta y t by exact congrFun hy t] at e
    omega
  refine ⟨y,?_⟩
  funext p
  rcases p with ⟨z,t⟩
  by_cases h0 : z=x
  · subst z
    simp [rowTable_eval,hmain,delta,Prod.mk.injEq,hx]
  · by_cases h1 : z=x*h
    · subst z
      have e := congrFun hy t
      simpa [rowTable_eval,delta,Prod.mk.injEq,Ne.symm hx] using e
    · simp [rowTable_eval,delta,Prod.mk.injEq,h0,h1,hz z t h0 h1]

/-- The changed singleton row shifts one product atom to a distinct label,
so the original forward word cannot survive any nonnegative integer lift. -/
theorem repeated_no_positive (x h : G) (b : G → ℤ) (hne : h≠1) :
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) := by
  rintro ⟨w,hw,ha,hb,hc,_⟩
  have ea : left w=repeatedInput x h b := by funext z; rw [←face4_zero]; exact ha z
  have eb : right w=b := by funext z; rw [←face4_one]; exact hb z
  have ec : product w=product (rowTable x b) := by funext z; rw [←face4_two]; exact hc z
  obtain ⟨y,hy⟩ := repeated_integer_transfer w x h b hne hw ea eb
  rw [hy] at ec
  unfold product at ec
  simp only [push_as_hom,map_sub,map_add] at ec
  simp only [←push_as_hom,push_delta] at ec
  have hdiff : x*y≠(x*h)*y := by
    intro he
    apply hne
    have he' : x=x*h := mul_right_cancel he
    apply mul_left_cancel (a:=x)
    simpa using he'.symm
  have he := congrFun ec (x*y)
  simp [delta,hdiff] at he

theorem repeated_relative_hole_iff (x h : G) (b : G → ℤ)
    (hne : h≠1) (hb : ∀ y,0≤b y) (hm : 0<mass b)
    (hf : push (fun y => h*y) b=b)
    (hr : push (fun y => y*(x*h*x⁻¹)) b=b) :
    (RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))) ↔ twistedU h=0 := by
  constructor
  · intro h'; exact (repeated_signed_iff x h b).mp h'.2.1
  · intro h'
    exact ⟨repeated_real_feasible x h b hb hm hf hr,(repeated_signed_iff x h b).mpr h',repeated_no_positive x h b hne⟩


/-- A real table concentrated on one row. -/
def rowReal (x : G) (f : G → ℝ) (p : G × G) : ℝ :=
  if p.1=x then f p.2 else 0

omit [Group G] in
theorem rowReal_left (x : G) (f : G → ℝ) :
    realPush Prod.fst (rowReal x f)=(∑ y : G,f y) • realDelta x := by
  ext z
  rw [real_left]
  unfold rowSum rowReal realDelta
  by_cases hz : z=x <;> simp [hz]

omit [Group G] in
theorem rowReal_right (x : G) (f : G → ℝ) :
    realPush Prod.snd (rowReal x f)=f := by
  ext z
  rw [real_right]
  unfold colSum rowReal
  simp

theorem rowReal_forward (x : G) (f : G → ℝ) :
    realPush (fun p : G × G => p.1*p.2) (rowReal x f)=realPush (fun y => x*y) f := by
  funext z
  unfold realPush rowReal
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single x]
  · simp
  · intro t _ ht; simp [ht]
  · intro ht; exact (ht (Finset.mem_univ x)).elim

theorem rowReal_reverse (x : G) (f : G → ℝ) :
    realPush (fun p : G × G => p.2*p.1) (rowReal x f)=realPush (fun y => y*x) f := by
  funext z
  unfold realPush rowReal
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single x]
  · simp
  · intro t _ ht; simp [ht]
  · intro ht; exact (ht (Finset.mem_univ x)).elim

omit [Group G] in
theorem cast_rowTable (x : G) (b : G → ℤ) :
    castLaw (rowTable x b)=rowReal x (fun y => (b y:ℝ)) := by
  funext p
  rcases p with ⟨z,y⟩
  unfold castLaw rowReal
  rw [rowTable_eval]
  split <;> simp

theorem realPush_left_mul (x : G) (f : G → ℝ) (y : G) :
    realPush (fun z => x*z) f (x*y)=f y := by
  unfold realPush
  simp

theorem realPush_right_mul (x : G) (f : G → ℝ) (y : G) :
    realPush (fun z => z*x) f (y*x)=f y := by
  unfold realPush
  simp

variable {X : Type*} [Fintype X] {Y : Type*} [DecidableEq Y]
theorem realPush_sub_local (f : X → Y) (a b : X → ℝ) :
    realPush f (a-b)=realPush f a-realPush f b := by
  ext z
  simp only [realPush,Pi.sub_apply,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

/-- The exact fractional mass on the singleton row: capacity, total one,
and invariance under the two commuting translations. -/
def ShiftAllocation (x h : G) (b : G → ℤ) (f : G → ℝ) : Prop :=
  (∀ y,0≤f y ∧ f y≤(b y:ℝ)) ∧
  (∑ y : G,f y)=1 ∧
  (∀ y,f (h*y)=f y) ∧
  (∀ y,f (y*(x*h*x⁻¹))=f y)

theorem shift_forward_eq (x h : G) (f : G → ℝ) (hf : ∀ y,f (h*y)=f y) :
    realPush (fun y => (x*h)*y) f=realPush (fun y => x*y) f := by
  ext z
  let y := (x*h)⁻¹*z
  have h₁ : (x*h)*y=z := by dsimp [y]; group
  have h₂ : x*(h*y)=z := by rw [←h₁]; group
  conv_lhs => rw [←h₁]
  conv_rhs => rw [←h₂]
  rw [realPush_left_mul,realPush_left_mul,hf]

theorem shift_reverse_eq (x h : G) (f : G → ℝ)
    (hf : ∀ y,f (y*(x*h*x⁻¹))=f y) :
    realPush (fun y => y*(x*h)) f=realPush (fun y => y*x) f := by
  ext z
  let y := z*(x*h)⁻¹
  have h₁ : y*(x*h)=z := by dsimp [y]; group
  have h₂ : (y*(x*h*x⁻¹))*x=z := by rw [←h₁]; group
  conv_lhs => rw [←h₁]
  conv_rhs => rw [←h₂]
  rw [realPush_right_mul,realPush_right_mul,hf]

/-- Arbitrary second marginal, not necessarily invariant: precisely the
singleton-row submeasure must be invariant. This is a necessary and sufficient
description of every possible fractional law for the baseline target. -/
theorem real_feasible_iff_shift_allocation (x h : G) (b : G → ℤ) (hne : h≠1) :
    RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ↔
    ∃ f : G → ℝ, ShiftAllocation x h b f := by
  have hx : x≠x*h := by
    intro he; apply hne; apply mul_left_cancel (a:=x); simpa using he.symm
  constructor
  · rintro ⟨v,hv,ha,hb,hc,hd⟩
    let f : G → ℝ := fun y => v (x*h,y)
    have zeros (z y : G) (h0 : z≠x) (h1 : z≠x*h) : v (z,y)=0 := by
      have hs : rowSum v z=0 := by
        rw [←real_left,ha,cast_repeatedInput]
        simp [realDelta,h0,h1]
      have le : v (z,y)≤rowSum v z := by
        unfold rowSum
        exact Finset.single_le_sum (fun t _ => hv (z,t)) (Finset.mem_univ y)
      rw [hs] at le
      exact le_antisymm le (hv _)
    have hf1 : (∑ y : G,f y)=1 := by
      change rowSum v (x*h)=1
      rw [←real_left,ha,cast_repeatedInput]
      simp [realDelta,Ne.symm hx]
    have col (y : G) : v (x,y)+f y=(b y:ℝ) := by
      change v (x,y)+v (x*h,y)=(b y:ℝ)
      rw [←sum_two_support (fun z => v (z,y)) x (x*h) hx (fun z h0 h1 => zeros z y h0 h1)]
      change colSum v y=_
      rw [←real_right,hb]
    have fcap (y : G) : 0≤f y ∧ f y≤(b y:ℝ) :=
      ⟨hv _,by linarith [col y,hv (x,y)]⟩
    have vx (y : G) : v (x,y)=(b y:ℝ)-f y := by linarith [col y]
    let bc : G → ℝ := fun y => (b y:ℝ)
    have decomp : v=rowReal x (bc-f)+rowReal (x*h) f := by
      funext p
      rcases p with ⟨z,y⟩
      by_cases h0 : z=x
      · subst z; simp [rowReal,hx,vx,bc]
      · by_cases h1 : z=x*h
        · subst z; simp [rowReal,Ne.symm hx,f]
        · simp [rowReal,h0,h1,zeros z y h0 h1]
    have fwd : realPush (fun y => x*y) (bc-f)+realPush (fun y => (x*h)*y) f=
        realPush (fun y => x*y) bc := by
      have eqbase : realPush (fun p : G × G => p.1*p.2) (castLaw (rowTable x b))=
          (fun z => (product (rowTable x b) z:ℝ)) := real_cast_forward _
      rw [cast_rowTable,rowReal_forward] at eqbase
      rw [decomp,realPush_add,rowReal_forward,rowReal_forward,←eqbase] at hc
      exact hc
    have rev : realPush (fun y => y*x) (bc-f)+realPush (fun y => y*(x*h)) f=
        realPush (fun y => y*x) bc := by
      have eqbase : realPush (fun p : G × G => p.2*p.1) (castLaw (rowTable x b))=
          (fun z => (reverseProduct (rowTable x b) z:ℝ)) := real_cast_reverse _
      rw [cast_rowTable,rowReal_reverse] at eqbase
      rw [decomp,realPush_add,rowReal_reverse,rowReal_reverse,←eqbase] at hd
      exact hd
    refine ⟨f,fcap,hf1,?_,?_⟩
    · intro y
      have e := congrFun fwd (x*(h*y))
      have he : x*(h*y)=(x*h)*y := by group
      rw [realPush_sub_local] at e
      simp only [Pi.add_apply,Pi.sub_apply,realPush_left_mul] at e
      rw [he,realPush_left_mul] at e
      linarith
    · intro y
      have e := congrFun rev ((y*(x*h*x⁻¹))*x)
      have he : (y*(x*h*x⁻¹))*x=y*(x*h) := by group
      rw [realPush_sub_local] at e
      simp only [Pi.add_apply,Pi.sub_apply,realPush_right_mul] at e
      rw [he,realPush_right_mul] at e
      linarith
  · rintro ⟨f,hcap,hf1,hf,hr⟩
    let bc : G → ℝ := fun y => (b y:ℝ)
    let v := rowReal x (bc-f)+rowReal (x*h) f
    have hsum : (∑ y : G,(bc-f) y)=(mass b:ℝ)-1 := by
      simp only [Pi.sub_apply,Finset.sum_sub_distrib,hf1]
      unfold bc mass
      norm_cast
    refine ⟨v,?_,?_,?_,?_,?_⟩
    · rintro ⟨z,y⟩
      unfold v rowReal
      change 0≤(if z=x then (b y:ℝ)-f y else 0)+(if z=x*h then f y else 0)
      have h := hcap y
      split <;> split <;> linarith [h.1,h.2]
    · unfold v
      rw [realPush_add,rowReal_left,rowReal_left,hsum,hf1,cast_repeatedInput]
      simp
    · unfold v
      rw [realPush_add,rowReal_right,rowReal_right]
      change bc-f+f=bc
      abel
    · unfold v
      rw [realPush_add,rowReal_forward,rowReal_forward,shift_forward_eq x h f hf,realPush_sub_local]
      have e := real_cast_forward (rowTable x b)
      rw [cast_rowTable,rowReal_forward] at e
      rw [←e]
      abel
    · unfold v
      rw [realPush_add,rowReal_reverse,rowReal_reverse,shift_reverse_eq x h f hr,realPush_sub_local]
      have e := real_cast_reverse (rowTable x b)
      rw [cast_rowTable,rowReal_reverse] at e
      rw [←e]
      abel


/-- The two maps are commuting permutations: left multiplication by h
and right multiplication by k. Their equivalence-generated connected
component is the full translation orbit, not merely one path. -/
def ShiftStep (h k : G) (u v : G) : Prop := v=h*u ∨ v=u*k
def ShiftOrbit (h k : G) (u v : G) : Prop := Relation.EqvGen (ShiftStep h k) u v

omit [Fintype G] [DecidableEq G] in
theorem translations_commute (h k y : G) : h*(y*k)=(h*y)*k := by group

omit [Fintype G] [DecidableEq G] in
theorem orbit_left_iff (h k u v : G) : ShiftOrbit h k u (h*v) ↔ ShiftOrbit h k u v := by
  have hs : ShiftOrbit h k v (h*v) := Relation.EqvGen.rel _ _ (Or.inl rfl)
  exact ⟨fun h' => Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ hs),
    fun h' => Relation.EqvGen.trans _ _ _ h' hs⟩

omit [Fintype G] [DecidableEq G] in
theorem orbit_right_iff (h k u v : G) : ShiftOrbit h k u (v*k) ↔ ShiftOrbit h k u v := by
  have hs : ShiftOrbit h k v (v*k) := Relation.EqvGen.rel _ _ (Or.inr rfl)
  exact ⟨fun h' => Relation.EqvGen.trans _ _ _ h' (Relation.EqvGen.symm _ _ hs),
    fun h' => Relation.EqvGen.trans _ _ _ h' hs⟩

omit [Fintype G] [DecidableEq G] in
theorem shift_orbit_constant (h k : G) (f : G → ℝ)
    (hl : ∀ y,f (h*y)=f y) (hr : ∀ y,f (y*k)=f y)
    (u v : G) (huv : ShiftOrbit h k u v) : f v=f u := by
  unfold ShiftOrbit at huv
  induction huv with
  | rel a b hab =>
    rcases hab with rfl|rfl
    · exact hl a
    · exact hr a
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₂.trans ih₁

def orbitSupport (h k u : G) : Finset G := by
  classical
  exact Finset.univ.filter (ShiftOrbit h k u)

omit [DecidableEq G] in
theorem mem_orbitSupport (h k u v : G) :
    v∈orbitSupport h k u ↔ ShiftOrbit h k u v := by
  classical
  simp [orbitSupport]

omit [DecidableEq G] in
theorem orbitSupport_pos (h k u : G) : 0<(orbitSupport h k u).card := by
  apply Finset.card_pos.mpr
  exact ⟨u,(mem_orbitSupport h k u u).mpr (Relation.EqvGen.refl _)⟩

def orbitAllocation (h k u : G) (v : G) : ℝ := by
  classical
  exact if v∈orbitSupport h k u then 1/((orbitSupport h k u).card:ℝ) else 0

theorem orbitAllocation_total (h k u : G) : (∑ v : G,orbitAllocation h k u v)=1 := by
  classical
  have hp := orbitSupport_pos h k u
  have hz : ((orbitSupport h k u).card:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hp)
  unfold orbitAllocation
  rw [←Finset.sum_filter]
  have hS : Finset.univ.filter (fun v => v∈orbitSupport h k u)=orbitSupport h k u := by ext v; simp
  rw [hS]
  simp [nsmul_eq_mul,hz]

theorem orbitAllocation_left (h k u v : G) :
    orbitAllocation h k u (h*v)=orbitAllocation h k u v := by
  classical
  unfold orbitAllocation
  simp only [show h*v∈orbitSupport h k u ↔ v∈orbitSupport h k u by rw [mem_orbitSupport,mem_orbitSupport,orbit_left_iff]]

theorem orbitAllocation_right (h k u v : G) :
    orbitAllocation h k u (v*k)=orbitAllocation h k u v := by
  classical
  unfold orbitAllocation
  simp only [show v*k∈orbitSupport h k u ↔ v∈orbitSupport h k u by rw [mem_orbitSupport,mem_orbitSupport,orbit_right_iff]]

theorem orbitAllocation_capacity (h k u : G) (b : G → ℤ)
    (hb : ∀ v,0≤b v) (hs : ∀ v,ShiftOrbit h k u v → 0<b v) :
    ∀ v,0≤orbitAllocation h k u v ∧ orbitAllocation h k u v≤(b v:ℝ) := by
  classical
  intro v
  unfold orbitAllocation
  split
  · rename_i hm
    have hp := orbitSupport_pos h k u
    have hpos : (0:ℝ)<((orbitSupport h k u).card:ℝ) := by exact_mod_cast hp
    have h1 : (1:ℝ)≤((orbitSupport h k u).card:ℝ) := by
      exact_mod_cast (show 1≤(orbitSupport h k u).card by omega)
    have hb' : (1:ℝ)≤(b v:ℝ) := by
      exact_mod_cast (show (1:ℤ)≤b v by have := hs v ((mem_orbitSupport h k u v).mp hm); omega)
    refine ⟨by positivity,le_trans ?_ hb'⟩
    apply (div_le_iff₀ hpos).mpr
    simpa using h1
  · exact ⟨le_rfl,by exact_mod_cast hb v⟩

/-- Exact support criterion: arbitrary nonnegative integer b admits the
singleton transfer iff its positive support contains an entire orbit of the
left h and conjugated-right h shifts. Integer capacity at least one on each
orbit site makes normalization of uniform mass one valid. -/
theorem shift_allocation_iff_full_orbit (x h : G) (b : G → ℤ) (hb : ∀ v,0≤b v) :
    (∃ f : G → ℝ, ShiftAllocation x h b f) ↔
    ∃ u : G, ∀ v, ShiftOrbit h (x*h*x⁻¹) u v → 0<b v := by
  constructor
  · rintro ⟨f,hcap,ht,hl,hr⟩
    have hp : ∃ u,0<f u := by
      by_contra! hc
      have hz (u : G) : f u=0 := le_antisymm (hc u) (hcap u).1
      simp [hz] at ht
    obtain ⟨u,hu⟩ := hp
    refine ⟨u,?_⟩
    intro v hv
    have he := shift_orbit_constant h (x*h*x⁻¹) f hl hr u v hv
    have hp' : (0:ℝ)<(b v:ℝ) := lt_of_lt_of_le (by rw [he]; exact hu) (hcap v).2
    exact_mod_cast hp'
  · rintro ⟨u,hu⟩
    exact ⟨orbitAllocation h (x*h*x⁻¹) u,
      orbitAllocation_capacity h (x*h*x⁻¹) u b hb hu,
      orbitAllocation_total h (x*h*x⁻¹) u,
      orbitAllocation_left h (x*h*x⁻¹) u,
      orbitAllocation_right h (x*h*x⁻¹) u⟩

/-- Exact real feasibility for the actual repeated-row baseline target. -/
theorem repeated_real_iff_full_orbit (x h : G) (b : G → ℤ) (hne : h≠1) (hb : ∀ v,0≤b v) :
    RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ↔
    ∃ u : G, ∀ v,ShiftOrbit h (x*h*x⁻¹) u v → 0<b v := by
  rw [real_feasible_iff_shift_allocation x h b hne,shift_allocation_iff_full_orbit x h b hb]

/-- Complete arbitrary-mass repeated-row relative-hole classification:
support orbit for real feasibility, true twisted moment for signed integer
feasibility, and unconditional integer-positive exclusion. -/
theorem repeated_global_hole_iff (x h : G) (b : G → ℤ) (hne : h≠1) (hb : ∀ v,0≤b v) :
    (RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))) ↔
    (∃ u : G, ∀ v,ShiftOrbit h (x*h*x⁻¹) u v → 0<b v) ∧ twistedU h=0 := by
  rw [repeated_real_iff_full_orbit x h b hne hb,repeated_signed_iff]
  exact ⟨fun h' => ⟨h'.1,h'.2.1⟩,fun h' => ⟨h'.1,h'.2,repeated_no_positive x h b hne⟩⟩


theorem repeated_arbitrary_integer_hole_iff (x h : G) (b : G → ℤ) (hne : h≠1) :
    (RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))) ↔
    (∀ v,0≤b v) ∧ (∃ u : G, ∀ v,ShiftOrbit h (x*h*x⁻¹) u v → 0<b v) ∧ twistedU h=0 := by
  constructor
  · intro hh
    obtain ⟨f,hcap,_,_,_⟩ := (real_feasible_iff_shift_allocation x h b hne).mp hh.1
    have hb (v : G) : 0≤b v := by
      have h := le_trans (hcap v).1 (hcap v).2
      exact_mod_cast h
    exact ⟨hb,(repeated_global_hole_iff x h b hne hb).mp hh⟩
  · rintro ⟨hb,ho,hu⟩
    exact (repeated_global_hole_iff x h b hne hb).mpr ⟨ho,hu⟩

omit [Fintype G] [DecidableEq G] in
theorem shiftOrbit_pow_left (h k u : G) (i : ℕ) : ShiftOrbit h k u (h^i*u) := by
  induction i with
  | zero => rw [pow_zero,one_mul]; exact Relation.EqvGen.refl (r:=ShiftStep h k) u
  | succ i ih =>
    rw [pow_succ',mul_assoc]
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl rfl))

omit [DecidableEq G] in
theorem orbit_card_lower (h k u : G) : orderOf h≤(orbitSupport h k u).card := by
  apply Finset.le_card_of_inj_on_range (fun i : ℕ => h^i*u)
  · intro i _
    exact (mem_orbitSupport h k u _).mpr (shiftOrbit_pow_left h k u i)
  · intro i hi j hj he
    exact pow_injOn_Iio_orderOf hi hj (mul_right_cancel he)

omit [DecidableEq G] in
theorem full_orbit_mass_lower (h k u : G) (b : G → ℤ) (hb : ∀ v,0≤b v)
    (ho : ∀ v,ShiftOrbit h k u v → 0<b v) :
    (orderOf h:ℤ)≤mass b := by
  have le₁ : (orderOf h:ℤ)≤((orbitSupport h k u).card:ℤ) := by
    exact_mod_cast orbit_card_lower h k u
  have le₂ : ((orbitSupport h k u).card:ℤ)≤∑ v ∈ orbitSupport h k u,b v := by
    calc
      _ = ∑ v ∈ orbitSupport h k u,(1:ℤ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v hv => by
        have he := ho v ((mem_orbitSupport h k u v).mp hv)
        omega)
  have le₃ : (∑ v ∈ orbitSupport h k u,b v)≤mass b := by
    unfold mass
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hb v)
  exact le₁.trans (le₂.trans le₃)

/-- Every real-feasible target of the repeated-row form has degree at least
the actual order of its row-transfer element. -/
theorem repeated_degree_lower (x h : G) (b : G → ℤ) (hne : h≠1) (hb : ∀ v,0≤b v)
    (hr : RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))) :
    (orderOf h:ℤ)≤mass b := by
  obtain ⟨u,hu⟩ := (repeated_real_iff_full_orbit x h b hne hb).mp hr
  exact full_orbit_mass_lower h (x*h*x⁻¹) u b hb hu


section Orbit
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem push_uniform_equiv (e : X ≃ X) :
    push e (fun _ : X => (1:ℤ))=(fun _ : X => 1) := by
  funext z
  unfold push
  rw [Finset.sum_eq_single (e.symm z)]
  · simp
  · intro p _ hp
    have he : e p≠z := by intro h; apply hp; exact (e.eq_symm_apply).mpr h
    simp [he]
  · intro h; exact (h (Finset.mem_univ _)).elim

end Orbit

def cyclicOrbitLaw (h y : G) : G → ℤ := by
  classical
  exact push (fun k : Subgroup.zpowers h => (k:G)*y) (fun _ => 1)

theorem orbit_nonnegative (h y : G) : ∀ z,0≤cyclicOrbitLaw h y z := by
  classical
  intro z
  unfold cyclicOrbitLaw push
  apply Finset.sum_nonneg
  intro k _
  split <;> norm_num

theorem orbit_mass (h y : G) : mass (cyclicOrbitLaw h y)=(orderOf h:ℤ) := by
  classical
  unfold mass cyclicOrbitLaw
  rw [total_push]
  simp [Fintype.card_zpowers]

theorem orbit_left_invariance (h y : G) :
    push (fun z => h*z) (cyclicOrbitLaw h y)=cyclicOrbitLaw h y := by
  classical
  let h' : Subgroup.zpowers h := ⟨h,Subgroup.mem_zpowers h⟩
  let e := Equiv.mulLeft h'
  let f : Subgroup.zpowers h → G := fun k => (k:G)*y
  change push (fun z => h*z) (push f (fun _ => 1))=push f (fun _ => 1)
  rw [push_comp]
  have he : (fun z => h*z) ∘ f=f ∘ e := by
    funext k
    change h*((k:G)*y)=(h*(k:G))*y
    group
  rw [he,←push_comp,push_uniform_equiv]

/-- If the return product y*x commutes with h, the required conjugated
right shift acts on the cyclic orbit as right multiplication by h. -/
theorem orbit_right_invariance (x h y : G) (hc : Commute h (y*x)) :
    push (fun z => z*(x*h*x⁻¹)) (cyclicOrbitLaw h y)=cyclicOrbitLaw h y := by
  classical
  let h' : Subgroup.zpowers h := ⟨h,Subgroup.mem_zpowers h⟩
  let e := Equiv.mulRight h'
  let f : Subgroup.zpowers h → G := fun k => (k:G)*y
  change push (fun z => z*(x*h*x⁻¹)) (push f (fun _ => 1))=push f (fun _ => 1)
  rw [push_comp]
  have he : (fun z => z*(x*h*x⁻¹)) ∘ f=f ∘ e := by
    funext k
    change ((k:G)*y)*(x*h*x⁻¹)=((k:G)*h)*y
    have hc' : h*(y*x)=(y*x)*h := hc
    calc
      _ = (k:G)*((y*x)*h)*x⁻¹ := by group
      _ = (k:G)*(h*(y*x))*x⁻¹ := by rw [hc']
      _ = _ := by group
  rw [he,←push_comp,push_uniform_equiv]

/-- A finite cyclic orbit of every nonidentity element supplies a genuine
relative-lattice hole of its exact group order iff the actual twisted moment
vanishes, provided the return product commutes. No odd-order assumption is
required, and this is not merely a degree-three construction. -/
theorem cyclic_orbit_hole_iff (x h y : G) (hne : h≠1) (hc : Commute h (y*x)) :
    let b := cyclicOrbitLaw h y
    ((∑ z : G,repeatedInput x h b z)=(orderOf h:ℤ)) ∧
    ((RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (reverseProduct (rowTable x b))) ↔ twistedU h=0) := by
  dsimp
  refine ⟨?_,?_⟩
  · rw [total_repeatedInput,orbit_mass]
  · apply repeated_relative_hole_iff x h (cyclicOrbitLaw h y) hne (orbit_nonnegative h y)
    · rw [orbit_mass]
      exact_mod_cast orderOf_pos h
    · exact orbit_left_invariance h y
    · exact orbit_right_invariance x h y hc


/-- The lower degree bound is sharp for every nonidentity row-transfer
element with zero actual twisted moment, with identity anchor and its
full cyclic orbit. -/
theorem repeated_minimum_attained (h : G) (hne : h≠1) (hu : twistedU h=0) :
    ∃ x : G, ∃ b : G → ℤ, mass b=(orderOf h:ℤ) ∧
      RealFeasible (repeatedInput x h b) b
        (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
      SignedFeasible (repeatedInput x h b) b
        (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
      ¬PositiveFeasible (repeatedInput x h b) b
        (product (rowTable x b)) (reverseProduct (rowTable x b)) := by
  have hc : Commute h ((1:G)*1) := by simp
  have hh := cyclic_orbit_hole_iff (1:G) h (1:G) hne hc
  dsimp at hh
  exact ⟨1,cyclicOrbitLaw h 1,orbit_mass h 1,hh.2.mpr hu⟩


end
end D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
