/- GID: D5/S3/Combinatorics/Probability/SingletonRowOrderHoles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/SingletonRowOrderHoles
   mirror-E: none(waiver:finite-group-arbitrary-singleton-row-positive-completion)
   anchors: []
   utility: none
   digest: Complete arbitrary-word singleton-row positive obstruction classification by integral differences and full cyclic translation orbits. -/
import D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.SingletonRowOrderHoles
open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles

noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def singletonLaw (x h : G) (b : G → ℤ) (f : G → ℝ) : G × G → ℝ :=
  rowReal x ((fun y => (b y:ℝ))-f)+rowReal (x*h) f

/-- Every real law with a mass-one second row has precisely a capacity-bounded
real submeasure as that row; no hypothesis on either product observation. -/
theorem singleton_decompose (x h : G) (b : G → ℤ) (hne : h≠1)
    (v : G × G → ℝ) (hv : ∀ p,0≤v p)
    (ha : realPush Prod.fst v=(fun z => (repeatedInput x h b z:ℝ)))
    (hb : realPush Prod.snd v=(fun z => (b z:ℝ))) :
    ∃ f : G → ℝ, (∀ y,0≤f y ∧ f y≤(b y:ℝ)) ∧
      (∑ y : G,f y)=1 ∧ v=singletonLaw x h b f := by
  have hx : x≠x*h := by
    intro he; apply hne; apply mul_left_cancel (a:=x); simpa using he.symm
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
  refine ⟨f,fcap,hf1,?_⟩
  funext p
  rcases p with ⟨z,y⟩
  unfold singletonLaw
  by_cases h0 : z=x
  · subst z; simp [rowReal,hx,vx]
  · by_cases h1 : z=x*h
    · subst z; simp [rowReal,Ne.symm hx,f]
    · simp [rowReal,h0,h1,zeros z y h0 h1]

omit [Group G] [DecidableEq G] in
theorem unit_submeasure_le_one (f : G → ℝ) (hf : ∀ y,0≤f y)
    (ht : (∑ y : G,f y)=1) (y : G) : f y≤1 := by
  calc
    f y≤∑ z : G,f z := Finset.single_le_sum (fun z _ => hf z) (Finset.mem_univ y)
    _ = 1 := ht

omit [Group G] in
theorem unit_submeasure_atom (f : G → ℝ) (hf : ∀ y,0≤f y)
    (ht : (∑ y : G,f y)=1) (y : G) (hy : f y=1) : f=realDelta y := by
  have hz : (∑ z ∈ Finset.univ.erase y,f z)=0 := by
    have e := Finset.sum_erase_add Finset.univ f (Finset.mem_univ y)
    rw [hy,ht] at e
    linarith
  funext z
  by_cases h : z=y
  · subst z; simp [realDelta,hy]
  · have le : f z≤∑ z ∈ Finset.univ.erase y,f z :=
      Finset.single_le_sum (fun r _ => hf r) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ z⟩)
    rw [hz] at le
    simp [realDelta,h,le_antisymm le (hf z)]

/-- A real singleton-row law whose unit submeasure is a single atom is the
cast of a literal integer row transfer. -/
theorem atom_singleton_cast (x h y : G) (b : G → ℤ) :
    singletonLaw x h b (realDelta y)=
      castLaw (rowTable x (b-delta y)+rowTable (x*h) (delta y)) := by
  funext p
  rcases p with ⟨z,t⟩
  unfold singletonLaw castLaw rowReal
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add, rowTable_eval]
  unfold delta realDelta
  by_cases hz : z=x <;> by_cases hz' : z=x*h <;> by_cases ht : t=y <;>
    simp [hz,hz',ht]

theorem atom_singleton_positive (x h y : G) (b c d : G → ℤ)
    (hf : ∀ z,0≤realDelta y z ∧ realDelta y z≤(b z:ℝ))
    (hr : RealReads (singletonLaw x h b (realDelta y)) (repeatedInput x h b) b c d) :
    PositiveFeasible (repeatedInput x h b) b c d := by
  let w := rowTable x (b-delta y)+rowTable (x*h) (delta y)
  have hw : ∀ p,0≤w p := by
    have ha : ∀ z,0≤(b-delta y) z := by
      intro z
      have e := (hf z).2
      unfold realDelta at e
      change 0≤b z-delta y z
      by_cases hz : z=y
      · subst z
        simp at e
        have h' : (1:ℤ)≤b y := by exact_mod_cast e
        simp [delta,h']
      · simp [hz] at e
        have h' : 0≤b z := by exact_mod_cast e
        simp [delta,hz,h']
    have hd : ∀ z,0≤delta y z := by intro z; unfold delta; split <;> norm_num
    intro p
    exact add_nonneg (rowTable_nonnegative x (b-delta y) ha p) (rowTable_nonnegative (x*h) (delta y) hd p)
  refine ⟨w,hw,actual_reads_of_cast w _ _ _ _ ?_⟩
  have e : singletonLaw x h b (realDelta y)=(fun p => (w p:ℝ)) := atom_singleton_cast x h y b
  rwa [e] at hr

/-- A difference of two strictly subunit nonnegative real masses cannot be
a nonzero integer. -/
theorem integer_strict_difference_zero (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (ha' : a<1) (hb' : b<1) (k : ℤ) (hk : (k:ℝ)=a-b) : a=b := by
  have k0 : (-1:ℤ)<k := by exact_mod_cast (show (-1:ℝ)<(k:ℝ) by linarith)
  have k1 : k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<(1:ℝ) by linarith)
  have kz : k=0 := by omega
  rw [kz] at hk
  norm_num at hk
  exact sub_eq_zero.mp hk.symm

/-- The two exact product readouts of a singleton-row law are the baseline
row readouts plus the difference of the allocated submeasure and its shift. -/
theorem singleton_forward_read (x h : G) (b : G → ℤ) (f : G → ℝ) (y : G) :
    realPush (fun p : G × G => p.1*p.2) (singletonLaw x h b f) (x*(h*y))=
      (b (h*y):ℝ)-f (h*y)+f y := by
  unfold singletonLaw
  rw [realPush_add,rowReal_forward,rowReal_forward,realPush_sub_local]
  simp only [Pi.add_apply,Pi.sub_apply,realPush_left_mul]
  have he : x*(h*y)=(x*h)*y := by group
  rw [he,realPush_left_mul]

theorem singleton_reverse_read (x h : G) (b : G → ℤ) (f : G → ℝ) (y : G) :
    realPush (fun p : G × G => p.2*p.1) (singletonLaw x h b f) ((y*(x*h*x⁻¹))*x)=
      (b (y*(x*h*x⁻¹)):ℝ)-f (y*(x*h*x⁻¹))+f y := by
  unfold singletonLaw
  rw [realPush_add,rowReal_reverse,rowReal_reverse,realPush_sub_local]
  simp only [Pi.add_apply,Pi.sub_apply,realPush_right_mul]
  have he : (y*(x*h*x⁻¹))*x=y*(x*h) := by group
  rw [he,realPush_right_mul]

theorem strict_singleton_forces_invariant (x h : G) (b c d : G → ℤ) (f : G → ℝ)
    (hf : ∀ y,0≤f y ∧ f y<1)
    (hr : RealReads (singletonLaw x h b f) (repeatedInput x h b) b c d) :
    (∀ y,f (h*y)=f y) ∧ (∀ y,f (y*(x*h*x⁻¹))=f y) := by
  obtain ⟨_,_,hc,hd⟩ := hr
  constructor
  · intro y
    have e := congrFun hc (x*(h*y))
    rw [singleton_forward_read] at e
    have hk : ((c (x*(h*y))-b (h*y):ℤ):ℝ)=f y-f (h*y) := by
      push_cast
      change (b (h*y):ℝ)-f (h*y)+f y=(c (x*(h*y)):ℝ) at e
      linarith
    exact (integer_strict_difference_zero _ _ (hf y).1 (hf (h*y)).1 (hf y).2 (hf (h*y)).2 _ hk).symm
  · intro y
    have e := congrFun hd ((y*(x*h*x⁻¹))*x)
    rw [singleton_reverse_read] at e
    have hk : ((d ((y*(x*h*x⁻¹))*x)-b (y*(x*h*x⁻¹)):ℤ):ℝ)=f y-f (y*(x*h*x⁻¹)) := by
      push_cast
      change (b (y*(x*h*x⁻¹)):ℝ)-f (y*(x*h*x⁻¹))+f y=(d ((y*(x*h*x⁻¹))*x):ℝ) at e
      linarith
    exact (integer_strict_difference_zero _ _ (hf y).1 (hf (y*(x*h*x⁻¹))).1 (hf y).2 (hf (y*(x*h*x⁻¹))).2 _ hk).symm

theorem invariant_singleton_baseline (x h : G) (b c d : G → ℤ) (f : G → ℝ)
    (hf : ∀ y,f (h*y)=f y)
    (hg : ∀ y,f (y*(x*h*x⁻¹))=f y)
    (hr : RealReads (singletonLaw x h b f) (repeatedInput x h b) b c d) :
    c=product (rowTable x b) ∧ d=reverseProduct (rowTable x b) := by
  rcases hr with ⟨_,_,hc,hd⟩
  constructor
  · have e := real_cast_forward (rowTable x b)
    rw [cast_rowTable,rowReal_forward] at e
    unfold singletonLaw at hc
    rw [realPush_add,rowReal_forward,rowReal_forward,shift_forward_eq x h f hf,realPush_sub_local,sub_add_cancel,e] at hc
    funext z
    exact_mod_cast (congrFun hc z).symm
  · have e := real_cast_reverse (rowTable x b)
    rw [cast_rowTable,rowReal_reverse] at e
    unfold singletonLaw at hd
    rw [realPush_add,rowReal_reverse,rowReal_reverse,shift_reverse_eq x h f hg,realPush_sub_local,sub_add_cancel,e] at hd
    funext z
    exact_mod_cast (congrFun hd z).symm

/-- Any ambient positive-integer failure with a singleton second row
necessarily has exactly the two all-original-row baseline output words.
There is no prior restriction on c,d in this theorem. -/
theorem singleton_failure_baseline (x h : G) (b c d : G → ℤ) (hne : h≠1)
    (hr : RealFeasible (repeatedInput x h b) b c d)
    (hn : ¬PositiveFeasible (repeatedInput x h b) b c d) :
    c=product (rowTable x b) ∧ d=reverseProduct (rowTable x b) := by
  rcases hr with ⟨v,hv,hr⟩
  obtain ⟨f,hcap,ht,he⟩ := singleton_decompose x h b hne v hv hr.1 hr.2.1
  rw [he] at hr
  have lt (y : G) : f y<1 := by
    have le := unit_submeasure_le_one f (fun y => (hcap y).1) ht y
    by_contra! hn'
    have eq : f y=1 := le_antisymm le hn'
    have ef := unit_submeasure_atom f (fun y => (hcap y).1) ht y eq
    rw [ef] at hcap hr
    exact hn (atom_singleton_positive x h y b c d hcap hr)
  obtain ⟨hf,hg⟩ := strict_singleton_forces_invariant x h b c d f (fun y => ⟨(hcap y).1,lt y⟩) hr
  exact invariant_singleton_baseline x h b c d f hf hg hr

/-- Complete arbitrary-word ambient integer-feasibility failure
classification at arbitrary mass with one singleton input row. -/
theorem singleton_ambient_failure_iff (x h : G) (b c d : G → ℤ) (hne : h≠1) :
    (RealFeasible (repeatedInput x h b) b c d ∧
      ¬PositiveFeasible (repeatedInput x h b) b c d) ↔
    (∀ y,0≤b y) ∧ c=product (rowTable x b) ∧ d=reverseProduct (rowTable x b) ∧
    ∃ u : G, ∀ y,ShiftOrbit h (x*h*x⁻¹) u y → 0<b y := by
  constructor
  · rintro ⟨hr,hn⟩
    obtain ⟨ec,ed⟩ := singleton_failure_baseline x h b c d hne hr hn
    rw [ec,ed] at hr
    obtain ⟨f,hcap,_,_,_⟩ := (real_feasible_iff_shift_allocation x h b hne).mp hr
    have hb (y : G) : 0≤b y := by
      have e := le_trans (hcap y).1 (hcap y).2
      exact_mod_cast e
    exact ⟨hb,ec,ed,(repeated_real_iff_full_orbit x h b hne hb).mp hr⟩
  · rintro ⟨hb,rfl,rfl,hu⟩
    exact ⟨(repeated_real_iff_full_orbit x h b hne hb).mpr hu,repeated_no_positive x h b hne⟩

/-- Complete true relative-lattice singleton-row hole characterization
for arbitrary integer product targets; baseline output is a conclusion,
not a hypothesis. -/
theorem singleton_global_hole_iff (x h : G) (b c d : G → ℤ) (hne : h≠1) :
    (RealFeasible (repeatedInput x h b) b c d ∧
      SignedFeasible (repeatedInput x h b) b c d ∧
      ¬PositiveFeasible (repeatedInput x h b) b c d) ↔
    (∀ y,0≤b y) ∧ c=product (rowTable x b) ∧ d=reverseProduct (rowTable x b) ∧
    (∃ u : G, ∀ y,ShiftOrbit h (x*h*x⁻¹) u y → 0<b y) ∧ twistedU h=0 := by
  constructor
  · rintro ⟨hr,hs,hn⟩
    obtain ⟨hb,ec,ed,ho⟩ := (singleton_ambient_failure_iff x h b c d hne).mp ⟨hr,hn⟩
    rw [ec,ed] at hs
    exact ⟨hb,ec,ed,ho,(repeated_signed_iff x h b).mp hs⟩
  · rintro ⟨hb,rfl,rfl,ho,hu⟩
    exact (repeated_global_hole_iff x h b hne hb).mpr ⟨ho,hu⟩

/-- The degenerate transfer h=1 is a single concentrated row, so every
real-feasible integer target has a positive integer lift at any mass. -/
theorem trivial_transfer_positive (x : G) (b c d : G → ℤ)
    (hr : RealFeasible (repeatedInput x (1:G) b) b c d) :
    PositiveFeasible (repeatedInput x (1:G) b) b c d := by
  rcases hr with ⟨v,hv,hr⟩
  have zeros (z y : G) (hz : z≠x) : v (z,y)=0 := by
    have hsum : rowSum v z=0 := by
      rw [←real_left,hr.1,cast_repeatedInput]
      simp [realDelta,hz]
    have le : v (z,y)≤rowSum v z := by
      unfold rowSum
      exact Finset.single_le_sum (fun j _ => hv (z,j)) (Finset.mem_univ y)
    rw [hsum] at le
    exact le_antisymm le (hv _)
  have val (y : G) : v (x,y)=(b y:ℝ) := by
    have he : colSum v y=(b y:ℝ) := by rw [←real_right,hr.2.1]
    unfold colSum at he
    rw [Finset.sum_eq_single x] at he
    · exact he
    · intro z _ hz; exact zeros z y hz
    · intro hz; exact (hz (Finset.mem_univ x)).elim
  have eqv : castLaw (rowTable x b)=v := by
    funext p
    rcases p with ⟨z,y⟩
    by_cases hz : z=x
    · subst z; simp [castLaw,rowTable_eval,val]
    · simp [castLaw,rowTable_eval,hz,zeros z y hz]
  refine ⟨rowTable x b,?_,actual_reads_of_cast _ _ _ _ _ (by change RealReads (castLaw (rowTable x b)) _ _ _ _; rw [eqv]; exact hr)⟩
  intro p
  have he := hv p
  rw [←eqv] at he
  change (0:ℝ)≤(rowTable x b p:ℝ) at he
  exact_mod_cast he

/-- Even for arbitrary two integer product targets, any singleton-row
integer-positivity failure has degree at least the order of its transfer. -/
theorem singleton_failure_degree_lower (x h : G) (b c d : G → ℤ) (hne : h≠1)
    (hr : RealFeasible (repeatedInput x h b) b c d)
    (hn : ¬PositiveFeasible (repeatedInput x h b) b c d) :
    (orderOf h:ℤ)≤mass b := by
  obtain ⟨hb,ec,ed,_⟩ := (singleton_ambient_failure_iff x h b c d hne).mp ⟨hr,hn⟩
  rw [ec,ed] at hr
  exact repeated_degree_lower x h b hne hb hr

theorem singleton_degree_le_one_positive (x h : G) (b c d : G → ℤ)
    (ht : mass b≤1) (hr : RealFeasible (repeatedInput x h b) b c d) :
    PositiveFeasible (repeatedInput x h b) b c d := by
  by_cases he : h=1
  · subst h; exact trivial_transfer_positive x b c d hr
  · by_contra hn
    have hle := singleton_failure_degree_lower x h b c d he hr hn
    have hpos : 0<orderOf h := orderOf_pos h
    have hone : orderOf h≠1 := by intro h'; exact he (orderOf_eq_one_iff.mp h')
    have hh : orderOf h≤1 := by exact_mod_cast hle.trans ht
    omega

/-- The only possible nonidentity transfer order in a degree-three
singleton-row failure, in a group with no nonidentity involution, is three. -/
theorem singleton_degree_three_order (x h : G) (b c d : G → ℤ) (hne : h≠1)
    (ht : mass b=3) (hi : ∀ g : G,g*g=1 → g=1)
    (hr : RealFeasible (repeatedInput x h b) b c d)
    (hn : ¬PositiveFeasible (repeatedInput x h b) b c d) :
    orderOf h=3 := by
  have hle := singleton_failure_degree_lower x h b c d hne hr hn
  rw [ht] at hle
  have hle' : orderOf h≤3 := by exact_mod_cast hle
  have hp := orderOf_pos h
  have h1 : orderOf h≠1 := by intro e; exact hne (orderOf_eq_one_iff.mp e)
  have h2 : orderOf h≠2 := by
    intro e
    have hh := pow_orderOf_eq_one h
    rw [e,pow_two] at hh
    exact hne (hi h hh)
  omega


/-- The support, not merely total mass, must contain at least one complete
cyclic orbit of the transfer element. -/
theorem singleton_failure_support_lower (x h : G) (b c d : G → ℤ) (hne : h≠1)
    (hr : RealFeasible (repeatedInput x h b) b c d)
    (hn : ¬PositiveFeasible (repeatedInput x h b) b c d) :
    orderOf h≤(Finset.univ.filter (fun y : G => 0<b y)).card := by
  obtain ⟨_,_,_,u,hu⟩ := (singleton_ambient_failure_iff x h b c d hne).mp ⟨hr,hn⟩
  apply le_trans (orbit_card_lower h (x*h*x⁻¹) u)
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu v ((mem_orbitSupport h (x*h*x⁻¹) u v).mp hv)⟩

/-- If the second marginal has at most two positive sites, no singleton-row
hole is possible in a group without nonidentity involutions, at any mass. -/
theorem singleton_two_sites_positive (x h : G) (b c d : G → ℤ)
    (hs : (Finset.univ.filter (fun y : G => 0<b y)).card≤2)
    (hi : ∀ g : G,g*g=1 → g=1)
    (hr : RealFeasible (repeatedInput x h b) b c d) :
    PositiveFeasible (repeatedInput x h b) b c d := by
  by_cases h0 : h=1
  · subst h; exact trivial_transfer_positive x b c d hr
  · by_contra hn
    have le := (singleton_failure_support_lower x h b c d h0 hr hn).trans hs
    have hp := orderOf_pos h
    have h1 : orderOf h≠1 := by intro e; exact h0 (orderOf_eq_one_iff.mp e)
    have h2 : orderOf h≠2 := by
      intro e
      have hh := pow_orderOf_eq_one h
      rw [e,pow_two] at hh
      exact h0 (hi h hh)
    omega

omit [DecidableEq G] in
theorem odd_card_no_involution (hodd : Odd (Fintype.card G)) : ∀ h : G,h*h=1 → h=1 := by
  intro h hh
  have hd : orderOf h ∣ 2 := (orderOf_dvd_iff_pow_eq_one).mpr (by rw [pow_two,hh])
  have hpos := orderOf_pos h
  have ho : Odd (orderOf h) := hodd.of_dvd_nat orderOf_dvd_card
  have he : orderOf h≤2 := Nat.le_of_dvd (by decide) hd
  obtain ⟨k,hk⟩ := ho
  have h1 : orderOf h=1 := by omega
  exact orderOf_eq_one_iff.mp h1

omit [Fintype G] [DecidableEq G] in
/-- Conjugation by an odd-order element cannot act as a nontrivial inversion.
The proof uses its odd exact power, not a numerical approximation. -/
theorem odd_order_inversion_commutes (z h : G) (hz : Odd (orderOf z))
    (hc : z*h*z⁻¹=h⁻¹) : Commute z h := by
  have h₁ : z*h=h⁻¹*z := by
    calc
      _ = (z*h*z⁻¹)*z := by group
      _ = _ := by rw [hc]
  -- Directly use the inverse of the first conjugation equality.
  have h₂' : z*h⁻¹=h*z := by
    have e : (z*h*z⁻¹)⁻¹=(h⁻¹)⁻¹ := congrArg Inv.inv hc
    have e' : z*h⁻¹*z⁻¹=h := by
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using e
    calc
      _ = (z*h⁻¹*z⁻¹)*z := by group
      _ = _ := by rw [e']
  have hsq : Commute (z^2) h := by
    change z^2*h=h*z^2
    calc
      _ = z*(z*h) := by rw [pow_two,mul_assoc]
      _ = z*(h⁻¹*z) := by rw [h₁]
      _ = (z*h⁻¹)*z := by group
      _ = (h*z)*z := by rw [h₂']
      _ = _ := by rw [pow_two,mul_assoc]
  obtain ⟨k,hk⟩ := hz
  have hodd : orderOf z=2*k+1 := by omega
  have hp : (z^2)^k*z=1 := by
    rw [←pow_mul,←pow_succ,←hodd,pow_orderOf_eq_one]
  have e : z=((z^2)^k)⁻¹ := by
    apply mul_left_cancel (a:=(z^2)^k)
    rw [hp,mul_inv_cancel]
  rw [e]
  exact (hsq.pow_left k).inv_left

theorem cyclicOrbitLaw_eval (h u v : G) :
    cyclicOrbitLaw h u v=(if ∃ a : Subgroup.zpowers h, v=(a:G)*u then 1 else 0) := by
  classical
  unfold cyclicOrbitLaw push
  by_cases he : ∃ a : Subgroup.zpowers h, v=(a:G)*u
  · simp only [he,ite_true]
    obtain ⟨a,ha⟩ := he
    rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro q _ hq
      have hn : (q:G)*u≠v := by
        intro hh
        apply hq
        apply Subtype.ext
        exact mul_right_cancel (hh.trans ha)
      simp [hn]
    · intro hn; exact (hn (Finset.mem_univ a)).elim
  · simp only [he,ite_false]
    have hz : (∑ a : Subgroup.zpowers h, if (a:G)*u=v then (1:ℤ) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro a _
      have hn : (a:G)*u≠v := by intro hh; exact he ⟨a,hh.symm⟩
      simp [hn]
    exact hz

theorem cyclicOrbitLaw_le_full_orbit (h k u : G) (b : G → ℤ) (hb : ∀ y,0≤b y)
    (ho : ∀ y,ShiftOrbit h k u y → 0<b y) : ∀ y,cyclicOrbitLaw h u y≤b y := by
  classical
  intro y
  rw [cyclicOrbitLaw_eval]
  split
  · rename_i he
    obtain ⟨a,ha⟩ := he
    obtain ⟨i,hi,he'⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp a.property)
    have hO : ShiftOrbit h k u y := by
      rw [ha,←he']
      exact shiftOrbit_pow_left h k u i
    have h := ho y hO
    omega
  · exact hb y

theorem cyclicOrbitLaw_eq_of_minimal (h k u : G) (b : G → ℤ)
    (hb : ∀ y,0≤b y) (ho : ∀ y,ShiftOrbit h k u y → 0<b y)
    (ht : mass b=(orderOf h:ℤ)) : b=cyclicOrbitLaw h u := by
  have le := cyclicOrbitLaw_le_full_orbit h k u b hb ho
  have e : (∑ y : G,(b y-cyclicOrbitLaw h u y))=0 := by
    rw [Finset.sum_sub_distrib]
    change mass b-mass (cyclicOrbitLaw h u)=0
    rw [ht,orbit_mass,sub_self]
  funext y
  have hle : b y-cyclicOrbitLaw h u y≤∑ z : G,(b z-cyclicOrbitLaw h u z) :=
    Finset.single_le_sum (fun z _ => sub_nonneg.mpr (le z)) (Finset.mem_univ y)
  rw [e] at hle
  exact le_antisymm (by omega) (le y)

/-- For an order-three transfer in an odd-order group, closure of the
cyclic orbit under the conjugated right shift forces a commuting return. -/
theorem order_three_return_commutes (x h u : G) (b : G → ℤ)
    (hodd : Odd (Fintype.card G)) (hne : h≠1) (h3 : orderOf h=3)
    (hb : b=cyclicOrbitLaw h u)
    (ho : ∀ y,ShiftOrbit h (x*h*x⁻¹) u y → 0<b y) :
    Commute h (u*x) := by
  have hshift : ShiftOrbit h (x*h*x⁻¹) u (u*(x*h*x⁻¹)) :=
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have hp := ho _ hshift
  rw [hb,cyclicOrbitLaw_eval] at hp
  split at hp
  · rename_i he
    obtain ⟨a,ha⟩ := he
    obtain ⟨i,hi,he'⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp a.property)
    rw [h3] at hi
    have hi' := Finset.mem_range.mp hi
    let z := u*x
    have hz : z*h*z⁻¹=h^i := by
      calc
        _ = (u*(x*h*x⁻¹))*u⁻¹ := by dsimp [z]; group
        _ = (a:G)*u*u⁻¹ := by rw [ha]
        _ = (a:G) := by group
        _ = h^i := he'.symm
    interval_cases i
    · norm_num at hz
      have hh : h=1 := by
        calc h = z⁻¹*(z*h*z⁻¹)*z := by group
             _ = _ := by rw [hz]; simp
      exact (hne hh).elim
    · simp only [pow_one] at hz
      change h*z=z*h
      calc
        _ = (z*h*z⁻¹)*z := by rw [hz]
        _ = _ := by group
    · have hh : h^3=1 := by rw [←h3,pow_orderOf_eq_one]
      have e : h^2=h⁻¹ := by
        apply mul_right_cancel (b:=h)
        rw [←pow_succ,hh,inv_mul_cancel]
      rw [e] at hz
      have hc := odd_order_inversion_commutes z h (hodd.of_dvd_nat orderOf_dvd_card) hz
      have hc' : z*h=h*z := hc
      have hh' : h=h⁻¹ := by
        calc
          h = (h*z)*z⁻¹ := by group
          _ = _ := by rw [←hc',hz]
      have hsq : h*h=1 := by
        calc
          h*h=h⁻¹*h := congrArg (fun t => t*h) hh'
          _=1 := inv_mul_cancel h
      exact (hne (odd_card_no_involution hodd h hsq)).elim
  · norm_num at hp

/-- Exact full repeated-input branch of the odd-order degree-three hole
classification, for arbitrary two product target tables. The twisted
moment is the native exact signed condition, not a lower-central proxy. -/
theorem odd_degree_three_singleton_hole_iff (x h : G) (b c d : G → ℤ)
    (hodd : Odd (Fintype.card G)) (hne : h≠1) (ht : mass b=3) :
    (RealFeasible (repeatedInput x h b) b c d ∧
      SignedFeasible (repeatedInput x h b) b c d ∧
      ¬PositiveFeasible (repeatedInput x h b) b c d) ↔
    orderOf h=3 ∧ twistedU h=0 ∧ ∃ u : G,
      b=cyclicOrbitLaw h u ∧ Commute h (u*x) ∧
      c=product (rowTable x b) ∧ d=reverseProduct (rowTable x b) := by
  constructor
  · rintro ⟨hr,hs,hn⟩
    have h3 := singleton_degree_three_order x h b c d hne ht (odd_card_no_involution hodd) hr hn
    obtain ⟨hb,ec,ed,⟨u,ho⟩,hu⟩ :=
      (singleton_global_hole_iff x h b c d hne).mp ⟨hr,hs,hn⟩
    have e := cyclicOrbitLaw_eq_of_minimal h (x*h*x⁻¹) u b hb ho (by rw [ht,h3]; norm_num)
    exact ⟨h3,hu,u,e,order_three_return_commutes x h u b hodd hne h3 e ho,ec,ed⟩
  · rintro ⟨h3,hu,u,rfl,hcomm,rfl,rfl⟩
    exact (cyclic_orbit_hole_iff x h u hne hcomm).2.mpr hu


end
end D5.S3.Combinatorics.Probability.SingletonRowOrderHoles
