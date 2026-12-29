/- GID: D5/S3/Combinatorics/Probability/GlobalDegreeTwoHoles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/GlobalDegreeTwoHoles
   mirror-E: none(waiver:finite-group-global-degree-two-positive-completion)
   anchors: []
   utility: none
   digest: Complete global degree-two relative-lattice hole classification, and exclusion of lower-degree holes. -/
import D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.GlobalDegreeTwoHoles

open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem realPush_total (f : X → Y) (v : X → ℝ) :
    (∑ z : Y, realPush f v z)=∑ p : X, v p := by
  unfold realPush
  rw [Finset.sum_comm]
  simp

omit [Fintype Y] in
theorem realPush_nonnegative (f : X → Y) (v : X → ℝ) (hv : ∀ p, 0≤v p) :
    ∀ z, 0≤realPush f v z := by
  intro z
  unfold realPush
  apply Finset.sum_nonneg
  intro p _
  split <;> simp_all

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem real_reads_nonnegative (v : G × G → ℝ) (a b c d : G → ℤ)
    (hv : ∀ p, 0≤v p) (hr : RealReads v a b c d) :
    (∀ z, 0≤a z) ∧ (∀ z, 0≤b z) ∧ (∀ z, 0≤c z) ∧ (∀ z, 0≤d z) := by
  rcases hr with ⟨ha,hb,hc,hd⟩
  have e₁ := realPush_nonnegative Prod.fst v hv
  have e₂ := realPush_nonnegative Prod.snd v hv
  have e₃ := realPush_nonnegative (fun p : G × G => p.1*p.2) v hv
  have e₄ := realPush_nonnegative (fun p : G × G => p.2*p.1) v hv
  rw [ha] at e₁
  rw [hb] at e₂
  rw [hc] at e₃
  rw [hd] at e₄
  refine ⟨?_,?_,?_,?_⟩
  · intro z; have h := e₁ z; change (0:ℝ)≤(a z:ℝ) at h; exact_mod_cast h
  · intro z; have h := e₂ z; change (0:ℝ)≤(b z:ℝ) at h; exact_mod_cast h
  · intro z; have h := e₃ z; change (0:ℝ)≤(c z:ℝ) at h; exact_mod_cast h
  · intro z; have h := e₄ z; change (0:ℝ)≤(d z:ℝ) at h; exact_mod_cast h

theorem real_reads_totals (v : G × G → ℝ) (a b c d : G → ℤ)
    (hr : RealReads v a b c d) :
    (∑ z : G,a z)=(∑ z : G,b z) ∧
    (∑ z : G,a z)=(∑ z : G,c z) ∧
    (∑ z : G,a z)=(∑ z : G,d z) := by
  rcases hr with ⟨ha,hb,hc,hd⟩
  have e₁ := realPush_total Prod.fst v
  have e₂ := realPush_total Prod.snd v
  have e₃ := realPush_total (fun p : G × G => p.1*p.2) v
  have e₄ := realPush_total (fun p : G × G => p.2*p.1) v
  rw [ha] at e₁
  change (∑ z : G, (a z:ℝ))=∑ p : G × G, v p at e₁
  rw [hb] at e₂
  change (∑ z : G, (b z:ℝ))=∑ p : G × G, v p at e₂
  rw [hc] at e₃
  change (∑ z : G, (c z:ℝ))=∑ p : G × G, v p at e₃
  rw [hd] at e₄
  change (∑ z : G, (d z:ℝ))=∑ p : G × G, v p at e₄
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast e₁.trans e₂.symm
  · exact_mod_cast e₁.trans e₃.symm
  · exact_mod_cast e₁.trans e₄.symm

theorem real_feasible_nonnegative (a b c d : G → ℤ)
    (hr : RealFeasible a b c d) :
    (∀ z, 0≤a z) ∧ (∀ z, 0≤b z) ∧ (∀ z, 0≤c z) ∧ (∀ z, 0≤d z) := by
  rcases hr with ⟨v,hv,hr⟩
  exact real_reads_nonnegative v a b c d hv hr

theorem real_feasible_totals (a b c d : G → ℤ)
    (hr : RealFeasible a b c d) :
    (∑ z : G,a z)=(∑ z : G,b z) ∧
    (∑ z : G,a z)=(∑ z : G,c z) ∧
    (∑ z : G,a z)=(∑ z : G,d z) := by
  rcases hr with ⟨v,_,hr⟩
  exact real_reads_totals v a b c d hr

omit [Group G] [DecidableEq G] in
theorem total_zero_nonnegative (a : G → ℤ) (ha : ∀ z, 0≤a z)
    (ht : (∑ z : G,a z)=0) : a=0 := by
  funext z
  apply le_antisymm _ (ha z)
  calc
    a z ≤ ∑ x : G,a x := Finset.single_le_sum (fun x _ => ha x) (Finset.mem_univ z)
    _ = 0 := ht

omit [Group G] [DecidableEq G] in
theorem positive_atom (a : G → ℤ) (ha : ∀ z, 0≤a z)
    (ht : 0 < ∑ z : G,a z) : ∃ z, 0<a z := by
  by_contra! h
  have hz (z : G) : a z=0 := le_antisymm (h z) (ha z)
  simp [hz] at ht

omit [Group G] [Fintype G] in
theorem subtract_atom_nonnegative (a : G → ℤ) (ha : ∀ z, 0≤a z)
    (x : G) (hx : 0<a x) : ∀ z, 0≤(a-delta x) z := by
  intro z
  change 0≤a z-(if z=x then 1 else 0)
  by_cases hz : z=x
  · subst z; simp; omega
  · simp [hz,ha z]

omit [Group G] in
theorem mass_one_atom (a : G → ℤ) (ha : ∀ z, 0≤a z)
    (ht : (∑ z : G,a z)=1) : ∃ x, a=delta x := by
  obtain ⟨x,hx⟩ := positive_atom a ha (by rw [ht]; norm_num)
  have hz : (∑ z : G,(a-delta x) z)=0 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,ht,total_delta,sub_self]
  have hf := total_zero_nonnegative (a-delta x) (subtract_atom_nonnegative a ha x hx) hz
  exact ⟨x,sub_eq_zero.mp hf⟩

omit [Group G] in
theorem mass_two_atoms (a : G → ℤ) (ha : ∀ z, 0≤a z)
    (ht : (∑ z : G,a z)=2) : ∃ x y, a=pair x y := by
  obtain ⟨x,hx⟩ := positive_atom a ha (by rw [ht]; norm_num)
  have hz : (∑ z : G,(a-delta x) z)=1 := by
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,ht,total_delta]
    norm_num
  obtain ⟨y,hy⟩ := mass_one_atom (a-delta x) (subtract_atom_nonnegative a ha x hx) hz
  refine ⟨x,y,?_⟩
  unfold pair
  calc
    a = (a-delta x)+delta x := by abel
    _ = _ := by rw [hy]; abel

/-- A concentrated first input forces the whole nonnegative law from the
integer second input, regardless of its mass or the two output targets. -/
theorem concentrated_left_positive (a b c d : G → ℤ) (x : G)
    (ha : ∀ z, z≠x → a z=0) (hr : RealFeasible a b c d) :
    PositiveFeasible a b c d := by
  rcases hr with ⟨v,hv,hr⟩
  have ya := hr.1
  have yb := hr.2.1
  have zeros (z y : G) (hz : z≠x) : v (z,y)=0 := by
    have hsum : rowSum v z=0 := by
      rw [←real_left,ya]
      change (a z:ℝ)=0
      rw [ha z hz]
      norm_num
    have le : v (z,y)≤rowSum v z := by
      unfold rowSum
      exact Finset.single_le_sum (fun j _ => hv (z,j)) (Finset.mem_univ y)
    rw [hsum] at le
    exact le_antisymm le (hv _)
  have val (y : G) : v (x,y)=(b y:ℝ) := by
    have he : colSum v y=(b y:ℝ) := by rw [←real_right,yb]
    unfold colSum at he
    rw [Finset.sum_eq_single x] at he
    · exact he
    · intro z _ hz; exact zeros z y hz
    · intro hz; exact (hz (Finset.mem_univ x)).elim
  let w : G × G → ℤ := fun p => if p.1=x then b p.2 else 0
  have eqv : (fun p => (w p:ℝ))=v := by
    funext p
    rcases p with ⟨z,y⟩
    by_cases hz : z=x
    · subst z; simp [w,val]
    · simp [w,hz,zeros z y hz]
  refine ⟨w,?_,actual_reads_of_cast w a b c d (by rw [eqv]; exact hr)⟩
  intro p
  have h := hv p
  rw [←eqv] at h
  change (0:ℝ)≤(w p:ℝ) at h
  exact_mod_cast h

/-- The symmetric concentration argument for the second input. -/
theorem concentrated_right_positive (a b c d : G → ℤ) (y : G)
    (hb : ∀ z, z≠y → b z=0) (hr : RealFeasible a b c d) :
    PositiveFeasible a b c d := by
  rcases hr with ⟨v,hv,hr⟩
  have ya := hr.1
  have yb := hr.2.1
  have zeros (x z : G) (hz : z≠y) : v (x,z)=0 := by
    have hsum : colSum v z=0 := by
      rw [←real_right,yb]
      change (b z:ℝ)=0
      rw [hb z hz]
      norm_num
    have le : v (x,z)≤colSum v z := by
      unfold colSum
      exact Finset.single_le_sum (fun j _ => hv (j,z)) (Finset.mem_univ x)
    rw [hsum] at le
    exact le_antisymm le (hv _)
  have val (x : G) : v (x,y)=(a x:ℝ) := by
    have he : rowSum v x=(a x:ℝ) := by rw [←real_left,ya]
    unfold rowSum at he
    rw [Finset.sum_eq_single y] at he
    · exact he
    · intro z _ hz; exact zeros x z hz
    · intro hz; exact (hz (Finset.mem_univ y)).elim
  let w : G × G → ℤ := fun p => if p.2=y then a p.1 else 0
  have eqv : (fun p => (w p:ℝ))=v := by
    funext p
    rcases p with ⟨x,z⟩
    by_cases hz : z=y
    · subst z; simp [w,val]
    · simp [w,hz,zeros x z hz]
  refine ⟨w,?_,actual_reads_of_cast w a b c d (by rw [eqv]; exact hr)⟩
  intro p
  have h := hv p
  rw [←eqv] at h
  change (0:ℝ)≤(w p:ℝ) at h
  exact_mod_cast h

/-- Real feasibility of an integer target of mass zero or one already gives
an actual nonnegative integer lift; there are no lower-degree holes. -/
theorem degree_le_one_positive (a b c d : G → ℤ)
    (ht : (∑ z : G,a z)≤1) (hr : RealFeasible a b c d) :
    PositiveFeasible a b c d := by
  have ha := (real_feasible_nonnegative a b c d hr).1
  have ht0 : 0≤∑ z : G,a z := Finset.sum_nonneg (fun z _ => ha z)
  by_cases hz : (∑ z : G,a z)=0
  · have he := total_zero_nonnegative a ha hz
    apply concentrated_left_positive a b c d 1 _ hr
    intro z _
    simp [he]
  · have he : (∑ z : G,a z)=1 := by omega
    obtain ⟨x,hx⟩ := mass_one_atom a ha he
    apply concentrated_left_positive a b c d x _ hr
    intro z hz
    simp [hx,delta,hz]

/-- Complete ambient integer feasibility failure for distinct unit pairs,
without imposing any signed-lattice compatibility. -/
theorem exact_two_unit_ambient (x₀ x₁ y₀ y₁ : G) (hx : x₀≠x₁) (hy : y₀≠y₁)
    (c d : G → ℤ) :
    (RealFeasible (pair x₀ x₁) (pair y₀ y₁) c d ∧
      ¬ PositiveFeasible (pair x₀ x₁) (pair y₀ y₁) c d) ↔
    ∃ h : G, h≠1 ∧ h*h=1 ∧ x₁=x₀*h ∧ y₁=h*y₀ ∧ Commute h (y₀*x₀) ∧
      c=pair (x₀*y₀) (x₀*(h*y₀)) ∧ d=pair (y₀*x₀) ((h*y₀)*x₀) := by
  constructor
  · rintro ⟨⟨v,hv,hr,hc,hd,he⟩,hn⟩
    have hr' : realPush Prod.fst v=realDelta x₀+realDelta x₁ := by rw [hr,cast_pair]
    have hc' : realPush Prod.snd v=realDelta y₀+realDelta y₁ := by rw [hc,cast_pair]
    obtain ⟨t,h0,h1,ht,_⟩ := rectangleLaw_of_marginals v hv x₀ x₁ y₀ y₁ hx hy hr' hc'
    have t0 : t≠0 := by
      intro z
      apply hn
      rw [ht,z,endpoint_cast_zero] at hr hc hd he
      exact ⟨pair (x₀,y₁) (x₁,y₀),pair_nonnegative _ _,actual_reads_of_cast _ _ _ _ _ ⟨hr,hc,hd,he⟩⟩
    have t1 : t≠1 := by
      intro z
      apply hn
      rw [ht,z,endpoint_cast_one] at hr hc hd he
      exact ⟨pair (x₀,y₀) (x₁,y₁),pair_nonnegative _ _,actual_reads_of_cast _ _ _ _ _ ⟨hr,hc,hd,he⟩⟩
    rw [ht,rectangleLaw_forward] at hd
    rw [ht,rectangleLaw_reverse] at he
    have hf : IntegralWord (forwardWord x₀ x₁ y₀ y₁ t) := by intro z; exact ⟨c z,(congrFun hd z).symm⟩
    have hb : IntegralWord (reverseWord x₀ x₁ y₀ y₁ t) := by intro z; exact ⟨d z,(congrFun he z).symm⟩
    obtain ⟨hne,hh,hy',hcomm,ht'⟩ := (both_integral_iff x₀ x₁ y₀ y₁ hx hy t
      (lt_of_le_of_ne h0 (Ne.symm t0)) (lt_of_le_of_ne h1 t1)).mp ⟨hf,hb⟩
    let h := x₀⁻¹*x₁
    have hx' : x₁=x₀*h := by dsimp [h]; group
    refine ⟨h,hne,hh,hx',hy',hcomm,?_,?_⟩
    · rw [hx',hy',ht',forward_midpoint _ _ _ hh] at hd
      funext z
      exact_mod_cast (congrFun hd z).symm
    · rw [hx',hy',ht',reverse_midpoint _ _ _ hh hcomm] at he
      funext z
      exact_mod_cast (congrFun he z).symm
  · rintro ⟨h,hne,hh,rfl,rfl,hcomm,rfl,rfl⟩
    exact ⟨rectangle_real_feasible x₀ y₀ h hh hcomm,actual_rectangle_no_nonnegative x₀ y₀ h hne hh⟩

/-- The entire ambient degree-two nonnegative feasibility obstruction is
involutory; signed-lattice eligibility is a separate condition. -/
theorem exact_global_degree_two_ambient (a b c d : G → ℤ)
    (ht : (∑ z : G,a z)=2) :
    (RealFeasible a b c d ∧ ¬ PositiveFeasible a b c d) ↔
    ∃ x y h : G, h≠1 ∧ h*h=1 ∧ Commute h (y*x) ∧
      a=pair x (x*h) ∧ b=pair y (h*y) ∧
      c=pair (x*y) (x*(h*y)) ∧ d=pair (y*x) ((h*y)*x) := by
  constructor
  · rintro ⟨hr,hn⟩
    have ⟨ha,hb,_,_⟩ := real_feasible_nonnegative a b c d hr
    have hbt : (∑ z : G,b z)=2 := ((real_feasible_totals a b c d hr).1).symm.trans ht
    obtain ⟨x₀,x₁,hx⟩ := mass_two_atoms a ha ht
    obtain ⟨y₀,y₁,hy⟩ := mass_two_atoms b hb hbt
    have xd : x₀≠x₁ := by
      intro he
      apply hn
      apply concentrated_left_positive a b c d x₀ _ hr
      intro z hz
      simp [hx,←he,pair,delta,hz]
    have yd : y₀≠y₁ := by
      intro he
      apply hn
      apply concentrated_right_positive a b c d y₀ _ hr
      intro z hz
      simp [hy,←he,pair,delta,hz]
    have hh : RealFeasible (pair x₀ x₁) (pair y₀ y₁) c d ∧
        ¬ PositiveFeasible (pair x₀ x₁) (pair y₀ y₁) c d := by
      rw [←hx,←hy]
      exact ⟨hr,hn⟩
    obtain ⟨h,hne,hh,hx',hy',hc,ec,ed⟩ :=
      (exact_two_unit_ambient x₀ x₁ y₀ y₁ xd yd c d).mp hh
    exact ⟨x₀,y₀,h,hne,hh,hc,hx.trans (by rw [hx']),hy.trans (by rw [hy']),ec,ed⟩
  · rintro ⟨x,y,h,hne,hh,hc,rfl,rfl,rfl,rfl⟩
    exact ⟨rectangle_real_feasible x y h hh hc,actual_rectangle_no_nonnegative x y h hne hh⟩

/-- No nonidentity involution means integer real-feasible degree-two targets
are already positively integral, even without any signed-lattice assumption. -/
theorem degree_two_positive_of_no_involution (a b c d : G → ℤ)
    (ht : (∑ z : G,a z)=2) (hn : ∀ h : G,h*h=1 → h=1)
    (hr : RealFeasible a b c d) : PositiveFeasible a b c d := by
  by_contra hp
  obtain ⟨x,y,h,hne,hh,_,_,_,_,_⟩ := (exact_global_degree_two_ambient a b c d ht).mp ⟨hr,hp⟩
  exact hne (hn h hh)

/-- Complete true relative-lattice degree-two classification, with arbitrary
integer input and output tables on the actual four-face group observer.
Only the first mass is specified; real feasibility supplies all other totals
and nonnegativity. -/
theorem exact_global_degree_two_hole (a b c d : G → ℤ)
    (ht : (∑ z : G,a z)=2) :
    (RealFeasible a b c d ∧ SignedFeasible a b c d ∧ ¬ PositiveFeasible a b c d) ↔
    ∃ x y h : G, h≠1 ∧ h*h=1 ∧ Commute h (y*x) ∧ twistedU h=0 ∧
      a=pair x (x*h) ∧ b=pair y (h*y) ∧
      c=pair (x*y) (x*(h*y)) ∧ d=pair (y*x) ((h*y)*x) := by
  constructor
  · rintro ⟨hr,hs,hn⟩
    obtain ⟨x,y,h,hne,hh,hc,ea,eb,ec,ed⟩ :=
      (exact_global_degree_two_ambient a b c d ht).mp ⟨hr,hn⟩
    rw [ea,eb,ec,ed] at hs
    have hu := (actual_rectangle_signed_iff x y h).mp hs
    exact ⟨x,y,h,hne,hh,hc,hu,ea,eb,ec,ed⟩
  · rintro ⟨x,y,h,hne,hh,hc,hu,rfl,rfl,rfl,rfl⟩
    exact actual_involution_hole x y h hne hh hc hu

/-- Degree two is the minimal positive hole degree precisely when the
actual twisted moment kills some nonidentity involution. -/
theorem exists_degree_two_hole_iff :
    (∃ a b c d : G → ℤ, (∑ z : G,a z)=2 ∧
      RealFeasible a b c d ∧ SignedFeasible a b c d ∧ ¬ PositiveFeasible a b c d) ↔
    ∃ h : G, h≠1 ∧ h*h=1 ∧ twistedU h=0 := by
  constructor
  · rintro ⟨a,b,c,d,ht,hr,hs,hn⟩
    obtain ⟨x,y,h,hne,hh,_,hu,_,_,_,_⟩ := (exact_global_degree_two_hole a b c d ht).mp ⟨hr,hs,hn⟩
    exact ⟨h,hne,hh,hu⟩
  · rintro ⟨h,hne,hh,hu⟩
    refine ⟨pair 1 h,pair 1 h,pair 1 h,pair 1 h,total_pair 1 h,?_⟩
    have hc : Commute h ((1:G)*1) := by simp
    simpa [RealFeasible,SignedFeasible,PositiveFeasible,RealReads,ActualReads] using actual_involution_hole (1:G) (1:G) h hne hh hc hu

/-- The ambient and relative existence tests differ exactly in twisted
eligibility; a nonidentity involution is already sufficient in the ambient
integer target lattice. -/
theorem exists_degree_two_ambient_failure_iff :
    (∃ a b c d : G → ℤ, (∑ z : G,a z)=2 ∧
      RealFeasible a b c d ∧ ¬ PositiveFeasible a b c d) ↔
    ∃ h : G, h≠1 ∧ h*h=1 := by
  constructor
  · rintro ⟨a,b,c,d,ht,hr,hn⟩
    obtain ⟨x,y,h,hne,hh,_,_,_,_,_⟩ := (exact_global_degree_two_ambient a b c d ht).mp ⟨hr,hn⟩
    exact ⟨h,hne,hh⟩
  · rintro ⟨h,hne,hh⟩
    refine ⟨pair 1 h,pair 1 h,pair 1 h,pair 1 h,total_pair 1 h,?_⟩
    apply (exact_global_degree_two_ambient _ _ _ _ (total_pair 1 h)).mpr
    exact ⟨1,1,h,hne,hh,by simp,by simp,by simp,by simp,by simp⟩

/-- If every nonidentity involution has nonzero actual twisted moment,
then every real and signed feasible integer target of degree at most two
already has a nonnegative integer lift. -/
theorem degree_le_two_positive_of_no_eligible (a b c d : G → ℤ)
    (ht : (∑ z : G,a z)≤2)
    (he : ∀ h : G,h*h=1 → twistedU h=0 → h=1)
    (hr : RealFeasible a b c d) (hs : SignedFeasible a b c d) :
    PositiveFeasible a b c d := by
  by_cases hz : (∑ z : G,a z)≤1
  · exact degree_le_one_positive a b c d hz hr
  · have ht' : (∑ z : G,a z)=2 := by omega
    by_contra hp
    obtain ⟨x,y,h,hne,hh,_,hu,_,_,_,_⟩ :=
      (exact_global_degree_two_hole a b c d ht').mp ⟨hr,hs,hp⟩
    exact hne (he h hh hu)


end
end D5.S3.Combinatorics.Probability.GlobalDegreeTwoHoles
