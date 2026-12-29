/- GID: D5/S3/Combinatorics/Probability/WeightedRowNonnormality
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/WeightedRowNonnormality
   mirror-E: none(waiver:finite-group-weighted-two-row-nonnormality)
   anchors: []
   utility: none
   digest: Actual nonnormal cyclic and quaternion obstruction; exact fixed-transfer two-row normality. -/
import D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion
import D5.S3.Combinatorics.Probability.RepeatedRowDoubleCosets
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.WeightedRowNonnormality
open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.GlobalOrderDefect
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowDoubleCosets
open D5.S3.Combinatorics.Probability.SingletonRowOrderHoles
open D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion

noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem baseline_zero_words (x h : G) (b : G → ℤ) :
    IntWordEquations x h b (product (rowTable x b)) (reverseProduct (rowTable x b)) 0 := by
  constructor
  · intro y
    rw [rowTable_forward]
    simp [push]
  · intro y
    rw [rowTable_reverse]
    simp [push]

theorem orbitIndicator_left_invariant (h k u y : G) :
    orbitIndicator h k u (h*y)=orbitIndicator h k u y := by
  classical
  unfold orbitIndicator
  simp only [show h*y∈orbitSupport h k u ↔ y∈orbitSupport h k u by rw [mem_orbitSupport,mem_orbitSupport,orbit_left_iff]]

theorem orbitIndicator_right_invariant (h k u y : G) :
    orbitIndicator h k u (y*k)=orbitIndicator h k u y := by
  classical
  unfold orbitIndicator
  simp only [show y*k∈orbitSupport h k u ↔ y∈orbitSupport h k u by rw [mem_orbitSupport,mem_orbitSupport,orbit_right_iff]]

/-- Every integer mass in the real interval of a single complete
double-coset indicator is realizable as a fractional row transfer. -/
theorem indicator_weighted_real (x h u : G) (r : ℤ) (hne : h≠1)
    (h0 : 0≤r) (h1 : r≤((orbitSupport h (x*h*x⁻¹) u).card:ℤ)) :
    let b := orbitIndicator h (x*h*x⁻¹) u
    RealFeasible (weightedInput x h b r) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) := by
  dsimp
  let k := x*h*x⁻¹
  let b := orbitIndicator h k u
  change RealFeasible (weightedInput x h b r) b (product (rowTable x b)) (reverseProduct (rowTable x b))
  let f : G → ℝ := fun y => (r:ℝ)*orbitAllocation h k u y
  have hp := orbitSupport_pos h k u
  have hp' : (0:ℝ)<((orbitSupport h k u).card:ℝ) := by exact_mod_cast hp
  have hr0 : (0:ℝ)≤(r:ℝ) := by exact_mod_cast h0
  have hr1 : (r:ℝ)≤((orbitSupport h k u).card:ℝ) := by exact_mod_cast h1
  apply (weighted_real_iff x h b _ _ r hne).mpr
  refine ⟨f,?_,?_,?_,?_⟩
  · intro y
    classical
    dsimp [f,b]
    unfold orbitAllocation orbitIndicator
    by_cases hy : y∈orbitSupport h k u
    · simp [hy]
      exact ⟨by positivity,by
        have e : (r:ℝ)/((orbitSupport h k u).card:ℝ)≤1 := (div_le_iff₀ hp').mpr (by simpa using hr1)
        simpa [div_eq_mul_inv] using e⟩
    · simp [hy]
  · dsimp [f]
    rw [←Finset.mul_sum,orbitAllocation_total,mul_one]
  · intro y
    have he := (casts_word_equations_iff x h b _ _ 0).mpr (baseline_zero_words x h b)
    have e := he.1 y
    simp [castTable] at e
    dsimp [f]
    rw [orbitAllocation_left,sub_self]
    simpa [k] using e
  · intro y
    have he := (casts_word_equations_iff x h b _ _ 0).mpr (baseline_zero_words x h b)
    have e := he.2 y
    simp [castTable] at e
    dsimp [f]
    rw [orbitAllocation_right,sub_self]
    push_cast
    simpa [k,b] using e

/-- In a single orbit indicator no integer allocation preserving the two
baseline product words can move a strictly interior amount. -/
theorem indicator_weighted_positive_iff (x h u : G) (r : ℤ) (hne : h≠1) :
    let b := orbitIndicator h (x*h*x⁻¹) u
    PositiveFeasible (weightedInput x h b r) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ↔
    r=0 ∨ r=((orbitSupport h (x*h*x⁻¹) u).card:ℤ) := by
  dsimp
  let k := x*h*x⁻¹
  let b := orbitIndicator h k u
  change PositiveFeasible (weightedInput x h b r) b (product (rowTable x b)) (reverseProduct (rowTable x b)) ↔ r=0 ∨ r=((orbitSupport h k u).card:ℤ)
  have zeroW := baseline_zero_words x h b
  rw [weighted_positive_iff x h b _ _ r hne]
  constructor
  · rintro ⟨q,hcap,hm,hq⟩
    have eq (y : G) (hy : y∈orbitSupport h k u) : q y=q u := by
      have e := int_solution_diff_constant x h b _ _ q 0 hq zeroW u y ((mem_orbitSupport h k u y).mp hy)
      simpa using e
    have zero (y : G) (hy : y∉orbitSupport h k u) : q y=0 := by
      have h := hcap y
      have he : b y=0 := by
        classical
        simp [b,orbitIndicator,hy]
      rw [he] at h
      omega
    have hu : u∈orbitSupport h k u := (mem_orbitSupport h k u u).mpr (Relation.EqvGen.refl _)
    have hu' : b u=1 := by
      classical
      simp [b,orbitIndicator,hu]
    have hq0 := hcap u
    rw [hu'] at hq0
    have he : q u=0 ∨ q u=1 := by omega
    rcases he with e0|e1
    · have hzero : q=0 := by
        funext y
        classical
        by_cases hy : y∈orbitSupport h k u
        · rw [eq y hy,e0]; rfl
        · exact zero y hy
      rw [hzero] at hm
      left
      simpa [mass] using hm.symm
    · have hbq : q=b := by
        funext y
        classical
        by_cases hy : y∈orbitSupport h k u
        · rw [eq y hy,e1]
          simp [b,orbitIndicator,hy]
        · rw [zero y hy]
          simp [b,orbitIndicator,hy]
      rw [hbq] at hm
      right
      rw [←hm,orbitIndicator_total]
  · rintro (rfl|rfl)
    · refine ⟨0,?_,by simp [mass],zeroW⟩
      intro y
      classical
      unfold b orbitIndicator
      split <;> norm_num
    · refine ⟨b,?_,orbitIndicator_total _ _ _,?_,?_⟩
      · intro y
        classical
        unfold b orbitIndicator
        split <;> norm_num
      · intro y
        have e := zeroW.1 y
        simp at e
        dsimp [b,k]
        rw [orbitIndicator_left_invariant,sub_self]
        simpa [b,k,orbitIndicator_left_invariant] using e
      · intro y
        have e := zeroW.2 y
        simp at e
        dsimp [b,k]
        rw [orbitIndicator_right_invariant,sub_self]
        simpa [b,k,orbitIndicator_right_invariant] using e

theorem indicator_weighted_signed_iff (x h u : G) (r : ℤ) :
    let b := orbitIndicator h (x*h*x⁻¹) u
    SignedFeasible (weightedInput x h b r) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ↔ r • twistedU h=0 := by
  dsimp
  rw [weighted_signed_iff x h _ _ _ 0 r (baseline_zero_words x h _)]
  simp [mass]

/-- A nonnormal return creates a true hole whose transferred row mass is
the actual order of h, strictly smaller than its double-coset size. -/
theorem nonnormal_cyclic_actual_hole (x h u : G) (hne : h≠1)
    (hn : u*x∉Subgroup.normalizer (Subgroup.zpowers h : Set G)) :
    let b := orbitIndicator h (x*h*x⁻¹) u
    let r := (orderOf h:ℤ)
    RealFeasible (weightedInput x h b r) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    SignedFeasible (weightedInput x h b r) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (weightedInput x h b r) b
      (product (rowTable x b)) (reverseProduct (rowTable x b)) := by
  dsimp
  have hle := orbit_card_lower h (x*h*x⁻¹) u
  have hne' : orderOf h≠(orbitSupport h (x*h*x⁻¹) u).card := by
    intro e
    exact hn ((orbit_card_eq_order_iff_normalizer x h u).mp e.symm)
  have hlt : orderOf h<(orbitSupport h (x*h*x⁻¹) u).card := lt_of_le_of_ne hle hne'
  refine ⟨indicator_weighted_real x h u _ hne (by positivity) (by exact_mod_cast hle),
    (indicator_weighted_signed_iff x h u _).mpr (orderOf_smul_twistedU h),?_⟩
  intro hp
  rcases (indicator_weighted_positive_iff x h u _ hne).mp hp with e|e
  · have hpos : 0<orderOf h := orderOf_pos h
    have he : orderOf h=0 := by exact_mod_cast e
    omega
  · have he : orderOf h=(orbitSupport h (x*h*x⁻¹) u).card := by exact_mod_cast e
    exact hne' he

/-- Actual semigroup normality, expressed solely by the three exact
feasibility notions on the literal four-face observer. -/
def ObserverNormal : Prop :=
  ∀ a b c d : G → ℤ,RealFeasible a b c d → SignedFeasible a b c d → PositiveFeasible a b c d

theorem observer_not_normal_of_nonnormal_cyclic (h u : G) (hne : h≠1)
    (hn : u∉Subgroup.normalizer (Subgroup.zpowers h : Set G)) : ¬ObserverNormal (G:=G) := by
  intro hnormal
  have hh := nonnormal_cyclic_actual_hole (1:G) h u hne (by simpa using hn)
  dsimp at hh
  exact hh.2.2 (hnormal _ _ _ _ hh.1 hh.2.1)


/-- Generic quaternion relations kill the central square's actual twisted
moment. This supplies the native Q8-pattern obstruction independently of
the external finite Dedekind classification. -/
theorem quaternion_pattern_twisted_zero (r s h : G)
    (hsq : r*r=h) (hrel : r*s=h*(s*r)) (hs : Commute h s) :
    twistedU h=0 := by
  have hr : Commute h r := by
    rw [←hsq]
    change (r*r)*r=r*(r*r)
    group
  have hsr : Commute h (s*r) := hs.mul_right hr
  have hw : wedge r s+wedge r s=0 := by
    rw [←wedge_mul_left,hsq,wedge_commute h s hs]
  have e₁ := twistedU_defect (G:=G) r s
  have e₂ := twistedU_defect (G:=G) s r
  have eh := twistedU_defect (G:=G) h (s*r)
  unfold defect at e₁ e₂ eh
  rw [←hrel,wedge_commute h (s*r) hsr,map_zero] at eh
  have el : twistedU (r*s)-twistedU (s*r)=twistedU h := by
    calc
      _ = (twistedU (r*s)-twistedU h-twistedU (s*r))+twistedU h := by abel
      _ = _ := by rw [eh,zero_add]
  have er : twistedU (r*s)-twistedU (s*r)=twistedS (wedge r s)+twistedS (wedge r s) := by
    calc
      _ = (twistedU (r*s)-twistedU r-twistedU s)-(twistedU (s*r)-twistedU s-twistedU r) := by abel
      _ = _ := by rw [e₁,e₂,wedge_skew r s,map_neg,sub_neg_eq_add]
  rw [←el,er,←map_add,hw,map_zero]

theorem observer_not_normal_of_quaternion_pattern (r s h : G)
    (hne : h≠1) (hh : h*h=1) (hsq : r*r=h) (hrel : r*s=h*(s*r))
    (hs : Commute h s) : ¬ObserverNormal (G:=G) := by
  intro hnormal
  have hu := quaternion_pattern_twisted_zero r s h hsq hrel hs
  have hc : Commute h ((1:G)*1) := by simp
  have hole := actual_involution_hole (1:G) (1:G) h hne hh hc hu
  exact hole.2.2 (hnormal _ _ _ _ hole.1 hole.2.1)


section FiniteCoins
variable {I : Type*} [DecidableEq I]

/-- Equal-denomination bounded coins attain every integer between zero and
the total capacities. The proof constructs the allocation recursively. -/
theorem exists_bounded_sum (s : Finset I) (C : I → ℤ) (R : ℤ)
    (hC : ∀ i∈s,0≤C i) (h0 : 0≤R) (hR : R≤∑ i ∈ s,C i) :
    ∃ j : I → ℤ,(∀ i∈s,0≤j i ∧ j i≤C i) ∧ (∑ i ∈ s,j i)=R := by
  induction s using Finset.induction_on generalizing R with
  | empty =>
    have hr : R=0 := by simpa using le_antisymm (by simpa using hR) h0
    subst R
    exact ⟨0,by simp,by simp⟩
  | @insert a s hnot ih =>
    have hCa := hC a (Finset.mem_insert_self _ _)
    have hCs (i : I) (hi : i∈s) : 0≤C i := hC i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hnot] at hR
    let t := min R (C a)
    have ht0 : 0≤t := le_min h0 hCa
    have htR : t≤R := min_le_left _ _
    have htC : t≤C a := min_le_right _ _
    have hrem : R-t≤∑ i ∈ s,C i := by
      by_cases hh : R≤C a
      · have he : t=R := min_eq_left hh
        rw [he,sub_self]
        exact Finset.sum_nonneg hCs
      · have he : t=C a := min_eq_right (le_of_lt (lt_of_not_ge hh))
        rw [he]
        omega
    obtain ⟨j,hj,hs⟩ := ih (R-t) hCs (sub_nonneg.mpr htR) hrem
    let j' : I → ℤ := fun i => if i=a then t else j i
    refine ⟨j',?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi'
      · simp [j',ht0,htC]
      · have hn : i≠a := by intro h; apply hnot; rwa [←h]
        simpa [j',hn] using hj i hi'
    · rw [Finset.sum_insert hnot]
      have he : (∑ i ∈ s,j' i)=∑ i ∈ s,j i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hn : i≠a := by intro h; apply hnot; rwa [←h]
        simp [j',hn]
      rw [he,hs]
      simp [j']

end FiniteCoins

omit [DecidableEq G] in
theorem orbitIndex_mem_set (h k : G) (i : OrbitIndex h k) : i∈orbitIndexSet h k := by
  classical
  refine Quotient.inductionOn i ?_
  intro y
  unfold orbitIndexSet
  exact Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩

omit [DecidableEq G] in
theorem normalizer_all_indexCard (x h : G)
    (hn : ∀ z : G,z∈Subgroup.normalizer (Subgroup.zpowers h : Set G))
    (i : OrbitIndex h (x*h*x⁻¹)) : indexCard h (x*h*x⁻¹) i=orderOf h := by
  refine Quotient.inductionOn i ?_
  intro u
  change indexCard h (x*h*x⁻¹) (orbitIndex h (x*h*x⁻¹) u)=_
  rw [indexCard_orbitSupport,(orbit_card_eq_order_iff_normalizer x h u).mpr (hn (u*x))]

omit [DecidableEq G] in
theorem uniform_orbit_coinSum (x h : G)
    (hn : ∀ z : G,z∈Subgroup.normalizer (Subgroup.zpowers h : Set G))
    (j : OrbitIndex h (x*h*x⁻¹) → ℤ) :
    coinSum h (x*h*x⁻¹) j=(orderOf h:ℤ)*(∑ i ∈ orbitIndexSet h (x*h*x⁻¹),j i) := by
  classical
  unfold coinSum
  simp_rw [normalizer_all_indexCard x h hn]
  rw [Finset.mul_sum]

theorem twisted_residual_divisible_of_no_small_zero (h : G)
    (hs : ∀ r : ℤ,0≤r → r<(orderOf h:ℤ) → r • twistedU h=0 → r=0)
    (R : ℤ) (hR : R • twistedU h=0) :
    (orderOf h:ℤ)∣R := by
  let N := (orderOf h:ℤ)
  have hp : 0<N := by change (0:ℤ)<(orderOf h:ℤ); exact_mod_cast orderOf_pos h
  have he : R % N=R-N*(R/N) := by
    have e := Int.emod_add_mul_ediv R N
    omega
  have hmod : (R%N) • twistedU h=0 := by
    rw [he,sub_zsmul,mul_comm N, mul_zsmul,orderOf_smul_twistedU,smul_zero,hR]
    simp
  have hm := hs (R%N) (Int.emod_nonneg _ (ne_of_gt hp)) (Int.emod_lt_of_pos _ hp) hmod
  exact Int.dvd_of_emod_eq_zero hm

/-- Fixed-transfer normality of all two-row targets. The signed order
condition is expressed without a separate order API: no strictly positive
residue below the group element order may kill twistedU h. -/
def TransferNormal (x h : G) : Prop :=
  ∀ (b c d : G → ℤ) (r : ℤ), RealFeasible (weightedInput x h b r) b c d →
    SignedFeasible (weightedInput x h b r) b c d →
    PositiveFeasible (weightedInput x h b r) b c d

theorem transferNormal_iff (x h : G) (hne : h≠1) :
    TransferNormal x h ↔
    (∀ z : G,z∈Subgroup.normalizer (Subgroup.zpowers h : Set G)) ∧
    (∀ r : ℤ,0≤r → r<(orderOf h:ℤ) → r • twistedU h=0 → r=0) := by
  constructor
  · intro hn
    have hnormal (z : G) : z∈Subgroup.normalizer (Subgroup.zpowers h : Set G) := by
      by_contra hc
      let u := z*x⁻¹
      have he : u*x=z := by dsimp [u]; group
      have h' := nonnormal_cyclic_actual_hole x h u hne (by rw [he]; exact hc)
      dsimp at h'
      exact h'.2.2 (hn _ _ _ _ h'.1 h'.2.1)
    refine ⟨hnormal,?_⟩
    intro r hr0 hr1 hr
    let u := x⁻¹
    have he := (orbit_card_eq_order_iff_normalizer x h u).mpr (hnormal (u*x))
    have hreal := indicator_weighted_real x h u r hne hr0 (by rw [he]; exact hr1.le)
    have hsig := (indicator_weighted_signed_iff x h u r).mpr hr
    have hpos := hn _ _ _ _ hreal hsig
    rcases (indicator_weighted_positive_iff x h u r hne).mp hpos with e|e
    · exact e
    · rw [he] at e
      omega
  · rintro ⟨hn,hs⟩ b c d r hreal hsig
    obtain ⟨q,hcap,hz,hw,hR0,hR1⟩ := weighted_real_has_normalized_reference x h b c d r hne hreal
    have hU := (weighted_signed_iff x h b c d q r hw).mp hsig
    obtain ⟨m,hm⟩ := twisted_residual_divisible_of_no_small_zero h hs (r-mass q) hU
    let k := x*h*x⁻¹
    let C := OrbitCapacity h k b q
    have hp : (0:ℤ)<(orderOf h:ℤ) := by exact_mod_cast orderOf_pos h
    have hm0 : 0≤m := by
      rw [hm] at hR0
      exact nonneg_of_mul_nonneg_right hR0 hp
    have hm1 : m≤∑ i ∈ orbitIndexSet h k,C i := by
      rw [uniform_orbit_coinSum x h hn,hm] at hR1
      exact le_of_mul_le_mul_left hR1 hp
    classical
    obtain ⟨j,hj,hjs⟩ := exists_bounded_sum (orbitIndexSet h k) C m (fun i _ => capacity_nonnegative h k b q hcap i) hm0 hm1
    apply (weighted_positive_iff_orbit_coins x h b c d q r hne hw).mpr
    apply (normalized_bounded_coins x h b q r hcap hz).mpr
    refine ⟨j,fun i => hj i (orbitIndex_mem_set h k i),?_⟩
    rw [uniform_orbit_coinSum x h hn,hjs,hm]


end
end D5.S3.Combinatorics.Probability.WeightedRowNonnormality
