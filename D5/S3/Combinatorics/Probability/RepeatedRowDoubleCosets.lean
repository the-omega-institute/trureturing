/- GID: D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/RepeatedRowDoubleCosets
   mirror-E: none(waiver:finite-group-repeated-row-double-cosets)
   anchors: []
   utility: none
   digest: Exact cyclic double-coset geometry of positive repeated-row observation support and cardinal fibres. -/
import D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.RepeatedRowDoubleCosets
open Finset
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles

noncomputable section
variable {G : Type*} [Group G]

/-- Literal double-coset membership in the two cyclic translation groups. -/
def CyclicDoubleCoset (h k u v : G) : Prop :=
  ∃ a : Subgroup.zpowers h, ∃ b : Subgroup.zpowers k, v=(a:G)*u*(b:G)

theorem double_refl (h k u : G) : CyclicDoubleCoset h k u u :=
  ⟨1,1,by simp⟩

theorem double_symm (h k u v : G) (hv : CyclicDoubleCoset h k u v) :
    CyclicDoubleCoset h k v u := by
  obtain ⟨a,b,hv⟩ := hv
  refine ⟨a⁻¹,b⁻¹,?_⟩
  rw [hv]
  change u=(a:G)⁻¹*((a:G)*u*(b:G))*(b:G)⁻¹
  group

theorem double_trans (h k u v w : G) (hv : CyclicDoubleCoset h k u v)
    (hw : CyclicDoubleCoset h k v w) : CyclicDoubleCoset h k u w := by
  obtain ⟨a,b,hv⟩ := hv
  obtain ⟨c,d,hw⟩ := hw
  refine ⟨c*a,b*d,?_⟩
  rw [hw,hv]
  change (c:G)*((a:G)*u*(b:G))*(d:G)=((c:G)*(a:G))*u*((b:G)*(d:G))
  group

theorem orbit_nonnegative_right_pow (h k u : G) (i : ℕ) :
    ShiftOrbit h k u (u*k^i) := by
  induction i with
  | zero => rw [pow_zero,mul_one]; exact Relation.EqvGen.refl _
  | succ i ih =>
    rw [pow_succ,←mul_assoc]
    exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inr rfl))

theorem orbit_left_zpow (h k u : G) (i : ℤ) : ShiftOrbit h k u (h^i*u) := by
  cases i with
  | ofNat n =>
    change ShiftOrbit h k u (h^(n:ℤ)*u)
    rw [zpow_natCast]
    exact shiftOrbit_pow_left h k u n
  | negSucc n =>
    have e := shiftOrbit_pow_left h k (h^(Int.negSucc n)*u) (n+1)
    have he : h^(n+1)*(h^(Int.negSucc n)*u)=u := by
      rw [zpow_negSucc,←mul_assoc]
      simp
    rw [he] at e
    exact Relation.EqvGen.symm _ _ e

theorem orbit_right_zpow (h k u : G) (i : ℤ) : ShiftOrbit h k u (u*k^i) := by
  cases i with
  | ofNat n =>
    change ShiftOrbit h k u (u*k^(n:ℤ))
    rw [zpow_natCast]
    exact orbit_nonnegative_right_pow h k u n
  | negSucc n =>
    have e := orbit_nonnegative_right_pow h k (u*k^(Int.negSucc n)) (n+1)
    have he : (u*k^(Int.negSucc n))*k^(n+1)=u := by
      rw [zpow_negSucc,mul_assoc]
      simp
    rw [he] at e
    exact Relation.EqvGen.symm _ _ e

/-- The full equivalence-generated observation orbit is exactly a cyclic
double coset. Both positive and negative integer powers are included. -/
theorem shiftOrbit_iff_doubleCoset (h k u v : G) :
    ShiftOrbit h k u v ↔ CyclicDoubleCoset h k u v := by
  constructor
  · intro hv
    unfold ShiftOrbit at hv
    induction hv with
    | rel a b hab =>
      have h' : h ∈ Subgroup.zpowers h := Subgroup.mem_zpowers h
      have k' : k ∈ Subgroup.zpowers k := Subgroup.mem_zpowers k
      rcases hab with rfl|rfl
      · exact ⟨⟨h,h'⟩,1,by simp⟩
      · exact ⟨1,⟨k,k'⟩,by simp⟩
    | refl a => exact double_refl h k a
    | symm a b _ ih => exact double_symm h k a b ih
    | trans a b c _ _ ih₁ ih₂ => exact double_trans h k a b c ih₁ ih₂
  · rintro ⟨a,b,rfl⟩
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp a.property
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp b.property
    rw [←hi,←hj]
    exact Relation.EqvGen.trans _ _ _ (orbit_left_zpow h k u i)
      (orbit_right_zpow h k (h^i*u) j)

def cyclicOrbitMap (h k u : G) :
    Subgroup.zpowers h × Subgroup.zpowers k → {v : G // ShiftOrbit h k u v} :=
  fun p => ⟨(p.1:G)*u*(p.2:G),(shiftOrbit_iff_doubleCoset h k u _).mpr ⟨p.1,p.2,rfl⟩⟩

theorem cyclicOrbitMap_surjective (h k u : G) :
    Function.Surjective (cyclicOrbitMap h k u) := by
  intro v
  obtain ⟨a,b,hv⟩ := (shiftOrbit_iff_doubleCoset h k u v.val).mp v.property
  exact ⟨(a,b),Subtype.ext hv.symm⟩

/-- The subgroup intersection H ∩ u K u⁻¹ as a literal subtype. -/
def OrbitIntersection (h k u : G) :=
  {a : Subgroup.zpowers h // u⁻¹*(a:G)*u∈Subgroup.zpowers k}

def intersectionRight (h k u : G) (a : OrbitIntersection h k u) : Subgroup.zpowers k :=
  ⟨u⁻¹*(a.val:G)*u,a.property⟩

/-- Each cyclic double-coset fibre is exactly a translate of the subgroup
intersection. No orbit-stabilizer cardinal theorem is assumed here. -/
def orbitFiberEquiv (h k u : G) (v : {v : G // ShiftOrbit h k u v})
    (p : Subgroup.zpowers h × Subgroup.zpowers k) (hp : cyclicOrbitMap h k u p=v) :
    OrbitIntersection h k u ≃ {q // cyclicOrbitMap h k u q=v} where
  toFun a := ⟨(p.1*a.val,(intersectionRight h k u a)⁻¹*p.2),by
    apply Subtype.ext
    have he := congrArg Subtype.val hp
    change ((p.1:G)*(a.val:G))*u*((u⁻¹*(a.val:G)*u)⁻¹*(p.2:G))=v.val
    rw [←he]
    change ((p.1:G)*(a.val:G))*u*((u⁻¹*(a.val:G)*u)⁻¹*(p.2:G))=(p.1:G)*u*(p.2:G)
    group⟩
  invFun q := ⟨p.1⁻¹*q.val.1,by
    have he : (p.1:G)*u*(p.2:G)=(q.val.1:G)*u*(q.val.2:G) := by
      exact (congrArg Subtype.val hp).trans (congrArg Subtype.val q.property).symm
    change u⁻¹*((p.1:G)⁻¹*(q.val.1:G))*u∈Subgroup.zpowers k
    have he' : u⁻¹*((p.1:G)⁻¹*(q.val.1:G))*u=(p.2:G)*(q.val.2:G)⁻¹ := by
      calc
        _ = u⁻¹*(p.1:G)⁻¹*((q.val.1:G)*u*(q.val.2:G))*(q.val.2:G)⁻¹ := by group
        _ = u⁻¹*(p.1:G)⁻¹*((p.1:G)*u*(p.2:G))*(q.val.2:G)⁻¹ := by rw [he]
        _ = _ := by group
    rw [he']
    exact (Subgroup.zpowers k).mul_mem p.2.property ((Subgroup.zpowers k).inv_mem q.val.2.property)⟩
  left_inv a := by
    apply Subtype.ext
    change p.1⁻¹*(p.1*a.val)=a.val
    group
  right_inv q := by
    apply Subtype.ext
    apply Prod.ext
    · change p.1*(p.1⁻¹*q.val.1)=q.val.1
      group
    · apply Subtype.ext
      have he : (p.1:G)*u*(p.2:G)=(q.val.1:G)*u*(q.val.2:G) := by
        exact (congrArg Subtype.val hp).trans (congrArg Subtype.val q.property).symm
      change (u⁻¹*((p.1:G)⁻¹*(q.val.1:G))*u)⁻¹*(p.2:G)=(q.val.2:G)
      calc
        _ = u⁻¹*(q.val.1:G)⁻¹*((p.1:G)*u*(p.2:G)) := by group
        _ = u⁻¹*(q.val.1:G)⁻¹*((q.val.1:G)*u*(q.val.2:G)) := by rw [he]
        _ = _ := by group

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Exact multiplicative cardinal identity for the two-translation orbit. -/
theorem orbit_card_mul_intersection (h k u : G) :
    (orbitSupport h k u).card * Nat.card (OrbitIntersection h k u) =
    orderOf h * orderOf k := by
  classical
  let A := Subgroup.zpowers h × Subgroup.zpowers k
  let B := {v : G // ShiftOrbit h k u v}
  let f : A → B := cyclicOrbitMap h k u
  let chooseP : B → A := fun v => Classical.choose (cyclicOrbitMap_surjective h k u v)
  have hp (v : B) : f (chooseP v)=v := Classical.choose_spec (cyclicOrbitMap_surjective h k u v)
  have fiberCard (v : B) : Nat.card {q : A // f q=v}=Nat.card (OrbitIntersection h k u) :=
    (Nat.card_congr (orbitFiberEquiv h k u v (chooseP v) (hp v))).symm
  have e : Nat.card A=Nat.card B * Nat.card (OrbitIntersection h k u) := by
    rw [←Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
    simp_rw [fiberCard]
    simp [Nat.card_eq_fintype_card]
  have eb : Nat.card B=(orbitSupport h k u).card := by
    have equiv : B≃{v // v∈orbitSupport h k u} := {
      toFun := fun v => ⟨v.val,(mem_orbitSupport h k u v.val).mpr v.property⟩
      invFun := fun v => ⟨v.val,(mem_orbitSupport h k u v.val).mp v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [eb] at e
  unfold A at e
  rw [Nat.card_prod,Nat.card_zpowers,Nat.card_zpowers] at e
  exact e.symm

/-- Direct connection from the actual positive repeated observation criterion
to subgroup double-coset support. -/
theorem repeated_hole_iff_cyclic_doubleCoset (x h : G) (b : G → ℤ) (hne : h≠1) :
    (RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b))) ↔
    (∀ v,0≤b v) ∧ (∃ u : G, ∀ v,CyclicDoubleCoset h (x*h*x⁻¹) u v → 0<b v) ∧ twistedU h=0 := by
  rw [repeated_arbitrary_integer_hole_iff x h b hne]
  simp only [shiftOrbit_iff_doubleCoset]

omit [DecidableEq G] in
theorem orbit_card_eq_order_iff_intersection (h k u : G) (hk : orderOf k=orderOf h) :
    (orbitSupport h k u).card=orderOf h ↔
    ∀ a : Subgroup.zpowers h, u⁻¹*(a:G)*u∈Subgroup.zpowers k := by
  have hc := orbit_card_mul_intersection h k u
  rw [hk] at hc
  constructor
  · intro he
    rw [he] at hc
    have cardI : Nat.card (OrbitIntersection h k u)=orderOf h :=
      Nat.mul_left_cancel (orderOf_pos h) hc
    let f : OrbitIntersection h k u → Subgroup.zpowers h := Subtype.val
    have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
      ⟨Subtype.val_injective,by rw [cardI,Nat.card_zpowers]⟩
    intro a
    obtain ⟨b,hb⟩ := hf.2 a
    change b.val=a at hb
    rw [←hb]
    exact b.property
  · intro he
    let e : OrbitIntersection h k u ≃ Subgroup.zpowers h := {
      toFun := Subtype.val
      invFun := fun a => ⟨a,he a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have cardI : Nat.card (OrbitIntersection h k u)=orderOf h := by
      rw [Nat.card_congr e,Nat.card_zpowers]
    rw [cardI] at hc
    exact Nat.mul_right_cancel (orderOf_pos h) hc

omit [Fintype G] [DecidableEq G] in
theorem conjugate_zpow (x h : G) (i : ℤ) :
    (x*h*x⁻¹)^i=x*h^i*x⁻¹ := by
  have h := map_zpow (MulAut.conj x) h i
  simpa only [MulAut.conj_apply] using h.symm

omit [Fintype G] [DecidableEq G] in
theorem mem_conjugate_zpowers_iff (x h a : G) :
    a∈Subgroup.zpowers (x*h*x⁻¹) ↔ x⁻¹*a*x∈Subgroup.zpowers h := by
  rw [Subgroup.mem_zpowers_iff,Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [conjugate_zpow] at hi
    rw [←hi]
    group
  · rintro ⟨i,hi⟩
    refine ⟨i,?_⟩
    rw [conjugate_zpow,hi]
    group

omit [DecidableEq G] in
theorem normalizer_iff_inverse_preserves (h z : G) :
    z∈Subgroup.normalizer (Subgroup.zpowers h : Set G) ↔
    ∀ a : Subgroup.zpowers h, z⁻¹*(a:G)*z∈Subgroup.zpowers h := by
  constructor
  · intro hn a
    have he := (Subgroup.mem_normalizer_iff.mp hn) (z⁻¹*(a:G)*z)
    apply he.mpr
    have e : z*(z⁻¹*(a:G)*z)*z⁻¹=(a:G) := by group
    rw [e]
    exact a.property
  · intro hf
    let f : Subgroup.zpowers h → Subgroup.zpowers h := fun a => ⟨z⁻¹*(a:G)*z,hf a⟩
    have hinj : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      have e := congrArg Subtype.val he
      change z⁻¹*(a:G)*z=z⁻¹*(b:G)*z at e
      exact mul_left_cancel (mul_right_cancel e)
    have hs := Finite.surjective_of_injective hinj
    apply Subgroup.mem_normalizer_iff.mpr
    intro a
    constructor
    · intro ha
      obtain ⟨b,hb⟩ := hs ⟨a,ha⟩
      have e := congrArg Subtype.val hb
      change z⁻¹*(b:G)*z=a at e
      rw [←e]
      have e' : z*(z⁻¹*(b:G)*z)*z⁻¹=(b:G) := by group
      rw [e']
      exact b.property
    · intro ha
      have e := hf ⟨z*a*z⁻¹,ha⟩
      change z⁻¹*(z*a*z⁻¹)*z∈Subgroup.zpowers h at e
      have e' : z⁻¹*(z*a*z⁻¹)*z=a := by group
      rwa [e'] at e

omit [DecidableEq G] in
theorem orbit_card_eq_order_iff_normalizer (x h u : G) :
    (orbitSupport h (x*h*x⁻¹) u).card=orderOf h ↔
    u*x∈Subgroup.normalizer (Subgroup.zpowers h : Set G) := by
  have hk : orderOf (x*h*x⁻¹)=orderOf h := by
    symm
    apply SemiconjBy.orderOf_eq x
    unfold SemiconjBy
    group
  rw [orbit_card_eq_order_iff_intersection h _ u hk,normalizer_iff_inverse_preserves]
  constructor <;> intro hh a
  · have e := (mem_conjugate_zpowers_iff x h (u⁻¹*(a:G)*u)).mp (hh a)
    have he : x⁻¹*(u⁻¹*(a:G)*u)*x=(u*x)⁻¹*(a:G)*(u*x) := by group
    rwa [he] at e
  · apply (mem_conjugate_zpowers_iff x h (u⁻¹*(a:G)*u)).mpr
    have he : x⁻¹*(u⁻¹*(a:G)*u)*x=(u*x)⁻¹*(a:G)*(u*x) := by group
    rw [he]
    exact hh a

def orbitIndicator (h k u : G) : G → ℤ := by
  classical
  exact fun v => if v∈orbitSupport h k u then 1 else 0

theorem orbitIndicator_total (h k u : G) :
    mass (orbitIndicator h k u)=((orbitSupport h k u).card:ℤ) := by
  classical
  unfold mass orbitIndicator
  rw [←Finset.sum_filter]
  have hS : Finset.univ.filter (fun v => v∈orbitSupport h k u)=orbitSupport h k u := by ext v; simp
  rw [hS]
  simp

theorem orbitIndicator_le (h k u : G) (b : G → ℤ) (hb : ∀ v,0≤b v)
    (ho : ∀ v,ShiftOrbit h k u v → 0<b v) :
    ∀ v, orbitIndicator h k u v≤b v := by
  classical
  intro v
  unfold orbitIndicator
  split
  · rename_i hv
    have e := ho v ((mem_orbitSupport h k u v).mp hv)
    omega
  · exact hb v

omit [Group G] [DecidableEq G] in
theorem nonnegative_difference_zero (a b : G → ℤ) (h : ∀ v,a v≤b v)
    (ht : mass a=mass b) : a=b := by
  have e : (∑ v : G,(b v-a v))=0 := by
    rw [Finset.sum_sub_distrib]
    change mass b-mass a=0
    rw [ht,sub_self]
  funext v
  have hle : b v-a v≤∑ z : G,(b z-a z) :=
    Finset.single_le_sum (fun z _ => sub_nonneg.mpr (h z)) (Finset.mem_univ v)
  rw [e] at hle
  exact le_antisymm (h v) (by omega)

/-- At the exact minimum degree orderOf h, the entire second marginal is
the uniform integer indicator of a single orbit, and the return product
normalizes the cyclic subgroup. This characterizes all minimum-degree
repeated-row baseline holes for that transfer element. -/
theorem repeated_minimum_hole_iff_normalizer (x h : G) (b : G → ℤ)
    (hne : h≠1) (ht : mass b=(orderOf h:ℤ)) :
    (RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b))) ↔
    twistedU h=0 ∧ ∃ u : G, u*x∈Subgroup.normalizer (Subgroup.zpowers h : Set G) ∧
      b=orbitIndicator h (x*h*x⁻¹) u := by
  constructor
  · intro hh
    obtain ⟨hb,⟨u,ho⟩,hu⟩ := (repeated_arbitrary_integer_hole_iff x h b hne).mp hh
    let k := x*h*x⁻¹
    have le₁ : (orderOf h:ℤ)≤((orbitSupport h k u).card:ℤ) := by
      exact_mod_cast orbit_card_lower h k u
    have le₂ : ((orbitSupport h k u).card:ℤ)≤mass b := by
      rw [←orbitIndicator_total]
      exact Finset.sum_le_sum (fun v _ => orbitIndicator_le h k u b hb ho v)
    rw [ht] at le₂
    have hc : (orbitSupport h k u).card=orderOf h := by
      exact_mod_cast le_antisymm le₂ le₁
    have hi : orbitIndicator h k u=b := nonnegative_difference_zero _ _ (orbitIndicator_le h k u b hb ho) (by rw [orbitIndicator_total,hc,ht])
    exact ⟨hu,u,(orbit_card_eq_order_iff_normalizer x h u).mp hc,hi.symm⟩
  · rintro ⟨hu,u,_,rfl⟩
    apply (repeated_arbitrary_integer_hole_iff x h _ hne).mpr
    refine ⟨?_,⟨u,?_⟩,hu⟩
    · intro v
      classical
      unfold orbitIndicator
      split <;> norm_num
    · intro v hv
      classical
      unfold orbitIndicator
      simp [(mem_orbitSupport h (x*h*x⁻¹) u v).mpr hv]


/-- For each individual double coset, its integer indicator is an exact
baseline target. Its degree times the cyclic intersection cardinality is
the square of the transfer order; signed eligibility is the only remaining
obstruction. -/
theorem doubleCoset_indicator_hole_iff (x h u : G) (hne : h≠1) :
    let k := x*h*x⁻¹
    let b := orbitIndicator h k u
    (orbitSupport h k u).card * Nat.card (OrbitIntersection h k u) = orderOf h ^ 2 ∧
    mass b=((orbitSupport h k u).card:ℤ) ∧
    ((RealFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b)) ∧
    SignedFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b)) ∧
    ¬PositiveFeasible (repeatedInput x h b) b
      (product (rowTable x b)) (D5.S3.Combinatorics.Probability.BothOrderGroupMarginal.reverseProduct (rowTable x b))) ↔
    twistedU h=0) := by
  dsimp
  have hk : orderOf (x*h*x⁻¹)=orderOf h := by
    symm
    apply SemiconjBy.orderOf_eq x
    unfold SemiconjBy
    group
  refine ⟨?_,orbitIndicator_total _ _ _,?_⟩
  · rw [orbit_card_mul_intersection,hk,pow_two]
  · rw [repeated_arbitrary_integer_hole_iff x h _ hne]
    have hb : ∀ v,0≤orbitIndicator h (x*h*x⁻¹) u v := by
      intro v
      classical
      unfold orbitIndicator
      split <;> norm_num
    have ho : ∃ u' : G, ∀ v, ShiftOrbit h (x*h*x⁻¹) u' v → 0<orbitIndicator h (x*h*x⁻¹) u v := by
      refine ⟨u,?_⟩
      intro v hv
      classical
      unfold orbitIndicator
      simp [(mem_orbitSupport h (x*h*x⁻¹) u v).mpr hv]
    simp [hb,ho]


end
end D5.S3.Combinatorics.Probability.RepeatedRowDoubleCosets
