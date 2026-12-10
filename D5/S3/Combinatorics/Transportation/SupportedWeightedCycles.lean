/- GID: D5/S3/Combinatorics/Transportation/SupportedWeightedCycles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Transportation/SupportedWeightedCycles
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Dynamics.PeriodicPts.Defs, mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset, mathlib/module/Mathlib.Order.RelSeries]
   utility: none
   digest: Supported nonnegative tables over ordered additive groups admit bounded monotone simple cycle paths. -/

import D5.S3.Combinatorics.Transportation.SupportedBooleanCycles
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.RelSeries

/-! Finite fixed-margin tables over a linearly ordered additive group.
Weighted conservation supplies a signed simple cycle. An attained positive
bottleneck preserves feasibility and eliminates a disagreement. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Transportation.SupportedWeightedCycles

noncomputable section

open Finset Function
open SupportedBooleanCycles (Cycle red blue cells)
open scoped BigOperators

universe u v w
variable {U : Type u} {V : Type v} {G : Type w}
variable [Fintype U] [Fintype V]
variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

abbrev Table (U : Type u) (V : Type v) (G : Type w) := U → V → G

/-- Nonnegativity, allowed support, and every labeled margin of the reference table. -/
def Feasible (E : U → V → Prop) (N X : Table U V G) : Prop :=
  (∀ u v, 0 ≤ X u v) ∧ (∀ u v, ¬ E u v → X u v = 0) ∧
    (∀ u, ∑ v, X u v = ∑ v, N u v) ∧
    (∀ v, ∑ u, X u v = ∑ u, N u v)

/-- Both one-sided intervals are retained, including equality with the target. -/
def Toward (N X Y : Table U V G) : Prop :=
  ∀ u v, (X u v ≤ N u v → X u v ≤ Y u v ∧ Y u v ≤ N u v) ∧
    (N u v ≤ X u v → N u v ≤ Y u v ∧ Y u v ≤ X u v)

open Classical in
def disagreements (X N : Table U V G) : Finset (U × V) :=
  univ.filter fun z => X z.1 z.2 ≠ N z.1 z.2

open Classical in
/-- An actual uniform cycle update; the red half donates and the blue half receives. -/
def CycleMove (E : U → V → Prop) (X Y : Table U V G) : Prop :=
  ∃ (c : Cycle U V) (ε : G), 0 < ε ∧
    (∀ i, E (c.row i) (c.col i) ∧ E (c.row i) (c.col (finRotate c.k i))) ∧
    (∀ i, ε ≤ X (c.row i) (c.col i)) ∧
    (∀ u v, Y u v = if (u,v) ∈ red c then X u v - ε
      else if (u,v) ∈ blue c then X u v + ε else X u v)

private theorem signed_cycle (D : Table U V G)
    (hr : ∀ u, ∑ v, D u v = 0) (hc : ∀ v, ∑ u, D u v = 0)
    (hn : ∃ u v, D u v ≠ 0) :
    ∃ c : Cycle U V, ∀ i,
      D (c.row i) (c.col i) < 0 ∧
      0 < D (c.row i) (c.col (finRotate c.k i)) := by
  classical
  let A := {u : U // ∃ v, 0 < D u v}
  let B := {v : V // ∃ u, 0 < D u v}
  have hab (a : A) : ∃ b : B, 0 < D a.1 b.1 := by
    obtain ⟨v,hv⟩ := a.2
    exact ⟨⟨v,a.1,hv⟩,hv⟩
  have hba (b : B) : ∃ a : A, D a.1 b.1 < 0 := by
    obtain ⟨u,hu⟩ := b.2
    obtain ⟨r,_,hnr⟩ := exists_neg_of_sum_zero_of_exists_nonzero
      (fun r => D r b.1) (hc b.1) ⟨u,mem_univ _,ne_of_gt hu⟩
    obtain ⟨v,_,hp⟩ := exists_pos_of_sum_zero_of_exists_nonzero
      (D r) (hr r) ⟨b.1,mem_univ _,ne_of_lt hnr⟩
    exact ⟨⟨r,v,hp⟩,hnr⟩
  let a : A → B := fun r => (hab r).choose
  let b : B → A := fun c => (hba c).choose
  have ha (r : A) : 0 < D r.1 (a r).1 := (hab r).choose_spec
  have hb (c : B) : D (b c).1 c.1 < 0 := (hba c).choose_spec
  let f : A → A := b ∘ a
  obtain ⟨u,v,huv⟩ := hn
  obtain ⟨c,_,hpc⟩ := exists_pos_of_sum_zero_of_exists_nonzero
    (D u) (hr u) ⟨v,mem_univ _,huv⟩
  let x : A := ⟨u,c,hpc⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  have hp : ∃ y : A, y ∈ periodicPts f := by
    rcases lt_or_gt_of_ne hmn with h | h
    · refine ⟨f^[m] x, mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_⟩
      change f^[n-m] (f^[m] x) = f^[m] x
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, he]
    · refine ⟨f^[n] x, mk_mem_periodicPts (Nat.sub_pos_of_lt h) ?_⟩
      change f^[m-n] (f^[n] x) = f^[n] x
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, he]
  obtain ⟨y,hy⟩ := hp
  let k := minimalPeriod f y
  have hk : 0 < k := minimalPeriod_pos_of_mem_periodicPts hy
  let p : Fin k → A := fun i => f^[i.1] y
  have pi : Injective p := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp h)
  have pn (i : Fin k) : p (finRotate k i) = f (p i) := by
    haveI : NeZero k := ⟨hk.ne'⟩
    dsimp [p]
    rw [finRotate_apply]
    rw [show (↑(i+1) : ℕ) = (i.1+1)%k by
      simp only [Fin.val_add, Fin.val_one', Nat.add_mod_mod]]
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have htwo : 2 ≤ k := by
    by_contra h
    have hk1 : k = 1 := by omega
    let i : Fin k := ⟨0,hk⟩
    have hf : p i = f (p i) := by
      have hi : finRotate k i = i := by
        apply Fin.ext
        have hlt := (finRotate k i).isLt
        have hlt' := i.isLt
        omega
      simpa only [hi] using pn i
    have hp' := ha (p i)
    have hn' := hb (a (p i))
    change D (f (p i)).1 (a (p i)).1 < 0 at hn'
    rw [← hf] at hn'
    exact (not_lt_of_ge hp'.le) hn'
  refine ⟨{
    k := k
    minimum := htwo
    row := fun i => (p (finRotate k i)).1
    col := fun i => (a (p i)).1
    row_injective := ?_
    col_injective := ?_ }, ?_⟩
  · intro i j h
    exact (finRotate k).injective (pi (Subtype.ext h))
  · intro i j h
    have hab' : a (p i) = a (p j) := Subtype.ext h
    have hf : f (p i) = f (p j) := congrArg b hab'
    rw [← pn i, ← pn j] at hf
    exact (finRotate k).injective (pi hf)
  · intro i
    constructor
    · simpa only [pn, f, comp_apply] using hb (a (p i))
    · exact ha (p (finRotate k i))

open Classical in
private def matchingWeight {k : ℕ} (r : Fin k → U) (c : Fin k → V)
    (ε : G) (u : U) (v : V) : G :=
  ∑ i, if u = r i ∧ v = c i then ε else 0

omit [Fintype U] [Fintype V] [LinearOrder G] [IsOrderedAddMonoid G] in
open Classical in
private theorem matchingWeight_eq {k : ℕ} (r : Fin k → U) (c : Fin k → V)
    (hi : Injective r) (ε : G) (u : U) (v : V) :
    matchingWeight r c ε u v =
      if (u,v) ∈ univ.image (fun i => (r i,c i)) then ε else 0 := by
  classical
  by_cases h : (u,v) ∈ univ.image (fun i => (r i,c i))
  · obtain ⟨i,_,he⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    rw [ite_eq_left h, matchingWeight, sum_eq_single_of_mem i (mem_univ _)]
    · simp [hu,hv]
    · intro j _ hji
      have hn : ¬ (u = r j ∧ v = c j) := by
        intro hj
        exact hji (hi (hj.1.symm.trans hu.symm))
      simp [hn]
  · rw [ite_eq_right h, matchingWeight]
    apply sum_eq_zero
    intro i _
    have hn : ¬ (u = r i ∧ v = c i) := by
      intro hi
      exact h (mem_image.mpr ⟨i,mem_univ _,Prod.ext hi.1.symm hi.2.symm⟩)
    simp [hn]

omit [Fintype U] [LinearOrder G] [IsOrderedAddMonoid G] in
open Classical in
private theorem matchingWeight_row {k : ℕ} (r : Fin k → U) (c : Fin k → V)
    (ε : G) (u : U) :
    ∑ v, matchingWeight r c ε u v = ∑ i, if u = r i then ε else 0 := by
  classical
  simp only [matchingWeight]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : u = r i <;> simp [h]

omit [Fintype V] [LinearOrder G] [IsOrderedAddMonoid G] in
open Classical in
private theorem matchingWeight_col {k : ℕ} (r : Fin k → U) (c : Fin k → V)
    (ε : G) (v : V) :
    ∑ u, matchingWeight r c ε u v = ∑ i, if v = c i then ε else 0 := by
  classical
  simp only [matchingWeight]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : v = c i <;> simp [h]

/-- A common attained bottleneck gives one feasible, target-conformal cycle step
and strictly reduces the number of disagreements. -/
theorem correcting_step (E : U → V → Prop) (N X : Table U V G)
    (hN : Feasible E N N) (hX : Feasible E N X) (hne : X ≠ N) :
    ∃ Y : Table U V G, Feasible E N Y ∧ CycleMove E X Y ∧ Toward N X Y ∧
      (disagreements Y N).card < (disagreements X N).card := by
  classical
  let D : Table U V G := fun u v => N u v - X u v
  have hr (u : U) : ∑ v, D u v = 0 := by
    simp only [D, sum_sub_distrib, hX.2.2.1 u, sub_self]
  have hc (v : V) : ∑ u, D u v = 0 := by
    simp only [D, sum_sub_distrib, hX.2.2.2 v, sub_self]
  have hd : ∃ u v, D u v ≠ 0 := by
    by_contra! h
    apply hne
    funext u v
    exact (sub_eq_zero.mp (h u v)).symm
  obtain ⟨c,hs⟩ := signed_cycle D hr hc hd
  have hneg (i : Fin c.k) : N (c.row i) (c.col i) < X (c.row i) (c.col i) :=
    sub_neg.mp (hs i).1
  have hpos (i : Fin c.k) :
      X (c.row i) (c.col (finRotate c.k i)) < N (c.row i) (c.col (finRotate c.k i)) :=
    sub_pos.mp (hs i).2
  let r : Fin c.k → G := fun i => X (c.row i) (c.col i) - N (c.row i) (c.col i)
  let b : Fin c.k → G := fun i =>
    N (c.row i) (c.col (finRotate c.k i)) - X (c.row i) (c.col (finRotate c.k i))
  let S : Finset G := univ.image r ∪ univ.image b
  have hk : 0 < c.k := lt_of_lt_of_le (by omega : 0 < 2) c.minimum
  let i₀ : Fin c.k := ⟨0,hk⟩
  have hS : S.Nonempty := ⟨r i₀,mem_union_left _ (mem_image.mpr ⟨i₀,mem_univ _,rfl⟩)⟩
  let ε := S.min' hS
  have hepos : 0 < ε := by
    change 0 < S.min' hS
    have hm := min'_mem S hS
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨i,_,hi⟩ := mem_image.mp hm
      rw [← hi]
      exact sub_pos.mpr (hneg i)
    · obtain ⟨i,_,hi⟩ := mem_image.mp hm
      rw [← hi]
      exact sub_pos.mpr (hpos i)
  have her (i : Fin c.k) : ε ≤ r i :=
    min'_le S _ (mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  have heb (i : Fin c.k) : ε ≤ b i :=
    min'_le S _ (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
  have hred (u : U) (v : V) (h : (u,v) ∈ red c) :
      N u v < X u v ∧ ε ≤ X u v - N u v := by
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := Prod.mk.inj hi
    simpa only [r,hu,hv] using And.intro (hneg i) (her i)
  have hblue (u : U) (v : V) (h : (u,v) ∈ blue c) :
      X u v < N u v ∧ ε ≤ N u v - X u v := by
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := Prod.mk.inj hi
    simpa only [b,hu,hv] using And.intro (hpos i) (heb i)
  have hdis (u : U) (v : V) (hr : (u,v) ∈ red c) : (u,v) ∉ blue c := by
    intro hb
    exact (not_lt_of_ge (hred u v hr).1.le) (hblue u v hb).1
  let R := matchingWeight c.row c.col ε
  let B := matchingWeight c.row (fun i => c.col (finRotate c.k i)) ε
  let Y : Table U V G := fun u v => X u v - R u v + B u v
  have hform (u : U) (v : V) : Y u v =
      if (u,v) ∈ red c then X u v - ε
      else if (u,v) ∈ blue c then X u v + ε else X u v := by
    dsimp [Y,R,B]
    rw [matchingWeight_eq _ _ c.row_injective, matchingWeight_eq _ _ c.row_injective]
    change X u v - (if (u,v) ∈ red c then ε else 0) +
      (if (u,v) ∈ blue c then ε else 0) = _
    by_cases hr : (u,v) ∈ red c
    · simp [hr,hdis u v hr]
    · by_cases hb : (u,v) ∈ blue c <;> simp [hr,hb]
  have hint (u : U) (v : V) :
      ((u,v) ∈ red c → N u v ≤ Y u v ∧ Y u v < X u v) ∧
      ((u,v) ∈ blue c → X u v < Y u v ∧ Y u v ≤ N u v) := by
    constructor
    · intro hr
      rw [hform,ite_eq_left hr]
      exact ⟨(le_sub_iff_add_le).mpr ((le_sub_iff_add_le').mp (hred u v hr).2),
        sub_lt_self _ hepos⟩
    · intro hb
      rw [hform,ite_eq_right (fun hr => hdis u v hr hb),ite_eq_left hb]
      exact ⟨lt_add_of_pos_right _ hepos,(le_sub_iff_add_le').mp (hblue u v hb).2⟩
  have ht : Toward N X Y := by
    intro u v
    by_cases hr : (u,v) ∈ red c
    · have hy := (hint u v).1 hr
      exact ⟨fun h => False.elim ((not_lt_of_ge h) (hred u v hr).1),fun _ => ⟨hy.1,hy.2.le⟩⟩
    · by_cases hb : (u,v) ∈ blue c
      · have hy := (hint u v).2 hb
        exact ⟨fun _ => ⟨hy.1.le,hy.2⟩,
          fun h => False.elim ((not_lt_of_ge h) (hblue u v hb).1)⟩
      · rw [hform,ite_eq_right hr,ite_eq_right hb]
        exact ⟨fun h => ⟨le_rfl,h⟩,fun h => ⟨h,le_rfl⟩⟩
  have hfix (u : U) (v : V) (h : X u v = N u v) : Y u v = N u v :=
    le_antisymm ((ht u v).1 h.le).2 ((ht u v).2 h.ge).1
  have hY : Feasible E N Y := by
    refine ⟨?_,?_,?_,?_⟩
    · intro u v
      rcases le_total (X u v) (N u v) with h | h
      · exact (hX.1 u v).trans ((ht u v).1 h).1
      · exact (hN.1 u v).trans ((ht u v).2 h).1
    · intro u v he
      rw [hfix u v (by rw [hX.2.1 u v he,hN.2.1 u v he]),hN.2.1 u v he]
    · intro u
      simp only [Y,sum_add_distrib,sum_sub_distrib]
      rw [matchingWeight_row,matchingWeight_row,sub_add_cancel,hX.2.2.1 u]
    · intro v
      simp only [Y,sum_add_distrib,sum_sub_distrib]
      dsimp [R,B]
      rw [matchingWeight_col,matchingWeight_col]
      rw [Equiv.sum_comp (finRotate c.k) (fun i => if v = c.col i then ε else 0)]
      rw [sub_add_cancel,hX.2.2.2 v]
  have he (u : U) (v : V) (h : X u v ≠ N u v) : E u v := by
    by_contra he
    exact h (by rw [hX.2.1 u v he,hN.2.1 u v he])
  have hmove : CycleMove E X Y := by
    refine ⟨c,ε,hepos,?_,?_,hform⟩
    · intro i
      exact ⟨he _ _ (ne_of_gt (hneg i)),he _ _ (ne_of_lt (hpos i))⟩
    · intro i
      exact (her i).trans (sub_le_self _ (hN.1 _ _))
  have hit : ∃ u v, X u v ≠ N u v ∧ Y u v = N u v := by
    have hm := min'_mem S hS
    rcases mem_union.mp hm with hm | hm
    · obtain ⟨i,_,hi⟩ := mem_image.mp hm
      change r i = ε at hi
      refine ⟨c.row i,c.col i,ne_of_gt (hneg i),?_⟩
      have hr : (c.row i,c.col i) ∈ red c := mem_image.mpr ⟨i,mem_univ _,rfl⟩
      rw [hform,ite_eq_left hr,← hi]
      dsimp [r]
      exact sub_sub_cancel _ _
    · obtain ⟨i,_,hi⟩ := mem_image.mp hm
      change b i = ε at hi
      refine ⟨c.row i,c.col (finRotate c.k i),ne_of_lt (hpos i),?_⟩
      have hb : (c.row i,c.col (finRotate c.k i)) ∈ blue c :=
        mem_image.mpr ⟨i,mem_univ _,rfl⟩
      rw [hform,ite_eq_right (fun hr => hdis _ _ hr hb),ite_eq_left hb,← hi]
      dsimp [b]
      exact add_sub_cancel _ _
  refine ⟨Y,hY,hmove,ht,card_lt_card ?_⟩
  apply (ssubset_iff_of_subset ?_).mpr
  · obtain ⟨u,v,hx,hy⟩ := hit
    exact ⟨(u,v),by simp [disagreements,hx],by simp [disagreements,hy]⟩
  · intro z hz
    simp only [disagreements,mem_filter,mem_univ,true_and] at hz ⊢
    exact fun h => hz (hfix _ _ h)

omit [Fintype U] [Fintype V] [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem toward_refl (N X : Table U V G) : Toward N X X := by
  intro u v
  exact ⟨fun h => ⟨le_rfl,h⟩,fun h => ⟨h,le_rfl⟩⟩

omit [Fintype U] [Fintype V] [AddCommGroup G] [IsOrderedAddMonoid G] in
private theorem toward_trans {N X Y Z : Table U V G}
    (hXY : Toward N X Y) (hYZ : Toward N Y Z) : Toward N X Z := by
  intro u v
  constructor
  · intro h
    have ha := (hXY u v).1 h
    have hb := (hYZ u v).1 ha.2
    exact ⟨ha.1.trans hb.1,hb.2⟩
  · intro h
    have ha := (hXY u v).2 h
    have hb := (hYZ u v).2 ha.1
    exact ⟨hb.1,hb.2.trans ha.2⟩

/-- One finite chain preserves the same support and every labeled margin.
Every step has its own positive uniform simple-cycle amount, moves toward the
target without crossing, and the complete chain is coordinatewise monotone.
The length is bounded by the original number of unequal cells. -/
theorem bounded_conformal_chain (E : U → V → Prop) (M N : Table U V G)
    (hM : Feasible E N M) (hN : Feasible E N N) :
    ∃ (n : ℕ) (X : Fin (n+1) → Table U V G),
      n ≤ (disagreements M N).card ∧ X 0 = M ∧ X (Fin.last n) = N ∧
      (∀ i, Feasible E N (X i)) ∧
      (∀ i : Fin n, CycleMove E (X i.castSucc) (X i.succ) ∧
        Toward N (X i.castSucc) (X i.succ)) ∧
      (∀ u v, (M u v ≤ N u v → Monotone (fun i => X i u v)) ∧
        (N u v ≤ M u v → Antitone (fun i => X i u v))) ∧
      (M = N → n = 0) := by
  classical
  let State := {X : Table U V G // Feasible E N X}
  let R : SetRel State State := {z | CycleMove E z.1.1 z.2.1 ∧ Toward N z.1.1 z.2.1}
  have aux : ∀ d : ℕ, ∀ a : State, (disagreements a.1 N).card = d →
      ∃ p : RelSeries R, p.head = a ∧ p.last = (⟨N,hN⟩ : State) ∧ p.length ≤ d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a ha
      by_cases he : a.1 = N
      · refine ⟨RelSeries.singleton R a,rfl,?_,by simp⟩
        exact Subtype.ext he
      · obtain ⟨Y,hY,hm,ht,hd⟩ := correcting_step E N a.1 hN a.2 he
        let b : State := ⟨Y,hY⟩
        obtain ⟨p,hph,hpl,hpb⟩ := ih (disagreements Y N).card (by omega) b rfl
        have hs : (a,p.head) ∈ R := by
          rw [hph]
          exact ⟨hm,ht⟩
        refine ⟨p.cons a hs,rfl,?_,?_⟩
        · simpa only [RelSeries.last_cons] using hpl
        · simp only [RelSeries.length_cons]
          omega
  obtain ⟨p,hph,hpl,hpb⟩ := aux (disagreements M N).card ⟨M,hM⟩ rfl
  let T : SetRel State State := {z | Toward N z.1.1 z.2.1}
  letI : T.IsTrans := ⟨fun _ _ _ h₁ h₂ => toward_trans h₁ h₂⟩
  let q : RelSeries T := p.ofLE (by intro z hz; exact hz.2)
  have hpij {i j : Fin (p.length+1)} (hij : i ≤ j) :
      Toward N (p i).1 (p j).1 := by
    rcases q.rel_or_eq_of_le hij with h | h
    · exact h
    · have he : (p i).1 = (p j).1 := congrArg Subtype.val h
      rw [he]
      exact toward_refl N _
  have hstart (i : Fin (p.length+1)) : Toward N M (p i).1 := by
    have h := hpij (i := 0) (j := i) (Fin.zero_le i)
    change Toward N p.head.1 (p i).1 at h
    simpa only [hph] using h
  refine ⟨p.length,fun i => (p i).1,hpb,?_,?_,?_,?_,?_,?_⟩
  · exact congrArg Subtype.val hph
  · exact congrArg Subtype.val hpl
  · intro i
    exact (p i).2
  · exact p.step
  · intro u v
    constructor
    · intro h i j hij
      exact ((hpij hij u v).1 ((hstart i u v).1 h).2).1
    · intro h i j hij
      exact ((hpij hij u v).2 ((hstart i u v).2 h).1).2
  · intro h
    have hd : (disagreements M N).card = 0 := by simp [disagreements,h]
    omega

#print axioms correcting_step
#print axioms bounded_conformal_chain

end
end D5.S3.Combinatorics.Transportation.SupportedWeightedCycles
