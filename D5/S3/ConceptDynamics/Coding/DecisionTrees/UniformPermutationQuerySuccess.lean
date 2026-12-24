/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/UniformPermutationQuerySuccess
   mirror-E: none(waiver:parameterized-exact-finite-counting)
   anchors: []
   utility: none
   digest: Sharp uniform success counts for two adaptive permutation-entry queries. -/

import D5.S3.ConceptDynamics.Coding.DecisionTrees.RestrictedPermutationQueryOrder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! Exact uniform success counts for two deterministic entry queries of independent permutations. -/

open scoped BigOperators Classical

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.UniformPermutationQuerySuccess

open D5.S3.ConceptDynamics.Coding.DecisionTrees.PermutationQueryOrder
open D5.S3.ConceptDynamics.Coding.DecisionTrees.RestrictedPermutationQueryOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

private def n : Nat := Fintype.card I
private def m : Nat := (n (I := I) - 1).factorial
private def l : Nat := (n (I := I) - 2).factorial
private def psize : Nat := (n (I := I)).factorial

omit [DecidableEq I] in
private theorem spare (hn : 3 ≤ n (I := I)) (a : I) : ∃ b, b ≠ a := by
  have h : 3 ≤ ENat.card I := by
    rw [ENat.card_eq_coe_fintype_card]
    exact ENat.natCast_le_natCast.mpr hn
  exact (ENat.exists_ne_ne_of_three_le h a a).imp fun _ he => he.1

private noncomputable def count {α : Type*} [Fintype α] (P : α → Prop) : Nat := by
  classical
  exact (Finset.univ.filter P).card

private theorem count_congr {α : Type*} [Fintype α] {P Q : α → Prop}
    (h : ∀ a, P a ↔ Q a) : count P = count Q := by
  classical
  unfold count
  congr 1
  ext a
  simpa using h a

private theorem count_indicator {α : Type*} [Fintype α] (P : α → Prop) :
    count P = ∑ a, (if P a then 1 else 0 : Nat) := by
  classical
  exact Finset.card_filter P Finset.univ

private theorem count_false {α : Type*} [Fintype α] : count (fun _ : α => False) = 0 := by
  classical
  simp [count]

private theorem count_true {α : Type*} [Fintype α] : count (fun _ : α => True) = Fintype.card α := by
  classical
  simp [count]

private theorem count_and_cond {α : Type*} [Fintype α] (P : Prop) [Decidable P] (Q : α → Prop) :
    count (fun a => P ∧ Q a) = if P then count Q else 0 := by
  classical
  by_cases h : P
  · rw [ite_eq_left h]
    exact count_congr (fun _ => by simp [h])
  · rw [ite_eq_right h, ← count_false (α := α)]
    exact count_congr (fun _ => by simp [h])

private theorem count_left {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop) :
    count P = ∑ a, count (fun b => P (a,b)) := by
  classical
  simp only [count_indicator, Fintype.sum_prod_type]

private theorem count_right {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop) :
    count P = ∑ b, count (fun a => P (a,b)) := by
  rw [count_left]
  simp only [count_indicator]
  exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)

private theorem sum_if_const {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : Nat) :
    (∑ a, if P a then c else 0) = count P * c := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  unfold count
  apply congrArg Finset.card
  ext a
  simp

private theorem count_partition {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (f : α → β) :
    count P = ∑ b, count (fun a => P a ∧ f a = b) := by
  classical
  have hh := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter P)
    (t := Finset.univ) (by simp : Set.MapsTo f ↑(Finset.univ.filter P) ↑(Finset.univ : Finset β))
  unfold count
  rw [hh]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ext a
  simp

private theorem fiber_one (hn : 3 ≤ n (I := I)) (i a : I) :
    count (fun q : Equiv.Perm I => q i = a) = m (I := I) := by
  obtain ⟨j,hj⟩ := spare hn i
  unfold count
  have h : (Finset.univ.filter (fun q : Equiv.Perm I => q i = a)).card =
      (Fintype.card I - 1).factorial := one_entry_fiber_card i j a hj.symm
  change _ = (Fintype.card I - 1).factorial
  rw [← h]
  congr 1
  ext q
  simp

private theorem fiber_two (i j a b : I) (hij : i ≠ j) :
    count (fun q : Equiv.Perm I => q i = a ∧ q j = b) =
      if a = b then 0 else l (I := I) := by
  by_cases he : a = b
  · rw [ite_eq_left he,← count_false (α := Equiv.Perm I)]
    exact count_congr fun q => ⟨fun ⟨h₁,h₂⟩ => hij (q.injective (h₁.trans (he.trans h₂.symm))),
      False.elim⟩
  · rw [ite_eq_right he]
    unfold count
    have h : (Finset.univ.filter (fun q : Equiv.Perm I => q i = a ∧ q j = b)).card =
        (Fintype.card I - 2).factorial := two_entry_fiber_card i j a b hij he
    change _ = (Fintype.card I - 2).factorial
    rw [← h]
    congr 1
    ext q
    simp

private theorem psize_eq : Fintype.card (Equiv.Perm I) = psize (I := I) := by
  simp [psize,n,Fintype.card_perm]

omit [DecidableEq I] in
private theorem fac_rel (hn : 3 ≤ n (I := I)) :
    psize (I := I) = n (I := I) * m (I := I) ∧
      m (I := I) = (n (I := I)-1) * l (I := I) := by
  have h₁ : n (I := I) = (n (I := I)-1)+1 := by omega
  have h₂ : n (I := I)-1 = (n (I := I)-2)+1 := by omega
  constructor
  · unfold psize m
    conv_lhs => rw [h₁, Nat.factorial_succ]
    rw [← h₁]
  · unfold m l
    conv_lhs => rw [h₂, Nat.factorial_succ]
    rw [← h₂]

private theorem target_value_count (hn : 3 ≤ n (I := I)) (x : I) (B : Equiv.Perm I) (v : I) :
    count (fun A : Equiv.Perm I => v = B (A x)) = m (I := I) := by
  rw [← fiber_one hn x (B.symm v)]
  exact count_congr fun A => ⟨fun h => by rw [h,B.symm_apply_apply],
    fun h => by rw [h,B.apply_symm_apply]⟩

private noncomputable def branch (x : I) (k second : Key I) (t : I) (d : I → I) : Nat :=
  count (fun q : Input I => answer q k = t ∧ d (answer q second) = target x q)

private theorem both_first_table (hn : 3 ≤ n (I := I)) (x i j t : I) (d : I → I) :
    branch x (false,i) (false,j) t d = m (I := I) * m (I := I) := by
  classical
  change count (fun q : Input I => q.1 i = t ∧ d (q.1 j) = q.2 (q.1 x)) = _
  rw [count_left]
  simp_rw [count_and_cond]
  have hcount (A : Equiv.Perm I) :
      count (fun B : Equiv.Perm I => d (A j) = B (A x)) = m (I := I) := by
    rw [← fiber_one hn (A x) (d (A j))]
    exact count_congr fun B => eq_comm
  simp_rw [hcount]
  rw [sum_if_const (fun A : Equiv.Perm I => A i = t), fiber_one hn]

private theorem both_second_table (hn : 3 ≤ n (I := I)) (x i j t : I) (d : I → I) :
    branch x (true,i) (true,j) t d = m (I := I) * m (I := I) := by
  classical
  change count (fun q : Input I => q.2 i = t ∧ d (q.2 j) = q.2 (q.1 x)) = _
  rw [count_right]
  simp_rw [count_and_cond,target_value_count hn]
  rw [sum_if_const (fun B : Equiv.Perm I => B i = t),fiber_one hn]

private theorem first_target_correct_key_bound (hn : 3 ≤ n (I := I)) (x t : I) (d : I → I) :
    branch x (false,x) (true,t) t d ≤ m (I := I) * psize (I := I) := by
  classical
  change count (fun q : Input I => q.1 x = t ∧ d (q.2 t) = q.2 (q.1 x)) ≤ _
  rw [count_left]
  simp_rw [count_and_cond]
  calc
    _ ≤ ∑ A : Equiv.Perm I, if A x=t then psize (I := I) else 0 := by
      apply Finset.sum_le_sum
      intro A _
      split_ifs
      · rw [← psize_eq]
        exact Finset.card_le_univ (α := Equiv.Perm I) _
      · exact Nat.zero_le _
    _ = _ := by rw [sum_if_const (fun A : Equiv.Perm I => A x = t), fiber_one hn]

private theorem first_target_correct_key_attainment (hn : 3 ≤ n (I := I)) (x t : I) :
    branch x (false,x) (true,t) t id = m (I := I) * psize (I := I) := by
  classical
  change count (fun q : Input I => q.1 x = t ∧ q.2 t = q.2 (q.1 x)) = _
  have eq : count (fun q : Input I => q.1 x = t ∧ q.2 t = q.2 (q.1 x)) =
      count (fun q : Input I => q.1 x=t) :=
    count_congr fun q => ⟨And.left,fun h => ⟨h,congrArg q.2 h.symm⟩⟩
  rw [eq,count_left]
  have aux (A : Equiv.Perm I) :
      count (fun _ : Equiv.Perm I => A x=t) =
        if A x=t then psize (I := I) else 0 := by
    by_cases h : A x=t
    · rw [ite_eq_left h,← psize_eq,← count_true (α := Equiv.Perm I)]
      exact count_congr fun _ => ⟨fun _ => trivial,fun _ => h⟩
    · rw [ite_eq_right h,← count_false (α := Equiv.Perm I)]
      exact count_congr fun _ => ⟨h,False.elim⟩
  simp_rw [aux]
  rw [sum_if_const (fun A : Equiv.Perm I => A x = t),fiber_one hn]


private theorem first_target_other_key (hn : 3 ≤ n (I := I)) (x t j : I) (hjt : j ≠ t) (d : I → I) :
    branch x (false,x) (true,j) t d ≤ psize (I := I) * l (I := I) ∧
      ((∀ u, d u ≠ u) → branch x (false,x) (true,j) t d = psize (I := I) * l (I := I)) := by
  classical
  let C := count (fun B : Equiv.Perm I => d (B j) = B t)
  have hbranch : branch x (false,x) (true,j) t d = m (I := I) * C := by
    change count (fun q : Input I => q.1 x = t ∧ d (q.2 j) = q.2 (q.1 x)) = _
    have heq : count (fun q : Input I => q.1 x = t ∧ d (q.2 j) = q.2 (q.1 x)) =
        count (fun q : Input I => q.1 x = t ∧ d (q.2 j) = q.2 t) := by
      apply count_congr
      intro q
      constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨h₁,by simpa [h₁] using h₂⟩
    rw [heq,count_left]
    simp_rw [count_and_cond]
    change (∑ A : Equiv.Perm I, if A x=t then C else 0) = _
    rw [sum_if_const (fun A : Equiv.Perm I => A x=t),fiber_one hn]
  have hC : C = ∑ u : I, if u = d u then 0 else l (I := I) := by
    unfold C
    rw [count_partition _ (fun B : Equiv.Perm I => B j)]
    apply Finset.sum_congr rfl
    intro u _
    rw [← fiber_two j t u (d u) hjt]
    exact count_congr fun B => by
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨h₂,by rwa [h₂,eq_comm] at h₁⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨by rw [h₁,h₂],h₁⟩
  have hbound : C ≤ n (I := I) * l (I := I) := by
    rw [hC]
    calc
      _ ≤ ∑ _ : I, l (I := I) := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      _ = _ := by simp [n]
  rw [hbranch]
  constructor
  · calc
      _ ≤ m (I := I) * (n (I := I) * l (I := I)) := Nat.mul_le_mul_left _ hbound
      _ = _ := by rw [(fac_rel hn).1]; ac_rfl
  · intro hd
    have heq : C = n (I := I) * l (I := I) := by
      rw [hC]
      simp [fun u => (hd u).symm,n]
    rw [heq,(fac_rel hn).1]
    ac_rfl

private theorem first_other_then_second (x i j t : I) (hix : i ≠ x) (d : I → I) :
    branch x (false,i) (true,j) t d ≤ psize (I := I) * l (I := I) ∧
      ((∀ B : Equiv.Perm I, d (B j) ≠ B t) →
        branch x (false,i) (true,j) t d = psize (I := I) * l (I := I)) := by
  classical
  change count (fun q : Input I => q.1 i = t ∧ d (q.2 j) = q.2 (q.1 x)) ≤ _ ∧ _
  have hbranch : branch x (false,i) (true,j) t d =
      ∑ B : Equiv.Perm I, if t = B.symm (d (B j)) then 0 else l (I := I) := by
    change count (fun q : Input I => q.1 i = t ∧ d (q.2 j) = q.2 (q.1 x)) = _
    rw [count_right]
    apply Finset.sum_congr rfl
    intro B _
    rw [← fiber_two i x t (B.symm (d (B j))) hix]
    exact count_congr fun A =>
      and_congr_right fun _ => ⟨fun h => by rw [h,B.symm_apply_apply],
        fun h => by rw [h,B.apply_symm_apply]⟩
  change branch x (false,i) (true,j) t d ≤ _ ∧ _
  rw [hbranch]
  constructor
  · calc
      _ ≤ ∑ _ : Equiv.Perm I, l (I := I) := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      _ = _ := by simp [psize_eq]
  · intro h
    have hd (B : Equiv.Perm I) : t ≠ B.symm (d (B j)) := fun he =>
      h B (by rw [he,B.apply_symm_apply])
    simp [hd,psize_eq]

private theorem second_then_other_first (hn : 3 ≤ n (I := I)) (x i j t : I) (hjx : j ≠ x) (d : I → I) :
    branch x (true,i) (false,j) t d ≤ psize (I := I) * l (I := I) ∧
      ((∀ B : Equiv.Perm I, B i=t → ∀ u, d u ≠ B u) →
        branch x (true,i) (false,j) t d = psize (I := I) * l (I := I)) := by
  classical
  let C (B : Equiv.Perm I) := count (fun A : Equiv.Perm I => d (A j) = B (A x))
  have hC (B : Equiv.Perm I) : C B = ∑ u : I, if u = B.symm (d u) then 0 else l (I := I) := by
    unfold C
    rw [count_partition _ (fun A : Equiv.Perm I => A j)]
    apply Finset.sum_congr rfl
    intro u _
    rw [← fiber_two j x u (B.symm (d u)) hjx]
    exact count_congr fun A => by
      constructor
      · rintro ⟨h₁,h₂⟩
        refine ⟨h₂, ?_⟩
        rw [← h₂,h₁,B.symm_apply_apply]
      · rintro ⟨h₁,h₂⟩
        exact ⟨by rw [h₁,h₂,B.apply_symm_apply],h₁⟩
  have hmax (B : Equiv.Perm I) : C B ≤ n (I := I) * l (I := I) := by
    rw [hC]
    calc
      _ ≤ ∑ _ : I, l (I := I) := Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
      _ = _ := by simp [n]
  have hbranch : branch x (true,i) (false,j) t d =
      ∑ B : Equiv.Perm I, if B i=t then C B else 0 := by
    change count (fun q : Input I => q.2 i = t ∧ d (q.1 j) = q.2 (q.1 x)) = _
    rw [count_right]
    simp_rw [count_and_cond]
    rfl
  rw [hbranch]
  constructor
  · calc
      _ ≤ ∑ B : Equiv.Perm I, if B i=t then n (I := I) * l (I := I) else 0 := by
        apply Finset.sum_le_sum
        intro B _
        split_ifs
        · exact hmax B
        · rfl
      _ = _ := by rw [sum_if_const (fun B : Equiv.Perm I => B i=t),fiber_one hn,(fac_rel hn).1]; ac_rfl
  · intro hd
    have eq (B : Equiv.Perm I) (h : B i=t) : C B = n (I := I) * l (I := I) := by
      have hne (u : I) : u ≠ B.symm (d u) := by
        intro he
        exact hd B h u ((B.apply_symm_apply (d u)).symm.trans (congrArg B he).symm)
      rw [hC]
      simp [hne,n]
    calc
      _ = ∑ B : Equiv.Perm I, if B i=t then n (I := I) * l (I := I) else 0 := by
        apply Finset.sum_congr rfl
        intro B _
        split_ifs with h
        · exact eq B h
        · rfl
      _ = _ := by rw [sum_if_const (fun B : Equiv.Perm I => B i=t),fiber_one hn,(fac_rel hn).1]; ac_rfl

private theorem count_product {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) :
    count (fun q : α × β => P q.1 ∧ Q q.2) = count P * count Q := by
  classical
  rw [count_left]
  simp_rw [count_and_cond]
  have he : (∑ a, if P a then count Q else 0) = count P * count Q :=
    sum_if_const P (count Q)
  exact he

private theorem second_then_target_first (hn : 3 ≤ n (I := I)) (x i t : I) (d : I → I) :
    branch x (true,i) (false,x) t d ≤ 2 * m (I := I) * m (I := I) ∧
      (d i=t → (∀ u, u ≠ i → d u ≠ t) →
        branch x (true,i) (false,x) t d = 2 * m (I := I) * m (I := I)) := by
  classical
  let C (u : I) := count (fun B : Equiv.Perm I => B i = t ∧ B u = d u)
  have hC (u : I) :
      C u = if u=i then (if d i=t then m (I := I) else 0) else
        (if t=d u then 0 else l (I := I)) := by
    unfold C
    by_cases h : u=i
    · subst u
      rw [ite_eq_left rfl]
      by_cases hd : d i=t
      · rw [hd,ite_eq_left rfl,← fiber_one hn i t]
        exact count_congr fun _ => and_self_iff
      · rw [ite_eq_right hd,← count_false (α := Equiv.Perm I)]
        exact count_congr fun B => ⟨fun ⟨h₁,h₂⟩ => hd (h₂.symm.trans h₁),False.elim⟩
    · rw [ite_eq_right h, fiber_two i u t (d u) (Ne.symm h)]
  have hbranch : branch x (true,i) (false,x) t d =
      ∑ u : I, m (I := I) * C u := by
    change count (fun q : Input I => q.2 i = t ∧ d (q.1 x) = q.2 (q.1 x)) = _
    rw [count_partition _ (fun q : Input I => q.1 x)]
    apply Finset.sum_congr rfl
    intro u _
    rw [← fiber_one hn x u,← count_product (fun A : Equiv.Perm I => A x=u)
      (fun B : Equiv.Perm I => B i=t ∧ B u=d u)]
    exact count_congr fun q => by
      constructor
      · rintro ⟨⟨h₁,h₂⟩,h₃⟩
        exact ⟨h₃,h₁,by rwa [h₃,eq_comm] at h₂⟩
      · rintro ⟨h₁,h₂,h₃⟩
        exact ⟨⟨h₂,by rw [h₁,h₃]⟩,h₁⟩
  have hs : (∑ u : I, if u=i then m (I := I) * m (I := I)
      else m (I := I) * l (I := I)) = 2 * m (I := I) * m (I := I) := by
    rw [Finset.sum_ite]
    have he : (Finset.univ.filter fun u : I => ¬ u=i).card = n (I := I)-1 := by
      have hp : (Finset.univ.filter fun u : I => ¬ u=i) = Finset.univ.erase i := by
        ext u
        simp
      rw [hp,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
      rfl
    have hsingle : (Finset.univ.filter fun u : I => u=i) = {i} := by
      ext u
      simp
    rw [hsingle,Finset.sum_singleton]
    simp only [Finset.sum_const,nsmul_eq_mul,he]
    change m (I := I) * m (I := I) + (n (I := I)-1) * (m (I := I) * l (I := I)) = _
    have hrel := (fac_rel hn).2
    calc
      _ = m (I := I) * m (I := I) + m (I := I) * ((n (I := I)-1) * l (I := I)) := by ring
      _ = _ := by rw [← hrel]; ring
  rw [hbranch]
  constructor
  · rw [← hs]
    apply Finset.sum_le_sum
    intro u _
    rw [hC]
    split_ifs
    · rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · rfl
  · intro hd hother
    rw [← hs]
    apply Finset.sum_congr rfl
    intro u _
    rw [hC]
    by_cases he : u=i
    · simp [he,hd]
    · simp [he,(hother u he).symm]


/-- For a carrier of size n, put m = (n-1)!, l = (n-2)!, p = n!.
The branch maximum is m² for two queries to one table, mp for the composition
order, pl for the other mixed orders except B followed by A(x), which gives 2m². -/
def branchMaximum (x : I) (k second : Key I) (t : I) : ℕ :=
  if k.1 then
    if second.1 then m (I := I) * m (I := I)
    else if second.2 = x then 2 * m (I := I) * m (I := I)
    else psize (I := I) * l (I := I)
  else
    if second.1 then
      if k.2 = x ∧ second.2 = t then m (I := I) * psize (I := I)
      else psize (I := I) * l (I := I)
    else m (I := I) * m (I := I)

private theorem branch_optimal (hn : 3 ≤ n (I := I)) (x : I) (k second : Key I) (t : I) :
    (∀ d, branch x k second t d ≤ branchMaximum x k second t) ∧
      ∃ d, branch x k second t d = branchMaximum x k second t := by
  classical
  let other (u : I) := Classical.choose (spare hn u)
  have hother (u : I) : other u ≠ u := Classical.choose_spec (spare hn u)
  rcases k with ⟨side,i⟩
  rcases second with ⟨side',j⟩
  cases side <;> cases side'
  · simp only [branchMaximum,↓reduceIte,Bool.false_eq_true]
    exact ⟨fun d => (both_first_table hn x i j t d).le,⟨id,both_first_table hn x i j t id⟩⟩
  · by_cases hi : i=x
    · subst i
      by_cases hj : j=t
      · subst j
        simpa [branchMaximum] using ⟨first_target_correct_key_bound hn x t,⟨id,first_target_correct_key_attainment hn x t⟩⟩
      · simp only [branchMaximum,Bool.false_eq_true,↓reduceIte,true_and,hj]
        exact ⟨fun d => (first_target_other_key hn x t j hj d).1,⟨other,(first_target_other_key hn x t j hj other).2 hother⟩⟩
    · simp only [branchMaximum,Bool.false_eq_true,↓reduceIte,hi,false_and]
      by_cases hj : j=t
      · subst j
        exact ⟨fun d => (first_other_then_second x i t t hi d).1,⟨other,(first_other_then_second x i t t hi other).2
          (fun B => hother (B t))⟩⟩
      · exact ⟨fun d => (first_other_then_second x i j t hi d).1,⟨id,(first_other_then_second x i j t hi id).2
          (fun B he => hj (B.injective he))⟩⟩
  · by_cases hj : j=x
    · subst j
      let d : I → I := fun u => if u=i then t else other t
      have hd : d i=t := by simp [d]
      have hdu (u : I) (hu : u ≠ i) : d u ≠ t := by simp [d,hu,hother]
      simp only [branchMaximum, Bool.false_eq_true,↓reduceIte]
      exact ⟨fun d => (second_then_target_first hn x i t d).1,⟨d,(second_then_target_first hn x i t d).2 hd hdu⟩⟩
    · let d : I → I := fun u => if u=i then other t else t
      have hd (B : Equiv.Perm I) (hB : B i=t) (u : I) : d u ≠ B u := by
        by_cases hu : u=i
        · simp [d,hu,hB,hother]
        · have he : t ≠ B u := fun e => hu (B.injective ((hB.trans e).symm))
          simpa [d,hu] using he
      simp only [branchMaximum,Bool.false_eq_true,↓reduceIte,hj]
      exact ⟨fun d => (second_then_other_first hn x i j t hj d).1,⟨d,(second_then_other_first hn x i j t hj d).2 hd⟩⟩
  · simp only [branchMaximum,↓reduceIte]
    exact ⟨fun d => (both_second_table hn x i j t d).le,⟨id,both_second_table hn x i j t id⟩⟩

/-- The number of correct predictions among all ordered permutation pairs. -/
noncomputable def successCount (x : I) (k : Key I) (next : I → Key I) (d : I × I → I) : ℕ :=
  count (fun q : Input I => d (transcript k next q) = target x q)

private theorem success_sum (x : I) (k : Key I) (next : I → Key I) (d : I × I → I) :
    successCount x k next d = ∑ t, branch x k (next t) t (fun u => d (t,u)) := by
  unfold successCount
  rw [count_partition _ (fun q : Input I => answer q k)]
  apply Finset.sum_congr rfl
  intro t _
  unfold branch
  apply count_congr
  intro q
  change (d (answer q k,answer q (next (answer q k))) = _ ∧ answer q k=t) ↔
    answer q k=t ∧ d (t,answer q (next t)) = _
  constructor
  · rintro ⟨h,e⟩
    exact ⟨e,by simpa [e] using h⟩
  · rintro ⟨e,h⟩
    exact ⟨by simpa [e] using h,e⟩

/-- For every adaptive second-key policy, summing the branch maxima gives the exact
optimal success count. One decoder attains the sum simultaneously. -/
theorem exact_success_count (hn : 3 ≤ Fintype.card I) (x : I) (k : Key I) (next : I → Key I) :
    (∀ d, successCount x k next d ≤ ∑ t, branchMaximum x k (next t) t) ∧
      ∃ d, successCount x k next d = ∑ t, branchMaximum x k (next t) t := by
  classical
  constructor
  · intro d
    rw [success_sum]
    exact Finset.sum_le_sum (fun t _ => (branch_optimal hn x k (next t) t).1 _)
  · choose d hd using fun t => (branch_optimal hn x k (next t) t).2
    refine ⟨fun p => d p.1 p.2,?_⟩
    rw [success_sum]
    exact Finset.sum_congr rfl (fun t _ => hd t)

/-- The uniform success fraction, with the denominator counting all ordered pairs. -/
noncomputable def successFraction (x : I) (k : Key I) (next : I → Key I)
    (d : I × I → I) : ℚ :=
  (successCount x k next d : ℚ) / (Fintype.card (Input I) : ℚ)

private theorem cast_card_input :
    (Fintype.card (Input I) : ℚ) = (psize (I := I) : ℚ)^2 := by
  change (Fintype.card (Equiv.Perm I × Equiv.Perm I) : ℚ) = _
  rw [Fintype.card_prod, psize_eq]
  push_cast
  ring

private theorem card_input_pos : 0 < (Fintype.card (Input I) : ℚ) := by
  rw [cast_card_input]
  exact pow_pos (by exact_mod_cast Nat.factorial_pos (n (I := I))) 2

omit [DecidableEq I] in
private theorem ratios (hn : 3 ≤ n (I := I)) :
    let p : ℚ := psize (I := I)
    let a : ℚ := m (I := I)
    let b : ℚ := l (I := I)
    let N : ℚ := n (I := I)
    a * p / p^2 = 1/N ∧ p * b / p^2 = 1/(N*(N-1)) ∧ a*a/p^2 = 1/N^2 := by
  dsimp
  obtain ⟨hp, hm⟩ := fac_rel hn
  have hN : (1 : ℚ) < (n (I := I) : ℚ) := by
    exact_mod_cast (show 1 < n (I := I) by omega)
  have ha : 0 < (m (I := I) : ℚ) := by
    exact_mod_cast Nat.factorial_pos (n (I := I)-1)
  have hp' : (psize (I := I) : ℚ) = (n (I := I) : ℚ) * (m (I := I) : ℚ) := by
    exact_mod_cast hp
  have hm' : (m (I := I) : ℚ) = ((n (I := I) : ℚ)-1) * (l (I := I) : ℚ) := by
    rw [hm]
    push_cast [show 1 ≤ n (I := I) by omega]
    rfl
  have hN₀ : (n (I := I) : ℚ) ≠ 0 := by linarith
  have hN₁ : (n (I := I) : ℚ) - 1 ≠ 0 := by linarith
  rw [hp']
  refine ⟨?_,?_,?_⟩
  · field_simp [ha.ne', hN₀]
  · field_simp [ha.ne', hN₀, hN₁]
    rw [hm']
    ring
  · field_simp [ha.ne', hN₀]

/-- The joint success count is normalized by the actual cardinality of the input type. -/
private theorem fraction_optimal (x : I) (k : Key I) (next : I → Key I) (N : ℕ)
    (h : (∀ d, successCount x k next d ≤ N) ∧ ∃ d, successCount x k next d = N) :
    (∀ d, successFraction x k next d ≤ (N : ℚ)/(Fintype.card (Input I) : ℚ)) ∧
      ∃ d, successFraction x k next d = (N : ℚ)/(Fintype.card (Input I) : ℚ) := by
  refine ⟨fun d => div_le_div_of_nonneg_right (by exact_mod_cast h.1 d) card_input_pos.le,?_⟩
  obtain ⟨d,hd⟩ := h.2
  exact ⟨d, by rw [successFraction,hd]⟩

private theorem first_target_sum (x : I) (next : I → Key I) :
    let c := count (fun t => (next t).1 = true ∧ (next t).2 = t)
    let u := count (fun t => (next t).1 = true ∧ (next t).2 ≠ t)
    let v := count (fun t => (next t).1 = false)
    (∑ t, branchMaximum x (false,x) (next t) t) =
      c * (m (I := I) * psize (I := I)) + u * (psize (I := I) * l (I := I)) +
      v * (m (I := I) * m (I := I)) := by
  classical
  dsimp
  rw [← sum_if_const, ← sum_if_const, ← sum_if_const,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  cases h : (next t).1 <;> by_cases he : (next t).2 = t <;> simp [branchMaximum,h,he]

/-- If the first query is A(x), the exact best fraction for a fixed second-query policy
is (c + u / (n-1) + v / n) / n, with c correct B keys, u other B keys, and v A keys. -/
theorem first_target_fraction (hn : 3 ≤ Fintype.card I) (x : I) (next : I → Key I) :
    let N : ℚ := Fintype.card I
    let c := (Finset.univ.filter (fun t => (next t).1 = true ∧ (next t).2 = t)).card
    let u := (Finset.univ.filter (fun t => (next t).1 = true ∧ (next t).2 ≠ t)).card
    let v := (Finset.univ.filter (fun t => (next t).1 = false)).card
    let r := ((c : ℚ) + (u : ℚ)/(N-1) + (v : ℚ)/N) / N
    (∀ d, successFraction x (false,x) next d ≤ r) ∧
      ∃ d, successFraction x (false,x) next d = r := by
  classical
  dsimp
  have h := fraction_optimal x (false,x) next _ (exact_success_count hn x (false,x) next)
  rw [first_target_sum,cast_card_input] at h
  have hs := ratios hn
  dsimp at hs
  have hN : (n (I := I) : ℚ) ≠ 0 := by
    exact_mod_cast (show n (I := I) ≠ 0 by change Fintype.card I ≠ 0; omega)
  have hN₁ : (n (I := I) : ℚ)-1 ≠ 0 := by
    have : (1 : ℚ) < (n (I := I) : ℚ) := by
      exact_mod_cast (show 1 < n (I := I) by change 1 < Fintype.card I; omega)
    linarith
  push_cast at h
  simp only [add_div, mul_div_assoc, hs.1, hs.2.1, hs.2.2] at h
  have ha (a b c : ℚ) :
      a * (1 / (n (I := I) : ℚ)) + b * (1 / ((n (I := I) : ℚ) * ((n (I := I) : ℚ) - 1))) +
        c * (1 / (n (I := I) : ℚ)^2) =
      (a + b / ((n (I := I) : ℚ) - 1) + c / (n (I := I) : ℚ)) / (n (I := I) : ℚ) := by
    field_simp [hN,hN₁]
  rw [ha] at h
  have hf {P : I → Prop} [DecidablePred P] : count P = (Finset.univ.filter P).card := by
    unfold count
    apply congrArg Finset.card
    ext t
    simp
  rw [hf, hf, hf] at h
  exact h

omit [DecidableEq I] in
private theorem comparison (hn : 3 ≤ n (I := I)) :
    m (I := I) * m (I := I) ≤ psize (I := I) * l (I := I) ∧
      psize (I := I) * l (I := I) ≤ 2 * m (I := I) * m (I := I) := by
  obtain ⟨hp, hm⟩ := fac_rel hn
  constructor
  · calc
      _ = (n (I := I)-1) * (m (I := I)*l (I := I)) := by nth_rw 1 [hm]; ring
      _ ≤ n (I := I) * (m (I := I)*l (I := I)) := by gcongr; omega
      _ = _ := by rw [hp]; ring
  · calc
      _ = n (I := I) * (m (I := I)*l (I := I)) := by rw [hp]; ring
      _ ≤ (2*(n (I := I)-1)) * (m (I := I)*l (I := I)) := by gcongr; omega
      _ = _ := by nth_rw 2 [hm]; ring

private theorem count_to_fraction_le (x : I) (k : Key I) (next : I → Key I) (d : I × I → I)
    (N : ℕ) (h : successCount x k next d ≤ N) :
    successFraction x k next d ≤ (N : ℚ) / (Fintype.card (Input I) : ℚ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) card_input_pos.le

/-- Starting at a different position of A has sharp uniform success bound 1/(n-1).
A policy attaining the bound may query B at a position different from the first answer. -/
theorem first_other_fraction (hn : 3 ≤ Fintype.card I) (x i : I) (hi : i ≠ x) :
    (∀ next d, successFraction x (false,i) next d ≤ 1 / ((Fintype.card I : ℚ)-1)) ∧
      ∃ next d, (∀ t, (next t).1 = true ∧ (next t).2 ≠ t) ∧
        successFraction x (false,i) next d = 1 / ((Fintype.card I : ℚ)-1) := by
  classical
  let N := n (I := I) * (psize (I := I) * l (I := I))
  have hN : (N : ℚ) / (Fintype.card (Input I) : ℚ) = 1/((n (I := I) : ℚ)-1) := by
    have hN₀ : (n (I := I) : ℚ) ≠ 0 := by
      exact_mod_cast (show n (I := I) ≠ 0 by change Fintype.card I ≠ 0; omega)
    rw [cast_card_input]
    dsimp [N]
    push_cast
    rw [mul_div_assoc, (ratios hn).2.1]
    field_simp [hN₀]
  constructor
  · intro next d
    change _ ≤ 1/((n (I := I) : ℚ)-1)
    rw [← hN]
    apply count_to_fraction_le
    refine ((exact_success_count hn x (false,i) next).1 d).trans ?_
    calc
      _ ≤ ∑ _ : I, psize (I := I) * l (I := I) := by
        apply Finset.sum_le_sum
        intro t _
        cases h : (next t).1
        · simpa [branchMaximum,h] using (comparison hn).1
        · simp [branchMaximum,h,hi]
      _ = N := by simp [N,n]
  · let other (t : I) := Classical.choose (spare hn t)
    let next : I → Key I := fun t => (true,other t)
    have hother (t : I) : other t ≠ t := Classical.choose_spec (spare hn t)
    obtain ⟨d,hd⟩ := (exact_success_count hn x (false,i) next).2
    refine ⟨next,d,fun t => ⟨rfl,hother t⟩,?_⟩
    rw [successFraction,hd]
    have hsum : (∑ t, branchMaximum x (false,i) (next t) t) = N := by
      simp [N,next,n,branchMaximum,hi]
    rw [hsum,hN]
    rfl

/-- Starting with B has sharp uniform success bound 2/n for every position of that
first query. The upper bound is attained with second query A(x). -/
theorem first_second_table_fraction (hn : 3 ≤ Fintype.card I) (x i : I) :
    (∀ next d, successFraction x (true,i) next d ≤ 2 / (Fintype.card I : ℚ)) ∧
      ∃ d, successFraction x (true,i) (fun _ => (false,x)) d = 2 / (Fintype.card I : ℚ) := by
  classical
  let N := n (I := I) * (2 * m (I := I) * m (I := I))
  have hN : (N : ℚ) / (Fintype.card (Input I) : ℚ) = 2/(n (I := I) : ℚ) := by
    have hN₀ : (n (I := I) : ℚ) ≠ 0 := by
      exact_mod_cast (show n (I := I) ≠ 0 by change Fintype.card I ≠ 0; omega)
    rw [cast_card_input]
    dsimp [N]
    push_cast
    rw [show (n (I := I) : ℚ) * (2 * (m (I := I) : ℚ) * (m (I := I) : ℚ)) =
      ((n (I := I) : ℚ) * 2) * ((m (I := I) : ℚ) * (m (I := I) : ℚ)) by ring,
      mul_div_assoc, (ratios hn).2.2]
    field_simp [hN₀]
  constructor
  · intro next d
    change _ ≤ 2/(n (I := I) : ℚ)
    rw [← hN]
    apply count_to_fraction_le
    refine ((exact_success_count hn x (true,i) next).1 d).trans ?_
    calc
      _ ≤ ∑ _ : I, 2 * m (I := I) * m (I := I) := by
        apply Finset.sum_le_sum
        intro t _
        cases h : (next t).1
        · by_cases hx : (next t).2=x
          · simp [branchMaximum,h,hx]
          · simpa [branchMaximum,h,hx] using (comparison hn).2
        · simp [branchMaximum,h]
          have hm := Nat.mul_le_mul_right (m (I := I)) (Nat.le_mul_of_pos_left
            (m (I := I)) (by decide : 0 < 2))
          exact hm
      _ = N := by simp [N,n]
  · obtain ⟨d,hd⟩ := (exact_success_count hn x (true,i) (fun _ => (false,x))).2
    refine ⟨d,?_⟩
    rw [successFraction,hd]
    have hsum : (∑ t : I, branchMaximum x (true,i) (false,x) t) = N := by
      simp [N,n,branchMaximum]
    rw [hsum,hN]
    rfl


end D5.S3.ConceptDynamics.Coding.DecisionTrees.UniformPermutationQuerySuccess
